import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib
/-
Exact 34-cell subregion of the mask10400 chart from @damred,
all integer coefficients and finite half-mass capacity tests explicitly
replayed; inherited strict profile and original chart queries only.
This is one spectral template chamber, not the unrestricted problem.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H3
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
open Finset H14Moment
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
open Finset H14Moment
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
open Finset H14Moment H14Pack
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
open Finset H14Packet H14Moment H14Packing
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
open Finset H14Packet H14Moment H14Packing H14Pack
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
open Finset H14Moment H14Packet H14Packing H14Pack H14Fast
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
open H14Pack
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
open Finset H14Moment H14Packet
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
open H14Moment H14Packet H14Fast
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
open H14Moment H14Packet H14Bits H14Packing H14Pack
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
open H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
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
end HostPhysical29

/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/namespace FourteenProfile41
open Finset H14Moment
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
open Finset H14Moment HostPhysical29 FourteenProfile41
private def indepMasks:List Nat:=[31, 51, 92, 547, 673, 802, 928, 1100, 1220, 1352, 1472, 1551, 1669, 1802, 1920, 2069, 2097, 2132, 2181, 2209, 2244, 4122, 4146, 4184, 4362, 4386, 4424, 8608, 8640, 10400, 10432, 12576, 12608, 14384, 14416]
-- The complete mask list is filled with all 35 independent maximal masks,
-- not merely the 15 representatives used by the high-independent chart.

instance(g:Bool)(I:Finset (Fin 14)):Decidable (Indep g I):=by unfold Indep;infer_instance
lemma masksOK:∀m∈indepMasks,Indep false (sites m):=by decide +kernel
end Low36Certificate42
namespace FourteenOrbitCore42
open H14Moment HostPhysical29 FourteenProfile41
private abbrev W:=Wt 14
private abbrev M:=Low36Certificate42.indepMasks
private def NoHalf(w:W):Prop:=∀m:Fin 16384,2*mass m.val w≠totalW w
private def Region(m:Nat)(w:W):Prop:=Profile false w∧(∀i,0< w i)∧NoHalf w∧9*totalW w<25*mass m w∧∀j∈M,j≠m→ mass j w< mass m w
end FourteenOrbitCore42
open H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42
private def side(s:Nat)(p:Bool)(w:Wt 14):Prop:=if p then 2*mass s w< totalW w else totalW w<2*mass s w
private def Case(a b:Nat)(p q:Bool):Prop:=∀w:Wt 14,Region 10400 w→ side a p w→ side b q w→ ErdosPhysicalShrink25.Sol (mat false) w

namespace H14ProfileBridge42
open Finset H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42
open H14Packet (Desc Rows vec)
open H14Detailed (Strict NoTies Far cutRow)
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

namespace H14Root10400.C064
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(1,16383,-2,5663)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5663,6,30324989,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,165205262,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1567,7,26032,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,108549286,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,304096130,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,391798301,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 43 18),2563698),((.product 43 33),333267),((.product 33 21),92535),((.product 87 15),21263350),((.product 84 32),10120504),((.product 87 26),963138),((.product 86 33),306374),((.product 88 20),2110512),((.product 89 43),7242269),((.product 61 34),25351143),((.product 69 43),18687555),((.product 69 41),5179743),((.product 89 39),3962),((.product 87 50),26568307),((.product 88 87),59111999),((.product 89 86),43141379),((.product 86 51),4627197),((.product 84 68),77084581),((.product 86 68),22559716),((.product 90 54),44504879),((.product 72 47),9823982),((.product 72 27),17524360),((.product 86 71),8733227),((.product 57 43),28999907),((.product 85 58),13916265),((.product 84 70),24699669),((.product 87 58),10069488),((.product 90 52),12651069),((.product 90 58),13503906),((.product 90 70),411435),((.product 70 2),7867285),((.product 88 3),63588740),((.product 54 3),17374670),((.product 86 82),118075839),((.product 86 83),7012627),((.product 89 60),8922349),((.product 79 69),37551361),((.product 79 70),33235110),((.product 69 6),39723946),((.product 72 6),79338059),((.product 56 41),14463567),((.product 56 47),7296641),((.product 68 8),25484749),((.product 51 9),9294962),((.product 69 9),651670),((.product 72 9),31914580),((.product 58 9),15064435),((.product 56 9),13677388),((.product 69 12),4236873),((.product 75 12),131131),((.product 70 12),18503755),((.product 86 9),8688806),((.product 77 77),37056349),((.product 77 52),12073483),((.product 75 56),11953355),((.product 77 51),18401145),((.product 56 25),3560639),((.product 86 60),8575821),((.product 84 79),72612127),((.product 82 69),36732020),((.product 68 58),39052248),((.product 68 52),38763953),((.product 58 50),524524),((.product 72 68),98130728),((.product 89 63),31697087),((.product 72 25),2056766),((.product 90 86),5363762),((.product 90 84),62095540),((.product 68 51),16287881),((.product 88 62),26631851),((.product 61 51),73978597),((.product 51 50),5012892),((.product 86 86),474682),((.product 87 86),1417520),((.product 86 85),3422568),((.product 87 87),15874950),((.product 89 89),29357137),((.product 88 88),22977127),((.product 88 50),61085110),((.product 50 50),288294),((.product 87 36),559125),((.product 86 16),257201),((.product 87 34),21028003),((.product 87 47),16349962),((.product 87 20),806731),((.product 87 24),2525610),((.product 54 32),11709037),((.product 69 29),2626931),((.product 89 33),3224092),((.product 88 18),488839),((.product 69 14),2341030),((.product 89 14),3745767),((.product 61 14),11764304),((.product 43 36),716850),((.product 21 20),395653),((.product 33 33),348169),((.product 33 25),2317302),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),59057)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,6,21719128319,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,7,85714285716,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,285714285716,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,606852300249,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 87 17),319612591),((.product 88 20),21828087167),((.product 88 23),823244552),((.product 88 37),1043583535),((.five 5602888828),1428571),((.five 2026489427),1428571),((.product 86 50),1),((.product 91 85),29424939467),((.product 91 87),6912832930),((.product 86 68),57142857143),((.product 85 66),4116222763),((.product 86 69),2),((.product 68 0),342857142869),((.product 90 85),77330508475),((.product 63 43),28305084745),((.product 63 41),33365617434),((.product 63 38),14648910412),((.product 63 27),18716707022),((.product 84 63),49576271187),((.product 69 2),142857142858),((.product 58 0),1),((.product 70 0),142857142860),((.product 70 2),285714285725),((.product 88 3),5217917673),((.product 89 64),14285714286),((.product 79 69),57142857143),((.product 79 63),32203389828),((.product 61 6),82445520580),((.product 91 6),51319612597),((.product 69 6),200000000000),((.product 72 6),151089588370),((.product 87 77),42518159811),((.product 86 77),28571428572),((.product 68 8),85714285707),((.product 77 0),57142857143),((.product 56 6),142857142853),((.product 88 9),105024213074),((.product 68 12),57142857143),((.product 82 12),2),((.product 85 13),67312348670),((.product 91 77),28571428572),((.product 88 77),46283292980),((.product 86 6),114285714288),((.product 79 79),4455205811),((.product 79 2),85714285726),((.product 87 60),53486682807),((.product 83 83),52687651333),((.product 88 82),126343825668),((.product 70 63),32203389826),((.product 90 63),30387409201),((.product 90 71),57142857144),((.product 72 68),114285714289),((.product 63 30),6440677966),((.product 63 14),8208232446),((.product 90 68),220217917680),((.product 68 66),57142857146),((.product 91 69),1),((.product 87 0),14624697337),((.product 89 68),22639225187),((.product 88 51),62966101699),((.product 87 86),7312348668),((.product 87 85),30508474576),((.product 87 35),10537530266),((.product 87 16),159806295),((.product 87 47),18571428571),((.product 87 20),10377723971),((.product 47 43),15054721550),((.product 43 43),7802421308)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5663,6,85352622057,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,43022905385,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1807,7,80409885477,⟨2,[(89,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,14526823386,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,278360458107,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,498327305582,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 87 14),8462929475),((.product 87 15),1181434599),((.product 91 33),861965039),((.product 88 41),2478902953),((.product 88 20),11567209160),((.product 88 37),162748644),((.product 69 48),2471368292),((.five 5602888828),203436),((.five 2026489426),1502411),((.five 5602888827),864979),((.five 5602835702),61784),((.product 88 86),15457353826),((.product 86 68),33875828811),((.product 50 0),16335141654),((.product 68 0),257082579842),((.product 63 41),2399035564),((.product 63 36),2736588306),((.product 86 71),31404460519),((.product 86 63),55424954789),((.product 85 72),29513261010),((.product 72 0),157504520792),((.product 51 2),16335141654),((.product 69 2),177576853533),((.product 70 2),291078963215),((.product 86 82),74050632907),((.product 88 78),46127185055),((.product 64 61),4098854732),((.product 64 51),18746232667),((.product 90 64),70433996382),((.product 63 60),1),((.product 72 64),2471368291),((.product 72 60),1),((.product 51 6),128857745615),((.product 69 6),229309825203),((.product 72 6),167209162132),((.product 85 56),38547317659),((.product 64 56),2),((.product 88 12),4038577455),((.product 68 12),182157926469),((.product 50 13),8),((.product 68 13),67751657625),((.product 85 13),42427667257),((.product 85 12),78277576856),((.product 82 56),46775165769),((.product 79 79),65280289331),((.product 79 2),31886678722),((.product 64 0),62808921035),((.product 91 79),4309825198),((.product 86 64),32640144664),((.product 82 69),23809523811),((.product 88 83),37206148279),((.product 88 82),13916515980),((.product 82 15),1024713683),((.product 43 3),2471368292),((.product 72 71),2471368293),((.product 90 63),6751054853),((.product 90 71),35834840261),((.product 74 69),1),((.product 72 68),179686558179),((.product 71 51),16274864376),((.product 89 63),78300180833),((.product 88 63),27524110911),((.product 63 15),10620855936),((.product 63 14),2242314647),((.product 90 68),174141048819),((.product 66 50),2),((.product 89 68),5455093426),((.product 86 85),76687763713),((.product 87 87),12726039782),((.product 88 88),26179174200),((.product 87 36),8710066304),((.product 91 34),10578661845),((.product 91 43),11826401447),((.product 87 48),8294153104),((.product 87 24),4677516578),((.product 87 28),4032549728),((.product 43 27),5357444244),((.product 47 47),3314044605),((.product 43 43),6048221820)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10656,6,376321118,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5663,7,6669977,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5663,8,23277728,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,0,183004033,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14512,0,410727143,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 89 25),1045830),((.product 86 25),11986232),((.product 86 15),140719),((.product 86 32),2270103),((.product 90 25),6624213),((.product 90 15),2300966),((.product 61 28),11818598),((.product 85 50),43797734),((.product 89 50),40736935),((.product 89 88),44782539),((.product 87 51),96193),((.product 84 68),114673668),((.product 85 54),74542602),((.product 84 69),42652972),((.product 87 69),51360379),((.product 90 61),24805208),((.product 90 69),85916011),((.product 75 41),8333476),((.product 75 39),934284),((.product 84 63),49648263),((.product 85 72),44210539),((.product 87 75),55405287),((.product 70 27),1648079),((.product 86 52),4468904),((.product 85 58),74542602),((.product 85 70),12630086),((.product 87 70),42159463),((.product 70 3),15771016),((.product 86 83),42201190),((.product 75 4),27722349),((.product 88 79),27848256),((.product 79 51),2937033),((.product 79 54),15771016),((.product 78 69),57775498),((.product 69 60),15771016),((.product 79 72),114317443),((.product 79 58),15771016),((.product 79 70),29120765),((.product 87 77),30317414),((.product 86 56),7974633),((.product 90 77),43504711),((.product 77 77),42086528),((.product 77 69),52585295),((.product 61 56),32459581),((.product 86 80),8714389),((.product 89 80),58668015),((.product 84 79),79213705),((.product 83 82),60634827),((.product 82 68),192386),((.product 89 4),201332296),((.product 88 83),86386028),((.product 89 3),63653861),((.product 84 3),7088345),((.product 63 58),5272248),((.product 75 57),16750284),((.product 68 58),13431196),((.product 70 61),72157389),((.product 61 58),32459581),((.product 70 25),1393765),((.product 75 54),16750284),((.product 63 54),5272248),((.product 72 61),65737426),((.product 63 61),33295576),((.product 63 50),21043264),((.product 75 33),737573),((.product 75 25),31414317),((.product 90 90),23433244),((.product 90 84),30839760),((.product 69 69),73546514),((.product 68 54),13431196),((.product 69 53),15771016),((.product 69 51),11791179),((.product 68 61),149150029),((.product 88 68),10613778),((.product 68 50),44973228),((.product 89 86),1250085),((.product 86 84),13726700),((.product 86 85),22576512),((.product 87 87),2604330),((.product 89 87),54490019),((.product 88 88),10114679),((.product 88 50),18366406),((.product 86 39),1462353),((.product 90 42),1299755),((.product 86 37),701146),((.product 86 24),1594927),((.product 61 33),4876885),((.product 69 25),42085930),((.product 39 39),486413)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,6,359561789,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1567,7,9296420,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5663,8,48752338,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,40928879,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1870,0,60941534,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14512,0,276022332,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14497,4,203463538,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1870,4,1033172,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 86 32),1720857),((.product 69 43),11003293),((.product 89 88),28712380),((.product 87 50),11159096),((.product 89 61),228700659),((.product 84 68),50279545),((.product 85 54),28144995),((.product 84 69),13929872),((.product 90 0),54297673),((.product 84 63),97181993),((.product 87 63),17181523),((.product 86 63),14908751),((.product 85 72),88060954),((.product 89 72),8680317),((.product 87 72),53651669),((.product 91 75),13936741),((.product 70 19),230731),((.product 70 27),639735),((.product 85 58),39494155),((.product 84 70),32084727),((.product 87 58),10027325),((.product 87 70),33539954),((.product 86 70),21360785),((.product 88 3),17004849),((.product 72 3),19699622),((.product 52 3),1730944),((.product 58 3),2722531),((.product 89 82),182983),((.product 87 82),9119891),((.product 60 50),1391035),((.product 88 79),55650816),((.product 61 60),8806566),((.product 79 51),21904007),((.product 79 54),4636674),((.product 78 69),37046897),((.product 79 72),34514657),((.product 79 52),4059692),((.product 79 58),4133303),((.product 79 70),72934908),((.product 56 43),6942737),((.product 85 56),9569414),((.product 87 56),13107846),((.product 91 77),32566240),((.product 51 9),7492539),((.product 72 9),28737252),((.product 56 9),1109580),((.product 77 9),8320715),((.product 69 12),46728841),((.product 90 12),6655150),((.product 77 12),53350158),((.product 87 12),38487919),((.product 89 10),42970975),((.product 86 9),19032329),((.product 77 56),55653239),((.product 90 56),17299316),((.product 77 69),13049979),((.product 77 50),21889554),((.product 56 32),105970),((.product 89 80),53680037),((.product 86 5),15901438),((.product 84 79),50762685),((.product 84 64),16865243),((.product 82 70),70183655),((.product 89 4),19173746),((.product 86 3),9746431),((.product 89 3),8612425),((.product 70 70),12341355),((.product 70 55),22532133),((.product 90 58),1710152),((.product 68 58),27735880),((.product 68 52),30665171),((.product 70 25),45091468),((.product 75 72),3045796),((.product 63 54),43722329),((.product 61 55),57631061),((.product 63 61),224627117),((.product 63 50),18708035),((.product 90 69),26238740),((.product 91 86),3322794),((.product 69 69),47196813),((.product 68 54),11900445),((.product 87 0),39587370),((.product 68 51),47081273),((.product 86 86),2501102),((.product 87 86),31213222),((.product 89 86),18705197),((.product 86 85),6222632),((.product 87 87),13916565),((.product 86 39),1170355),((.product 89 39),8961449),((.product 86 41),3066078),((.product 86 44),1774480),((.product 89 48),23527829),((.product 89 45),469776),((.product 69 32),1929225),((.product 61 49),17055460),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),11096)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨10656,6,224799905,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5663,8,122726325,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,120403103,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14513,9,181596281,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14512,8,347281083,⟨2,[(89,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨10417,9,3193303,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 87 49),4309477),((.product 14 0),4032853),((.product 86 30),5871913),((.product 51 43),32461932),((.product 69 43),27079103),((.product 69 41),540707),((.product 69 19),2415448),((.product 87 50),17715898),((.product 86 62),12777001),((.product 85 69),19425908),((.product 50 0),30791431),((.product 61 0),41401104),((.product 86 69),11070197),((.product 91 87),8121908),((.product 90 86),4758215),((.product 84 63),168768305),((.product 85 72),32525005),((.product 87 72),40686039),((.product 86 55),16074806),((.product 92 55),10049718),((.product 58 34),586256),((.product 58 19),3505256),((.product 58 27),3761318),((.product 85 58),48870459),((.product 84 70),72406851),((.product 87 58),3541977),((.product 87 70),36753207),((.product 92 58),6190241),((.product 69 3),8301326),((.product 72 3),14279993),((.product 89 82),70739560),((.product 83 0),69190230),((.product 64 61),142284564),((.product 61 60),52013432),((.product 79 72),33003360),((.product 85 56),53270143),((.product 87 56),14169660),((.product 92 56),38204833),((.product 70 8),146280794),((.product 69 10),8301326),((.product 58 10),3246286),((.product 25 12),21356813),((.product 26 12),5449519),((.product 91 12),119754687),((.product 58 12),23708098),((.product 70 12),103635071),((.product 77 12),133756725),((.product 34 13),4516372),((.product 92 12),37234898),((.product 87 12),53180875),((.product 20 12),23435718),((.product 77 56),10799729),((.product 56 56),441685),((.product 56 55),56576756),((.product 77 61),105394389),((.product 61 56),41702500),((.product 92 60),8253899),((.product 86 78),25355730),((.product 86 5),238047),((.product 87 60),17091913),((.product 83 70),17211139),((.product 86 4),24542148),((.product 88 82),27944230),((.product 84 3),41730462),((.square #[0,0,8,0,-11,12,4,-11,1,-1,0,0,-1,1]),64956),((.product 63 52),39907446),((.product 91 67),84844657),((.product 70 26),14101392),((.product 70 25),15993370),((.product 58 25),2852585),((.product 70 14),11572680),((.product 70 49),3701915),((.product 72 63),80110871),((.product 91 72),15240452),((.product 91 63),86658231),((.product 63 54),3059702),((.product 72 68),81668858),((.product 72 61),59075759),((.product 63 61),55873568),((.product 91 91),20277150),((.product 92 92),7370989),((.product 91 66),16161844),((.product 92 86),4821339),((.product 85 0),84075855),((.product 86 86),3199324),((.product 86 84),4097095),((.product 86 85),16312293),((.product 87 87),932024),((.product 89 87),42739658),((.product 61 50),106935454),((.product 85 84),1422521),((.product 86 35),186344),((.product 86 34),5519970),((.product 84 34),3082506),((.product 69 32),9506973),((.product 51 25),7260685),((.product 61 49),3687500),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),202893)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨10656,6,31155275,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5663,8,169162974,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,212598171,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1614,8,106758438,⟨2,[(61,2),(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14513,8,122046674,⟨2,[(91,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14512,8,358278467,⟨2,[(89,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 86 26),1752672),((.product 86 30),2169223),((.product 69 43),4984031),((.product 92 43),3047242),((.product 92 48),625082),((.product 92 47),8167015),((.product 87 50),22662113),((.product 88 87),29339162),((.product 86 61),39109168),((.product 85 69),17246784),((.product 50 0),21944425),((.product 88 0),55100458),((.product 91 84),2242257),((.product 91 87),16669372),((.product 91 0),5023528),((.product 55 19),16034754),((.product 84 63),71897250),((.product 87 63),11492696),((.product 86 71),6428139),((.product 87 72),56089579),((.product 85 55),2617838),((.product 86 55),24477870),((.product 86 75),26023553),((.product 75 0),63494520),((.product 70 46),2761668),((.product 70 44),6822940),((.product 70 24),778368),((.product 70 19),545049),((.product 85 58),35963439),((.product 89 70),3087411),((.product 87 70),14344119),((.product 86 67),7712242),((.product 70 1),50085343),((.product 87 83),2250446),((.product 83 0),1697782),((.product 79 69),23419562),((.product 72 6),46837349),((.product 85 56),26146912),((.product 87 77),2033361),((.product 70 8),88007672),((.product 69 9),958073),((.product 92 9),44427829),((.product 72 9),136179097),((.product 62 12),59917360),((.product 91 12),97227511),((.product 75 12),40833298),((.product 70 12),151968422),((.product 56 12),56841074),((.product 77 12),80906881),((.product 56 55),8379867),((.product 77 63),4670440),((.product 77 61),180795107),((.product 61 56),60682070),((.product 60 4),63995956),((.product 86 78),16946324),((.product 87 60),30972149),((.product 84 64),10387330),((.product 60 41),3324014),((.product 60 43),13296056),((.product 83 70),34322532),((.product 84 3),33886144),((.product 70 58),12728231),((.square #[0,0,8,0,-11,12,4,-11,1,-1,0,0,-1,1]),53226),((.product 63 58),16620070),((.product 90 70),32091157),((.product 61 58),113321147),((.product 70 18),6234455),((.product 55 55),248794),((.product 75 63),3709427),((.product 91 72),13863263),((.product 91 63),87435783),((.product 72 68),131006730),((.product 72 61),63866375),((.product 88 72),18008380),((.product 63 61),21637201),((.product 92 91),26559890),((.product 90 69),13211007),((.product 91 69),46347202),((.product 92 88),32153521),((.product 87 86),13397305),((.product 86 84),15294574),((.product 86 85),18359188),((.product 87 87),15456601),((.product 89 87),59573624),((.product 61 61),9074379),((.product 88 61),48043446),((.product 61 50),8154129),((.product 85 84),17130655),((.product 86 40),2058028),((.product 86 24),1590984),((.product 69 33),3395836),((.product 92 25),856166)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1871 (.cut 5914 (.normal d0) (.cut 179 (.normal d1) (.normal d2))) (.cut 1886 (.normal d3) (.cut 1870 (.normal d4) (.cut 5454 (.normal d5) (.normal d6)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1871)).push (cutRow 5914))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 1871)).push (flip (cutRow 5914))).push (cutRow 179))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (cutRow 1871)).push (flip (cutRow 5914))).push (flip (cutRow 179)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((base.push (flip (cutRow 1871))).push (cutRow 1886))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (flip (cutRow 1871))).push (flip (cutRow 1886))).push (cutRow 1870))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((base.push (flip (cutRow 1871))).push (flip (cutRow 1886))).push (flip (cutRow 1870))).push (cutRow 5454))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((base.push (flip (cutRow 1871))).push (flip (cutRow 1886))).push (flip (cutRow 1870))).push (flip (cutRow 5454)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 53 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 53 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩)⟩)⟩)⟩)
end H14Root10400.C064

namespace H14Root10400.C065
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(1,16383,-2,4671)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4671,10,48906945255,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4159,11,36951054362,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨4639,10,8744437994,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,489959373191,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1871,7,159179725287,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1807,7,93519055909,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,77423099239,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14384,7,85316308763,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.product 43 25),1033855679),((.product 27 25),5320951828),((.product 25 0),250532018),((.product 26 0),2196749855),((.product 32 0),8756045656),((.product 62 47),828013155),((.product 69 28),4078158251),((.product 69 43),25351131747),((.product 61 35),26210098664),((.product 69 35),6778874057),((.five 5602888828),1867866),((.product 72 43),6763397175),((.product 72 35),6275875411),((.product 88 71),45134455405),((.product 88 63),21890114142),((.product 68 2),43780228277),((.product 82 48),14237279938),((.product 82 47),12706035984),((.product 82 34),9643548075),((.product 82 22),4176823370),((.product 82 36),41874637260),((.product 86 82),40796092085),((.product 89 64),10195395627),((.product 79 61),4140065770),((.product 64 62),38421358098),((.product 79 57),36951054362),((.product 58 5),3830528148),((.product 64 58),20390791254),((.product 82 64),103334784287),((.product 89 6),174400270846),((.product 51 6),128622557554),((.product 69 6),65747726828),((.product 58 6),99081060149),((.product 68 8),432124201979),((.product 69 8),25149932286),((.product 70 8),3182433739),((.product 82 8),15339040437),((.product 26 13),3954343200),((.product 79 9),8125362746),((.product 60 6),135616173361),((.product 86 6),25735151865),((.product 88 6),81350357898),((.product 86 64),23650609402),((.product 64 36),9077190945),((.product 83 67),48906945254),((.product 82 69),38665602630),((.product 89 82),10442058422),((.product 82 30),13671890114),((.product 82 26),3689785259),((.product 82 14),9344167150),((.product 35 3),294060746),((.product 43 3),32052621398),((.product 71 58),24298703809),((.product 70 61),9731089185),((.product 72 72),2),((.product 75 63),14954536661),((.product 75 71),6268136971),((.product 74 63),15476881407),((.product 89 63),1),((.product 89 71),12149351904),((.product 35 0),3349777520),((.product 36 0),766105630),((.product 86 35),4103308184),((.product 86 27),1686980073),((.product 43 0),31872702650),((.product 86 47),12969626621),((.product 86 44),4890694525),((.product 43 27),5991874637),((.product 47 43),18746372606)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C065

namespace H14Root10400.C066
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,4703)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4639,5,26480263157,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4639,10,33256578947,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,324638157896,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1871,7,17269736844,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1871,12,103552631579,⟨2,[(61,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,155361842104,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10417,12,124243421055,⟨2,[(91,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10416,12,215197368419,⟨2,[(91,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.product 86 14),39610746),((.product 86 18),7471354165),((.product 90 22),378289474),((.product 91 47),4034539474),((.product 91 23),64473684),((.product 91 39),5983333333),((.five 5602888828),1500000),((.five 2026489427),750822),((.five 5602835703),75658),((.product 84 68),17861842106),((.product 88 62),246710526),((.product 90 0),26455592105),((.product 50 0),39934210525),((.product 91 86),3380962171),((.product 72 48),4257205514),((.product 72 39),3744987469),((.product 89 72),16644736842),((.product 87 72),4510494987),((.product 86 72),10875626566),((.product 75 0),42763157893),((.product 84 70),70367324558),((.product 91 3),33887061403),((.product 72 3),3026315789),((.product 88 82),75937499998),((.product 86 82),57410224779),((.product 82 0),64259868421),((.product 82 2),49555921044),((.product 64 61),32730263158),((.product 63 60),9835526313),((.product 64 58),3026315793),((.product 90 6),83807565789),((.product 69 6),55789473678),((.product 72 6),141165413548),((.product 58 6),32648026307),((.product 80 72),70463659146),((.product 62 8),35526315791),((.product 68 8),209210526314),((.product 77 0),11250000000),((.product 70 8),21321271935),((.product 82 8),102319078947),((.product 56 6),22697368421),((.product 90 9),4539473684),((.product 91 9),38391447368),((.product 86 13),7105948470),((.product 86 9),40761376090),((.product 82 56),6052631579),((.product 91 77),29959429824),((.product 77 61),25953947368),((.product 90 56),6430921053),((.product 56 25),1815789474),((.product 86 78),10510553728),((.product 86 5),30925849779),((.product 88 64),23437500000),((.product 83 70),27615131575),((.product 82 58),49555921053),((.product 82 67),77171052634),((.product 82 72),6707393481),((.product 82 51),9325657887),((.product 90 82),25156250003),((.product 68 58),43503289477),((.product 70 51),38426535080),((.product 70 61),11557017544),((.product 91 72),6815867794),((.product 69 63),3026315788),((.product 72 61),24130639097),((.product 63 61),25460526314),((.product 72 33),12730889724),((.product 72 32),4760338346),((.product 72 49),1925125313),((.product 91 91),22371984649),((.product 91 69),36591008770),((.product 91 68),7329495614),((.product 91 90),10845394737),((.product 69 68),36694078941),((.product 86 0),6125274123),((.product 90 69),6809210526),((.product 90 68),11537828946),((.product 86 85),10994723136),((.product 61 50),42072368407),((.product 90 50),13618421052),((.product 41 0),17187499999),((.product 86 31),1573464912),((.product 86 34),2776864035),((.product 86 28),1023163377),((.product 91 26),1267982456),((.product 43 20),847368421),((.product 43 43),1981578948)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4639,5,41084061,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,99825448,⟨4,[(61,2),(91,1),(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,112282958,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,136481396,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,10,388847037,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11169,10,42296739,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11169,4,52824989,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4190,10,69646302,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5966,4,8341755,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨4191,10,48369316,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 86 25),832951),((.product 25 0),17175930),((.product 86 26),17149),((.product 26 0),7367019),((.product 61 43),23501148),((.product 69 48),3858521),((.product 92 43),13311438),((.product 92 20),2362885),((.product 61 36),734956),((.product 61 27),13556270),((.five 5602888828),1034),((.product 90 86),10084214),((.product 89 51),9646302),((.product 90 0),39878273),((.product 92 86),1201960),((.product 92 0),11584750),((.product 88 71),11518144),((.product 87 71),2060175),((.product 89 72),707395),((.product 91 63),16169040),((.product 89 67),707395),((.product 90 2),10702802),((.product 89 58),1332108),((.product 69 2),47253101),((.product 70 0),10776298),((.product 72 2),28369316),((.product 82 43),2785485),((.product 82 48),7015158),((.product 82 47),14621038),((.product 82 34),31996325),((.product 82 22),1288011),((.product 82 31),16769867),((.product 82 16),4890216),((.product 82 36),27601286),((.product 84 82),1858062),((.product 86 82),121746287),((.product 86 83),10353698),((.product 79 58),27744603),((.product 51 6),120643087),((.product 69 6),130275609),((.product 72 6),192301332),((.product 68 8),330969224),((.product 69 8),138350942),((.product 77 0),88020211),((.product 63 9),31180524),((.product 92 12),2627469),((.product 26 13),3394580),((.product 90 13),15229674),((.product 62 56),31676619),((.product 89 8),85962333),((.product 47 8),23119890),((.product 43 8),37547083),((.product 44 8),132292),((.product 86 6),64599602),((.product 86 64),8938907),((.product 88 64),7101516),((.product 82 15),29514010),((.product 71 58),59163987),((.product 91 2),55994488),((.product 62 58),28883785),((.product 62 52),9719798),((.product 86 2),15225846),((.product 90 70),5107947),((.product 71 51),16885622),((.product 90 63),4712908),((.product 90 71),22475884),((.product 72 26),4938907),((.product 72 25),316031),((.product 91 0),19618741),((.product 92 51),12384015),((.product 90 62),10826826),((.product 90 50),17914561),((.product 89 88),11001378),((.product 89 89),4823151),((.product 43 0),68323381),((.product 86 43),3314653),((.product 92 33),588424),((.product 92 18),723932),((.product 61 33),1450620),((.product 61 25),6397795),((.product 90 25),5498392),((.product 61 14),6467616)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨4639,5,74256656161,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,214832460020,⟨4,[(61,2),(91,1),(93,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,37708385707,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,339338347607,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,42389837386,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,291474313115,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 86 26),523186192),((.product 94 41),5056323595),((.product 94 47),24741468320),((.product 62 47),13617432665),((.product 62 34),6428121193),((.product 93 43),4613314256),((.product 93 47),5787118852),((.five 5602888828),1556991),((.five 2026489426),91030),((.five 2026489427),1342698),((.product 94 89),2095941530),((.product 94 87),18166341190),((.product 86 68),7948142849),((.product 92 90),1163982289),((.product 93 86),3672119208),((.product 94 91),7254393936),((.product 92 68),44834200195),((.product 93 0),39342988067),((.product 88 63),45575127130),((.product 86 55),25783238913),((.product 92 71),9623929308),((.product 91 63),26672596145),((.product 92 63),3511668826),((.product 84 70),98527040348),((.product 86 58),34093595521),((.product 93 2),30886521393),((.product 70 3),46212030395),((.product 82 28),8347415843),((.product 82 47),53937160425),((.product 82 34),22376302712),((.product 82 31),3253891218),((.product 87 82),63872851376),((.product 86 82),50003093639),((.product 86 83),36610981135),((.product 82 0),30811113904),((.product 92 82),27504398769),((.product 94 64),14453875752),((.product 94 60),36766565479),((.product 69 64),21728185000),((.product 79 69),21728184990),((.product 90 6),54156499546),((.product 94 6),4976701019),((.product 69 6),107569751921),((.product 56 43),10368027224),((.product 56 47),496065276),((.product 86 77),361762600),((.product 68 8),127673002200),((.product 56 0),25730582567),((.product 77 0),870086429),((.product 70 8),833736151),((.product 56 6),135714921012),((.product 90 9),1900268760),((.product 70 12),38682882500),((.product 90 13),3012625921),((.product 93 13),6635859170),((.product 64 8),17991067113),((.product 71 56),19247858621),((.product 90 77),20931959240),((.product 92 6),93805758035),((.product 82 70),114946538024),((.product 82 26),5617587347),((.product 89 3),6635859162),((.product 63 63),10791391945),((.product 93 63),6876389721),((.product 86 1),23627615899),((.product 63 61),60966375994),((.product 63 50),25496239293),((.product 71 61),17991067115),((.product 94 93),2826814130),((.product 91 86),1528097347),((.product 69 68),15172760494),((.product 68 54),31111970453),((.product 94 65),9761983024),((.product 69 61),2480326379),((.product 90 69),7433245036),((.product 68 61),13706374833),((.product 90 68),17708192345),((.product 94 61),38862700362),((.product 86 85),9551003179),((.product 90 61),14375761326),((.product 89 89),2114116670),((.product 86 35),17131035),((.product 86 21),431124603),((.product 86 47),6410629234),((.product 62 33),2158278389),((.product 94 26),2340803186),((.product 90 33),2318026257),((.product 90 26),845646668),((.product 94 25),595023106),((.product 90 14),6098493784),((.product 47 47),2123010886)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨4639,5,96230954,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,50574713,⟨4,[(61,2),(91,1),(93,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,189200748,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,126597167,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,24218123,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,513178295,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 26),4533547),((.product 47 33),3107191),((.product 27 25),4841486),((.product 90 22),3123496),((.product 90 21),1652856),((.product 93 28),1272387),((.product 93 43),1106656),((.product 61 35),10842021),((.five 2026489429),315),((.product 94 90),19925599),((.product 92 68),30098904),((.product 93 0),22560813),((.product 72 47),9373608),((.product 88 63),36701417),((.product 86 71),15049452),((.product 92 71),6655974),((.product 92 63),9943865),((.product 69 2),71157445),((.product 93 2),5185779),((.product 70 2),7003475),((.product 82 42),14115655),((.product 82 47),39693487),((.product 82 37),3353827),((.product 82 34),7958656),((.product 82 35),8940568),((.product 89 82),3537379),((.product 86 82),15049452),((.product 83 2),32495768),((.product 64 62),71264368),((.product 90 6),36625679),((.product 61 6),44961240),((.product 51 6),60197808),((.product 54 6),272066292),((.product 72 6),45388933),((.product 82 7),17535418),((.product 68 8),146003742),((.product 69 8),63298583),((.product 70 8),170863406),((.product 82 8),40835784),((.product 56 6),59502807),((.product 90 12),4546467),((.product 90 13),1550388),((.product 79 8),76726365),((.product 90 56),15969438),((.product 89 8),21781164),((.product 92 6),93237102),((.product 64 3),17375033),((.product 92 64),28013900),((.product 86 64),8687517),((.product 87 64),23523122),((.product 82 58),97264546),((.product 82 33),2660608),((.product 91 2),10719059),((.product 94 2),11547715),((.product 86 2),2673082),((.product 89 2),6713891),((.product 72 71),30098904),((.product 71 54),45923550),((.product 63 33),951617),((.product 91 0),7564822),((.product 92 89),3956161),((.product 90 69),12657044),((.product 90 61),21781164),((.product 91 27),3009890),((.product 94 43),9660519),((.product 90 30),352401),((.product 90 29),2825893),((.product 90 14),3882652),((.product 43 27),3421545),((.product 43 36),1989486),((.product 47 43),13170097),((.product 47 28),2386171),((.product 43 28),227034),((.product 33 26),1898957),((.product 33 25),1013633)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨4639,5,20201187,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4703,5,65440303,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,182222955,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,66655673,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,147295515,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,14561346,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4703,10,2039908,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10720,10,501583113,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 26),916364),((.product 47 26),943941),((.product 43 33),3403071),((.product 27 25),4268470),((.product 25 0),989446),((.product 91 33),1937665),((.product 90 48),934202),((.product 90 47),5743569),((.product 90 37),2207124),((.product 90 21),997526),((.product 69 44),8740106),((.product 61 35),8169250),((.product 68 36),7915567),((.five 2026489427),539),((.five 5602835703),103),((.product 90 87),4205557),((.product 90 86),6699373),((.product 86 68),19788918),((.product 92 68),14429420),((.product 93 68),36485818),((.product 92 69),19834268),((.product 93 69),4947230),((.product 88 63),26352243),((.product 86 71),11749670),((.product 91 71),14157322),((.product 92 71),4328826),((.product 86 70),11955805),((.product 69 2),83369063),((.product 70 3),23911609),((.product 82 44),23798648),((.product 82 24),17188874),((.product 82 47),36078633),((.product 82 22),11248809),((.product 82 35),8587429),((.product 86 83),2061346),((.product 93 82),12047764),((.product 64 15),6609499),((.product 64 62),26797493),((.product 72 64),37038259),((.product 15 6),8136544),((.product 54 6),199942282),((.product 69 6),77003628),((.product 72 6),37048107),((.product 32 8),11978434),((.product 68 8),90717990),((.product 70 8),114058377),((.product 43 13),5444884),((.product 82 56),49930830),((.product 77 71),39577836),((.product 89 8),59502803),((.product 92 6),62524736),((.product 36 6),10728571),((.product 92 64),17727573),((.product 86 64),35042876),((.product 89 79),14801286),((.product 64 41),1649077),((.product 82 33),21746189),((.product 82 15),10184513),((.product 82 14),2697706),((.product 43 3),9359975),((.product 91 2),9342018),((.product 90 70),17727573),((.product 90 52),13398747),((.product 72 71),8723615),((.product 71 51),14775726),((.product 71 61),44081190),((.product 91 0),2127309),((.product 69 62),43791227),((.product 90 68),16807388),((.product 89 89),2493816),((.product 91 27),3703826),((.product 91 43),199470),((.product 91 44),535950),((.product 86 47),12142219),((.product 69 32),12697889),((.product 62 32),3215699),((.product 90 33),2625495),((.product 69 25),5130277),((.product 90 25),12585257),((.product 43 27),4666373),((.product 47 36),2984893),((.product 47 34),2473679),((.product 47 47),2881239),((.product 47 28),651605)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10417 (.normal d0) (.cut 11169 (.normal d1) (.cut 14753 (.cut 179 (.normal d2) (.normal d3)) (.normal d4))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 10417))).push (cutRow 11169))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (flip (cutRow 10417))).push (flip (cutRow 11169))).push (cutRow 14753)).push (cutRow 179))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 10417))).push (flip (cutRow 11169))).push (cutRow 14753)).push (flip (cutRow 179)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (flip (cutRow 10417))).push (flip (cutRow 11169))).push (flip (cutRow 14753)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩),p4⟩)⟩)⟩)
end H14Root10400.C066

namespace H14Root10400.C067
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(1,16383,-2,4639)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1871,4,87540984,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,228688525,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨1807,7,106557377,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,53442623,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,327869,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,10,446065573,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4159,11,49836066,⟨2,[(93,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨4415,9,27540984,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 25 0),9311475),((.product 69 44),8655738),((.product 69 47),8360656),((.five 5602888828),348),((.product 90 50),5983607),((.product 89 61),1721311),((.product 91 86),27991803),((.product 90 51),10573770),((.product 90 62),2868852),((.product 90 69),22540984),((.product 92 0),4426230),((.product 72 28),3442623),((.product 84 71),15819672),((.product 88 63),22459016),((.product 86 71),10245901),((.product 89 58),5983607),((.product 61 2),31639344),((.product 69 2),8852459),((.product 72 2),42950820),((.product 82 44),17344262),((.product 82 48),8229508),((.product 82 31),4524590),((.product 82 19),3245902),((.product 82 36),13737705),((.product 87 83),15081967),((.product 86 83),9631148),((.product 82 0),10327869),((.product 82 2),34098361),((.product 93 64),31557377),((.product 79 61),17704918),((.product 64 54),51639344),((.product 79 54),17868852),((.product 72 64),13770492),((.product 64 58),819672),((.product 70 64),68524590),((.product 79 58),1147541),((.product 51 6),37377049),((.product 54 6),53606557),((.product 72 6),172295082),((.product 89 56),3606557),((.product 90 56),29508197),((.product 68 8),350327868),((.product 69 8),20983607),((.product 91 12),5983607),((.product 62 12),8852459),((.product 25 13),11573770),((.product 26 13),1377049),((.product 91 13),11967213),((.product 43 13),27508197),((.product 35 8),8229508),((.product 47 8),1868852),((.product 28 8),18098361),((.product 86 64),24016393),((.product 84 64),491803),((.product 82 59),40819672),((.product 83 70),25081967),((.product 82 58),58852459),((.product 83 52),9016393),((.product 83 61),6393443),((.product 82 18),16688525),((.product 71 70),57868852),((.product 70 62),8032787),((.product 86 2),4426230),((.product 63 55),3442623),((.product 72 71),3442623),((.product 63 61),76557377),((.product 71 61),48360656),((.product 93 71),40000000),((.product 91 54),27131148),((.product 62 50),18688525),((.product 90 86),33278689),((.product 93 91),11270492),((.product 86 27),2049180),((.product 48 0),9672131),((.product 43 0),13344262),((.product 86 47),3286885),((.product 86 44),4909836),((.product 69 26),393443)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1871,4,68320526893,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,97477623905,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14497,4,91646542265,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,5,29081595318,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,40746432496,⟨2,[(61,2),(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,89864617634,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,17974260464,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,74687156971,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,490201244054,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 90 25),1126966703),((.product 90 33),1760378845),((.product 26 0),6116843519),((.product 32 0),33280522016),((.product 69 43),2190389072),((.five 5602888828),1734724),((.product 88 61),3549213319),((.product 93 69),35126234907),((.product 91 0),24497898430),((.product 61 0),110347603366),((.product 86 69),331442859),((.product 84 63),5276253201),((.product 88 63),28518111965),((.product 86 71),25610745213),((.product 90 72),14540797658),((.product 88 72),25942188073),((.product 55 0),4447493597),((.product 75 0),64669471889),((.product 61 2),61086108062),((.product 62 2),40746432494),((.product 82 42),7391468941),((.product 82 45),2275193035),((.product 82 48),20316122041),((.product 82 34),14452611482),((.product 82 22),12677882856),((.product 82 16),2275193035),((.product 82 27),17391628435),((.product 84 82),19485150628),((.product 82 0),63058933077),((.product 94 64),50998902306),((.product 64 54),32155140868),((.product 94 6),36425783632),((.product 54 6),205225027441),((.product 72 6),129103549214),((.product 90 56),44295645809),((.product 68 8),189773752893),((.product 71 8),32257592389),((.product 56 6),135992194),((.product 32 13),21739358459),((.product 91 13),2757254637),((.product 61 13),13205878765),((.product 92 13),25942188069),((.product 63 13),965971460),((.product 56 56),47844859129),((.product 64 8),43658982803),((.product 63 56),29388949871),((.product 94 56),687888767),((.product 86 79),662885718),((.product 82 73),48694329516),((.product 82 72),60070294688),((.product 83 61),6107452128),((.product 93 4),4237102088),((.product 82 18),16246770244),((.product 72 70),662885715),((.product 70 63),10475057934),((.product 91 70),5237528967),((.product 70 50),52547261859),((.product 72 71),51884376140),((.product 71 69),45371386754),((.product 71 54),5283571167),((.product 63 61),79999999999),((.product 94 63),358580315),((.product 94 71),2436882547),((.product 68 54),126640443963),((.product 86 0),40093608978),((.product 91 54),26220270765),((.product 93 0),11444993292),((.product 94 68),54016953285),((.product 88 86),12805372607),((.product 93 86),5260550067),((.product 91 91),1324551775),((.product 94 91),3904134651),((.product 93 88),10362239298),((.product 93 93),5945847054),((.product 93 27),379070618),((.product 93 39),2170508599),((.product 93 34),7738016831),((.product 90 47),2952391004),((.product 93 43),294182217)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1871,4,104672390788,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,196140597468,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,5,18804453000,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,7,8738146892,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,132387325450,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14448,7,13771707357,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,18874527658,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,506610851387,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 25 0),4960308003),((.product 69 44),2720962000),((.product 69 43),10175714304),((.product 69 22),1556876706),((.product 69 21),3644352),((.product 69 38),303605239),((.five 5602888828),148603),((.product 88 50),7506136625),((.product 93 61),2707652193),((.product 89 61),6729611636),((.product 90 61),2898931565),((.product 94 61),19030769701),((.product 88 61),5029893768),((.product 86 50),3599233210),((.product 90 51),334891680),((.product 86 51),9881207587),((.product 86 68),8387559175),((.product 86 69),6610816119),((.product 93 92),1527790509),((.product 92 0),13220684246),((.product 72 42),540125944),((.product 72 20),786000507),((.product 72 21),141255758),((.product 72 39),30701620),((.product 72 27),159574234),((.product 88 63),18646988725),((.product 86 71),12483565531),((.product 86 74),6042368579),((.product 85 72),16696048490),((.product 90 72),5527079685),((.product 86 55),3412022586),((.product 75 0),2363797476),((.product 93 58),1931942025),((.product 93 70),4439962926),((.product 72 2),6926294561),((.product 82 44),1071398715),((.product 82 24),9234702180),((.product 82 45),2401605199),((.product 82 20),2161474270),((.product 82 48),12817961670),((.product 82 37),14274206046),((.product 82 22),7731593260),((.product 82 36),1544832582),((.product 88 82),7921284480),((.product 86 82),24242607236),((.product 64 51),15084384962),((.product 64 58),12126175126),((.product 54 6),258536784103),((.product 72 6),205741908473),((.product 68 8),342954339434),((.product 69 8),43301065777),((.product 71 8),116754158137),((.product 88 13),18626252531),((.product 34 13),2637206690),((.product 56 56),4391888451),((.product 77 50),18346523258),((.product 94 8),13233925098),((.product 90 8),11636874752),((.product 93 8),22393131054),((.product 86 78),5652101194),((.product 86 64),16040529870),((.product 93 79),277039346),((.product 82 70),81164023730),((.product 82 52),7973438283),((.product 82 17),13707419433),((.product 82 15),10497109502),((.product 71 70),60423096118),((.product 71 58),12422770190),((.product 70 62),38444098145),((.product 62 58),16131838136),((.product 91 70),3268249458),((.product 91 58),3390472698),((.product 70 50),7154133692),((.product 91 52),2743504344),((.product 72 71),10133410956),((.product 71 54),4791151037),((.product 72 51),27139231034),((.product 63 51),18874527658),((.product 63 61),80000000000),((.product 71 61),42250944684),((.product 92 69),5330668460),((.product 88 0),17030340904),((.product 91 54),1194528473),((.product 68 51),45048634665),((.product 51 50),13519927481),((.product 88 86),2078642078),((.product 50 50),399262586),((.product 93 84),16538128558),((.product 34 0),2988403153),((.product 43 0),16891903729),((.product 86 22),200681984),((.product 86 41),199227099),((.product 86 45),95695437),((.product 69 33),511457879),((.product 69 18),1216666341),((.product 69 14),1597126185)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨4639,5,29771530,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4639,6,17323724,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,7,107340700,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14384,7,196951984,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,85046844,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,307949959,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10913,12,67368188,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10401,12,150225233,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1374,12,12611181,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1886,12,25410657,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 47 26),315499),((.product 86 25),8667899),((.product 86 33),8474972),((.product 61 44),1280527),((.product 91 34),616836),((.product 61 34),13566152),((.product 62 43),8838351),((.product 91 36),2093279),((.product 61 27),10765264),((.five 2026489427),950),((.five 5602835703),673),((.product 86 68),6893025),((.product 86 54),21149601),((.product 92 91),22575069),((.product 92 61),37656442),((.product 72 41),2682060),((.product 72 47),46215844),((.product 90 75),3780096),((.product 86 72),56802671),((.product 70 44),12917123),((.product 70 47),10496167),((.product 86 52),4290282),((.product 90 58),6762607),((.product 86 58),17067815),((.product 70 0),1960358),((.product 92 58),56723286),((.product 50 3),81656),((.product 54 3),48911912),((.product 69 3),27285779),((.product 72 3),49586184),((.product 58 3),11720119),((.product 70 3),27772519),((.product 82 48),6387389),((.product 82 47),32670290),((.product 82 34),31524836),((.product 82 22),232702),((.product 82 36),8991648),((.product 86 82),69322667),((.product 92 82),28468336),((.product 82 60),35162205),((.product 54 6),41487433),((.product 72 6),68247715),((.product 58 6),24475221),((.product 68 8),279461733),((.product 68 9),120002612),((.product 69 9),30461646),((.product 72 9),69271354),((.product 92 11),3901176),((.product 90 11),20363804),((.product 89 8),33684094),((.product 92 80),18057768),((.product 86 80),16370181),((.product 86 5),34858854),((.product 92 4),13512721),((.product 82 33),6387389),((.product 82 26),8008419),((.product 82 15),2812553),((.product 82 14),19628324),((.product 92 3),118715),((.product 88 3),22693434),((.product 84 3),9489478),((.product 75 70),44396288),((.product 70 25),2808551),((.product 75 72),27302485),((.product 75 63),29955608),((.product 93 72),7211362),((.product 72 68),40997915),((.product 75 61),12611181),((.product 72 15),5627222),((.product 72 25),22172286),((.product 72 14),8146218),((.product 93 69),31845776),((.product 93 62),10527784),((.product 92 88),13229456),((.product 93 50),1258818),((.product 69 69),49267099),((.product 68 54),48040309),((.product 69 51),27249677),((.product 91 54),2745733),((.product 91 62),8312093),((.product 68 50),47190619),((.product 90 87),5760569),((.product 90 84),4926173),((.product 86 35),3088192),((.product 43 0),3942241),((.product 86 34),2245288),((.product 86 47),4882261),((.product 86 46),3898118),((.product 62 33),6740288),((.product 61 33),1280527),((.product 91 18),7828641),((.product 91 14),2123204),((.product 43 34),2112705),((.product 25 25),504447)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1807,7,253084648500,⟨2,[(61,2),(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14384,7,86944045914,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,75466284071,⟨2,[(87,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨4639,10,93830703012,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,490674318493,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 43 25),8534863702),((.product 47 33),2724055476),((.product 90 18),40114777618),((.product 90 33),3604017217),((.product 86 33),6669296986),((.product 93 14),3208034431),((.product 92 14),1209947394),((.product 92 25),3744619798),((.product 93 26),4556671449),((.product 92 26),9287422287),((.product 69 20),1824964132),((.product 69 47),6572931613),((.product 61 27),29038737448),((.product 61 35),16872309900),((.product 69 36),12537541847),((.five 5602888828),559541),((.product 94 90),7030129125),((.product 91 84),19124820660),((.product 91 88),746054520),((.product 86 62),41451458629),((.product 86 66),10362266859),((.product 94 92),8357245337),((.product 93 91),4103299855),((.product 92 91),3969392635),((.product 93 61),20401721665),((.product 92 68),12171209945),((.product 92 69),24084170253),((.product 72 44),9136298422),((.product 72 41),2272596844),((.product 72 20),3890961260),((.product 63 39),7517934003),((.product 86 71),27755858436),((.product 93 71),9325681496),((.product 92 63),22764227643),((.product 92 72),18359636539),((.product 93 55),21893830703),((.product 86 70),3332137734),((.product 69 2),5375418463),((.product 92 58),5356288858),((.product 51 3),14060258251),((.product 62 3),28120516499),((.product 69 3),42945958841),((.product 82 20),10000956482),((.product 82 48),25382113820),((.product 82 22),29427068389),((.product 82 36),17908177906),((.product 82 35),23334289813),((.product 86 83),11035389766),((.product 92 83),7938785270),((.product 79 70),42180774748),((.product 94 6),100717360117),((.product 68 8),512309899569),((.product 33 13),6764227642),((.product 43 13),5237685319),((.product 86 8),23385939742),((.product 93 6),130243902443),((.product 36 6),10972740318),((.product 88 79),21090387374),((.product 64 47),4307986609),((.product 82 53),3046389289),((.product 91 82),50279770437),((.product 82 33),4950741272),((.product 82 18),4381635580),((.product 82 26),2094691537),((.product 84 2),39741750361),((.product 72 32),10387374461),((.product 72 26),2054519369),((.product 93 93),7718794834),((.product 93 86),6728837877),((.product 91 54),64878048785),((.product 86 27),1938067911),((.product 86 36),1660927786),((.product 86 39),2207077953),((.product 90 36),378766141),((.product 93 21),120516499),((.product 92 47),8450502152),((.product 93 28),2157819224),((.product 43 0),91297943570),((.product 86 31),1344571975),((.product 86 47),4020803444),((.product 86 28),2884983262),((.product 90 47),9432329028),((.product 90 43),1815877572),((.product 62 33),4874222861),((.product 69 32),14741272118),((.product 61 33),14144428503),((.product 91 18),29951219512),((.product 69 14),9423242465),((.product 91 25),1865136299),((.product 36 36),984791966),((.product 43 27),2283309421),((.product 47 47),4353897657)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1807,7,164995580,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14384,7,225489329,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,10,111049375,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,498465715,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 90 15),76609),((.product 90 33),423997),((.product 93 25),5845863),((.product 93 26),3546000),((.product 93 33),435650),((.product 91 34),729469),((.product 91 16),216147),((.product 69 45),423997),((.product 69 47),24779062),((.product 69 16),423997),((.product 91 36),7401415),((.product 69 35),5805209),((.five 5602888828),1726),((.product 90 50),24743234),((.product 94 91),4570758),((.product 88 61),20574572),((.product 91 86),4656842),((.product 86 61),21084773),((.product 88 51),10919939),((.product 86 51),25714919),((.product 87 62),11800732),((.product 86 68),11661119),((.product 90 54),60309062),((.product 93 91),120679440),((.product 92 61),26751479),((.product 92 62),8375426),((.product 72 46),763503),((.product 75 43),28377575),((.product 72 16),19898),((.product 93 72),36781836),((.product 92 72),6936793),((.product 61 2),71876491),((.product 86 70),18752897),((.product 51 3),15311277),((.product 69 3),8648587),((.product 82 43),13368183),((.product 82 48),30383887),((.product 82 34),1716757),((.product 82 36),45989691),((.product 86 82),44043746),((.product 86 83),12766763),((.product 92 82),38128236),((.product 63 4),68764996),((.product 79 61),8599571),((.product 79 62),6528602),((.product 64 54),32062129),((.product 79 72),52373248),((.product 79 70),57595656),((.product 83 79),6528602),((.product 18 6),30524233),((.product 54 6),159447917),((.product 68 8),481883071),((.product 63 8),30755146),((.product 71 9),8782675),((.product 86 13),6818838),((.product 64 8),9456380),((.product 82 56),65623816),((.product 92 8),16597104),((.product 90 8),11956366),((.product 94 8),52506630),((.product 89 8),947089),((.product 86 64),5666337),((.product 92 4),5111125),((.product 82 32),19667887),((.product 82 26),13844551),((.product 82 14),18285768),((.product 70 69),14933604),((.product 72 69),49562673),((.product 72 62),26740233),((.product 72 53),20477298),((.product 63 61),15754523),((.product 72 15),1272485),((.product 75 25),3684554),((.product 93 90),120585335),((.product 68 54),38590731),((.product 69 51),2591369),((.product 69 61),40654140),((.product 86 86),15207008),((.product 91 50),32804016),((.product 93 35),1650041),((.product 93 38),111042),((.product 86 36),5144970),((.product 94 39),2183988),((.product 93 34),1881871),((.product 93 23),62715),((.product 93 47),5080217),((.product 93 20),2362279),((.product 93 41),15712),((.product 93 44),731287),((.product 86 47),11969640),((.product 86 46),82406),((.product 94 43),27333628),((.product 69 26),3651494),((.product 91 18),14399018),((.product 91 25),7655217),((.product 47 47),5424927),((.product 47 43),3876752),((.product 33 25),45460)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14497 (.cut 4415 (.normal d0) (.cut 13407 (.normal d1) (.normal d2))) (.cut 10913 (.normal d3) (.cut 4447 (.normal d4) (.normal d5))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 14497)).push (cutRow 4415))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 14497)).push (flip (cutRow 4415))).push (cutRow 13407))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (cutRow 14497)).push (flip (cutRow 4415))).push (flip (cutRow 13407)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((base.push (flip (cutRow 14497))).push (cutRow 10913))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (flip (cutRow 14497))).push (flip (cutRow 10913))).push (cutRow 4447))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 14497))).push (flip (cutRow 10913))).push (flip (cutRow 4447)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)
end H14Root10400.C067

namespace H14Root10400.C068
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(-1,16383,2,4639),(1,16383,-2,4223)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨11744,9,484503968,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨4223,9,6726190,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4191,9,42777778,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4159,11,53591270,⟨2,[(92,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1807,7,248452381,⟨2,[(61,2),(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,163948413,⟨2,[(87,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩],[((.product 27 25),4422222),((.product 32 0),7984127),((.product 61 44),1236111),((.product 61 43),10472222),((.product 62 28),545635),((.product 69 43),7984127),((.five 5602888828),4183),((.product 63 43),4335317),((.product 72 28),545635),((.product 63 38),9007937),((.product 91 71),24017857),((.product 88 63),15575397),((.product 86 71),11017196),((.product 86 63),3120370),((.product 68 2),39920635),((.product 82 28),16500794),((.product 82 44),30612698),((.product 82 34),4887302),((.product 82 36),13575794),((.product 91 83),58446429),((.product 82 0),992063),((.product 82 3),16875000),((.product 92 79),27068452),((.product 79 50),38829365),((.product 64 62),45089286),((.product 68 64),31587302),((.product 72 64),28859127),((.product 25 6),38557540),((.product 33 6),2496296),((.product 92 6),215430886),((.product 50 6),54167989),((.product 68 8),484503968),((.product 64 56),13452381),((.product 56 6),57916667),((.product 43 13),23603175),((.product 83 56),6180556),((.product 82 56),24966270),((.product 71 56),48035714),((.product 91 6),130758929),((.product 35 6),21325132),((.product 36 6),333598),((.product 20 6),40720238),((.product 28 6),9305291),((.product 91 79),186895833),((.product 91 64),6726190),((.product 83 70),60317460),((.product 82 71),143438492),((.product 82 62),65511905),((.product 82 18),17149206),((.product 82 14),10633333),((.product 43 3),31041667),((.product 86 2),13719577),((.product 75 71),15793651),((.product 71 68),15793651),((.product 71 62),5119048),((.product 71 61),93075397),((.product 92 71),22738095),((.product 63 14),2690476),((.product 86 0),13719577),((.product 86 47),9099471),((.product 86 44),6031746),((.product 86 28),3782804),((.product 43 27),4581349),((.product 47 47),10272222)]⟩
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
end H14Root10400.C068

namespace H14Root10400.C069
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4223),(1,16383,-2,5215)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4191,5,30285894,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨4127,9,51517888,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5215,9,203697,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,341724397,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,86422361,⟨2,[(61,2),(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11488,2,258927974,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14448,7,230917790,⟨2,[(87,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩],[((.product 90 25),5118469),((.product 91 25),4647448),((.product 86 29),42853),((.product 61 20),9305113),((.product 93 19),342072),((.product 61 38),5359962),((.product 61 35),5944713),((.product 91 50),93311323),((.product 85 61),44798056),((.product 93 87),2395851),((.product 92 53),632349),((.product 94 86),10874878),((.product 92 54),28325480),((.product 62 0),10306052),((.product 69 0),11804260),((.product 75 43),13338683),((.product 75 35),285769),((.product 72 0),7252381),((.product 75 0),27969660),((.product 92 70),8049713),((.product 86 58),20603009),((.product 86 70),8254431),((.product 50 3),619546),((.product 82 44),3700687),((.product 82 43),38131496),((.product 82 20),3917525),((.product 82 47),32972501),((.product 82 37),3142523),((.product 82 36),30612123),((.product 86 82),52627538),((.product 93 79),1236701),((.product 61 5),53145030),((.product 64 61),40857096),((.product 82 78),20081618),((.product 33 6),2441254),((.product 80 61),1659674),((.product 62 8),43138070),((.product 68 8),92982147),((.product 50 10),9360952),((.product 68 10),23636772),((.product 68 12),27695847),((.product 92 10),73709038),((.product 86 9),1770124),((.product 62 56),26726301),((.product 86 8),11449219),((.product 77 50),19975901),((.product 91 6),72254750),((.product 86 5),3263283),((.product 83 83),12930935),((.product 83 70),24521289),((.product 82 70),86899721),((.product 82 62),100746719),((.product 94 82),46482997),((.product 83 50),927897),((.product 82 14),16508685),((.product 91 3),137369118),((.product 93 73),4996726),((.product 70 70),5426478),((.product 72 70),3581574),((.product 61 58),17327560),((.product 70 50),3765446),((.product 93 70),21958532),((.product 61 52),12736667),((.product 93 52),4782733),((.product 74 74),1701482),((.product 72 69),35992336),((.product 72 62),60701627),((.product 94 75),22988091),((.product 93 55),16135590),((.product 75 25),4580876),((.product 75 14),2687163),((.product 69 62),9722879),((.product 62 62),273045),((.product 86 0),1122887),((.product 93 54),35927811),((.product 90 0),8965234),((.product 68 50),20983415),((.product 91 86),62038281),((.product 91 90),18661238),((.product 50 50),3117770),((.product 93 93),5996962),((.product 92 88),8480294),((.product 92 84),3508168),((.product 36 0),8755281),((.product 86 35),391241),((.product 86 36),1055656),((.product 91 47),14851136),((.product 91 41),1074603),((.product 91 43),3260198),((.product 61 15),1044048),((.product 61 25),11584804),((.product 25 25),824572),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),50712),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),100764)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4191,5,73822325,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨4127,9,118946042,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,9,202528484,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10720,9,247511674,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,111149864,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,246041612,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩],[((.product 39 25),68136),((.product 36 25),2108178),((.product 27 25),1528015),((.product 92 17),11134497),((.product 86 15),1587673),((.product 25 0),3468903),((.product 92 33),1729585),((.product 61 20),12349128),((.product 69 47),12380105),((.product 69 34),1777820),((.product 61 36),1349070),((.product 61 38),10427917),((.product 69 36),19921273),((.product 69 35),4861643),((.product 93 92),14246253),((.product 91 50),4310353),((.product 91 61),29173354),((.product 94 50),827453),((.product 91 68),17975790),((.product 86 62),7260830),((.product 68 0),126653034),((.product 72 20),4971697),((.product 72 47),20451555),((.product 63 39),4826759),((.product 86 63),35144211),((.product 91 75),1366575),((.product 94 71),983224),((.product 94 74),2910858),((.product 72 0),87468760),((.product 70 44),2510203),((.product 70 48),8998732),((.product 86 57),3327698),((.product 68 2),52094731),((.product 63 3),34372175),((.product 82 20),13401150),((.product 82 36),9556170),((.product 82 35),19921519),((.product 91 82),30385092),((.product 79 68),1337717),((.product 54 6),20236930),((.product 86 56),3471930),((.product 68 8),154219633),((.product 69 8),55422441),((.product 72 8),16352052),((.product 70 8),84928770),((.product 56 3),11101721),((.product 56 6),44189615),((.product 70 10),24780041),((.product 68 12),55352168),((.product 25 13),12570925),((.product 86 13),45685831),((.product 91 10),18714048),((.product 62 56),18454741),((.product 86 8),3918159),((.product 77 50),33789013),((.product 93 56),2252707),((.product 94 6),28792185),((.product 87 79),67707549),((.product 91 79),1055126),((.product 88 79),6372255),((.product 83 70),16238966),((.product 82 66),22143947),((.product 82 26),20275197),((.product 82 14),8822481),((.product 91 3),18501377),((.product 70 61),2269119),((.product 93 70),20183503),((.product 75 50),30265220),((.product 72 26),1186791),((.product 63 32),640732),((.square #[-1,6,-9,12,-7,-11,8,4,-2,4,-12,-3,-5,6]),18804),((.product 68 54),58865863),((.product 93 69),6105980),((.product 62 50),12531123),((.product 94 92),13745036),((.product 86 86),6859722),((.product 91 86),1635984),((.product 92 86),7300204),((.product 61 61),46255069),((.product 92 91),401307),((.product 92 88),24107516),((.product 86 36),6627939),((.product 43 0),11411594),((.product 86 47),5113055),((.product 86 48),4787697),((.product 86 46),1499014),((.product 92 43),1535170),((.product 92 44),1577177),((.product 69 32),7113432),((.product 61 33),10151073),((.product 61 14),18205364),((.product 36 36),1595731),((.product 43 27),3192752),((.product 43 39),1870794),((.product 47 47),6700992),((.product 43 43),1993486),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),115655),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),71879)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 4891 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 4891))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 4891)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C069

namespace H14Root10400.C070
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4223),(-1,16383,2,5215),(1,16383,-2,4191)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1551,7,106734277,⟨5,[(25,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14704,7,210798330,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,178193930,⟨2,[(94,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11744,9,59052071,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,10,169315028,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨3269,13,175283063,⟨2,[(68,2),(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨4922,13,100623302,⟨2,[(95,1)]⟩,⟨2,[(68,2),(91,1)]⟩⟩],[((.product 91 14),18915098),((.product 92 25),8671243),((.product 91 26),12473401),((.product 86 26),2657129),((.product 92 18),5914751),((.product 95 25),15426519),((.product 95 17),193770),((.product 68 43),29066647),((.product 62 47),13344906),((.product 68 47),12465163),((.product 69 47),5473239),((.product 61 19),316444),((.product 69 36),3850365),((.product 94 92),78424621),((.product 93 61),89773390),((.product 91 61),174174713),((.product 86 50),30364241),((.product 86 61),24222933),((.product 91 68),113676879),((.product 86 68),26858381),((.product 53 0),3416653),((.product 72 43),2285777),((.product 86 75),13711728),((.product 95 72),32183196),((.product 91 70),3693626),((.product 50 3),70076664),((.product 61 3),20171400),((.product 62 3),46026733),((.product 68 3),14922222),((.product 82 44),6024225),((.product 82 47),35242464),((.product 82 36),28044311),((.product 50 4),18437595),((.product 91 82),119933904),((.product 86 82),67513143),((.product 95 82),12004051),((.product 79 61),112513048),((.product 79 62),5191983),((.product 79 72),7630275),((.product 79 70),28354176),((.product 82 78),62861375),((.product 53 6),110118560),((.product 69 8),3811797),((.product 72 8),7108523),((.product 70 8),46636123),((.product 77 3),10613653),((.product 83 8),17742309),((.product 77 6),9658482),((.product 79 8),73801447),((.product 77 50),4523124),((.product 95 79),32689365),((.product 86 79),34145071),((.product 79 47),3610201),((.product 82 70),26849730),((.product 82 62),40368926),((.product 82 32),32135794),((.product 82 14),36150622),((.product 95 3),12572962),((.product 91 3),192571323),((.product 93 3),9536960),((.product 70 51),10620253),((.product 72 53),2529138),((.product 94 72),4135285),((.product 72 25),10625675),((.product 95 95),5404638),((.product 95 86),24941425),((.product 68 62),135227374),((.product 62 62),18432246),((.product 94 69),25587790),((.product 62 50),49579123),((.product 94 68),42034240),((.product 86 86),2236183),((.product 91 86),53777182),((.product 90 86),33455633),((.product 92 86),7794078),((.product 91 91),46477727),((.product 93 91),31242995),((.product 94 50),45286074),((.product 93 93),38184729),((.product 92 91),11502741),((.product 86 22),335894),((.product 86 42),3510817),((.product 92 47),8932763),((.product 91 48),5136552),((.product 91 43),31856198),((.product 92 43),18393911),((.product 61 32),6381792),((.product 61 26),6804970),((.product 69 25),5355703),((.product 68 25),13560695),((.product 61 25),20863626),((.product 50 25),11116350),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),39961),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),128618),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),179207),((.square #[9,2,10,3,-5,-4,-6,5,-5,-4,3,-1,-12,-4]),625537)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14704,7,330572837,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,244210428,⟨2,[(94,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11168,10,425216736,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 86 49),525710),((.product 92 25),15931747),((.product 91 25),13937705),((.product 86 17),217768),((.product 93 26),15184168),((.product 91 26),16426597),((.product 92 18),897580),((.product 92 33),677775),((.product 61 44),198191),((.product 61 20),25855307),((.product 61 23),239830),((.product 69 44),6612606),((.product 69 48),1243394),((.product 61 36),6866971),((.product 61 27),1503583),((.product 69 35),10988943),((.product 94 92),71683341),((.product 86 50),44078537),((.product 91 53),33901460),((.product 93 62),41179611),((.product 91 68),75208937),((.product 86 68),27959137),((.product 69 0),14766678),((.product 95 92),7986413),((.product 95 91),11705224),((.product 74 43),6497735),((.product 86 71),10056542),((.product 86 63),14620606),((.product 93 75),42907404),((.product 86 72),24791084),((.product 86 75),35522747),((.product 75 0),16221978),((.product 70 44),6418446),((.product 70 43),22740371),((.product 91 70),25619651),((.product 86 70),5192875),((.product 70 0),8940858),((.product 82 28),12247396),((.product 82 44),1854480),((.product 82 37),13766122),((.product 82 36),14361818),((.product 92 82),50184803),((.product 86 83),8832874),((.product 95 79),2032623),((.product 69 8),220410499),((.product 71 8),170072686),((.product 70 8),213657731),((.product 82 9),45338238),((.product 68 56),35419538),((.product 77 50),64642156),((.product 92 8),60903363),((.product 91 78),29598300),((.product 82 82),32199549),((.product 83 72),25618629),((.product 82 71),12481387),((.product 82 68),59052556),((.product 82 65),15853914),((.product 92 4),30020261),((.product 82 26),11486997),((.product 71 70),43919402),((.product 95 70),10685982),((.product 68 58),29271485),((.product 70 61),71020281),((.product 70 50),22827265),((.product 75 75),24892617),((.product 72 72),32626176),((.product 75 74),4759810),((.product 74 72),2719061),((.product 72 71),56567592),((.product 95 71),41471582),((.product 72 68),71892782),((.product 61 55),24331596),((.product 75 50),74621835),((.product 94 71),1895097),((.product 74 26),1437117),((.product 95 95),4755663),((.product 95 61),19891588),((.product 95 50),42829576),((.product 68 54),54819810),((.product 68 62),13558539),((.product 62 50),49919032),((.product 94 68),70707528),((.product 86 86),15486855),((.product 91 86),34242987),((.product 93 86),8984136),((.product 92 86),1988220),((.product 93 91),12309096),((.product 94 50),20166362),((.product 92 91),51031292),((.product 91 36),4104781),((.product 91 39),7181485),((.product 92 34),1633603),((.product 93 20),4999367),((.product 92 43),13643723),((.product 61 18),6882915),((.product 61 32),6583743),((.product 69 25),12129487),((.product 61 14),17013689),((.product 34 34),40699),((.product 47 47),620722),((.product 25 25),5461408),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),133565)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 4922 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 4922))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 4922)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C070

namespace H14Root10400.C071
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4223),(-1,16383,2,5215),(-1,16383,2,4191),(1,16383,-2,5151)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨11168,6,17433213,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,11270683,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10720,9,288554787,⟨2,[(88,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11744,9,108646146,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1887,7,92096798,⟨2,[(96,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1887,12,78634909,⟨2,[(96,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,12,281998770,⟨5,[(43,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10656,12,102438627,⟨2,[(85,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨11168,12,4377499,⟨2,[(93,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨12192,12,14548567,⟨2,[(94,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 61 46),1212352),((.product 54 43),11059412),((.product 54 47),18243329),((.product 54 35),1556250),((.product 69 35),9243802),((.product 95 94),10743496),((.product 96 86),26104015),((.product 94 62),7885804),((.product 84 68),121297891),((.product 86 68),74857893),((.product 94 54),70343758),((.product 86 69),2514696),((.product 72 40),904449),((.product 72 16),2354445),((.product 86 74),32838532),((.product 84 72),22671974),((.product 87 72),23525520),((.product 94 75),22346382),((.product 70 44),5108154),((.product 94 70),39666631),((.product 68 3),8209526),((.product 69 3),3652457),((.product 84 82),20876625),((.product 84 83),49130686),((.product 88 83),7079586),((.product 61 4),47385833),((.product 87 83),31853849),((.product 86 82),49848888),((.product 79 53),21888312),((.product 62 6),53960771),((.product 72 6),197371003),((.product 82 80),9463033),((.product 32 8),6705331),((.product 66 8),16621449),((.product 71 8),234260432),((.product 74 8),55923555),((.product 70 8),122346445),((.product 32 10),44616904),((.product 96 10),106280692),((.product 51 10),54092108),((.product 72 10),67781583),((.product 82 10),55183813),((.product 86 10),37447030),((.product 22 10),1305571),((.product 77 72),95067406),((.product 72 56),7400661),((.product 77 68),14496114),((.product 61 56),67961809),((.product 94 8),97005052),((.product 79 79),3652457),((.product 91 79),115945601),((.product 82 70),93029148),((.product 82 69),32976403),((.product 82 53),24213295),((.product 83 61),34743820),((.product 82 61),44537993),((.product 95 82),51246090),((.product 94 4),22606415),((.product 70 68),46163363),((.product 96 70),4380305),((.product 74 72),59508795),((.product 72 68),95065908),((.product 72 53),4818432),((.product 75 61),2718654),((.product 96 75),15833071),((.product 74 61),793844),((.product 72 33),1666145),((.product 68 54),51192755),((.product 95 69),23782126),((.product 69 50),13790003),((.product 95 68),46310119),((.product 95 62),14275670),((.product 62 50),23033754),((.product 61 53),159762),((.product 86 86),5226305),((.product 86 84),22733464),((.product 93 86),14799681),((.product 96 95),33140177),((.product 96 96),28661576),((.product 86 39),1818980),((.product 86 40),876061),((.product 86 41),10217271),((.product 69 26),8513311),((.product 54 26),825758),((.product 61 32),10311186),((.product 95 26),2554077),((.product 62 17),730491),((.product 69 25),11043486),((.product 62 25),4556738),((.product 61 49),3939202)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨11168,6,41629891,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,30597234,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10720,9,301853486,⟨2,[(88,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11744,9,71932921,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1119,12,42953810,⟨2,[(97,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨95,12,26331274,⟨2,[(97,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1631,8,93556929,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14496,8,253751103,⟨2,[(96,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨10656,12,119152692,⟨2,[(85,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨1567,7,18240659,⟨2,[(97,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 43 25),1265078),((.product 96 25),5725213),((.product 86 33),1091497),((.product 61 47),27496322),((.product 61 39),29420418),((.product 97 93),21145925),((.product 95 93),2353633),((.product 94 61),55545749),((.product 87 61),7384525),((.product 97 86),23619447),((.product 86 50),70639894),((.product 86 61),53490733),((.product 88 68),126287143),((.product 86 68),54710209),((.product 96 69),152883201),((.product 94 54),132465431),((.product 94 69),3662842),((.product 72 20),7384525),((.product 72 47),15796558),((.product 96 71),21697558),((.product 85 72),19880847),((.product 94 72),69715357),((.product 88 72),35661224),((.product 86 75),37425713),((.product 96 70),82377170),((.product 94 70),60164754),((.product 75 3),1176817),((.product 96 82),23720212),((.product 96 83),36069432),((.product 88 83),89746984),((.product 61 4),6737276),((.product 87 82),8936452),((.product 83 4),6737276),((.product 61 8),167049132),((.product 69 8),157516917),((.product 71 8),227125625),((.product 70 8),168431892),((.product 82 8),5148573),((.product 83 8),133862901),((.product 95 10),20594292),((.product 68 10),8531921),((.product 72 10),48984996),((.product 96 10),21476905),((.product 77 72),34925713),((.product 94 8),66563695),((.product 96 8),15077964),((.product 86 7),1599000),((.product 91 79),73992351),((.product 83 82),53618711),((.product 83 70),35745808),((.product 82 70),53618711),((.product 82 69),10914975),((.product 82 54),53618711),((.product 83 53),35745808),((.product 95 82),44682259),((.product 91 3),22138864),((.product 70 68),35745808),((.product 70 61),43659900),((.product 95 70),661959),((.product 74 72),59933069),((.product 75 62),23830538),((.product 72 68),71848338),((.product 72 50),149518241),((.product 72 33),2182995),((.product 69 68),10914975),((.product 68 54),35745808),((.product 95 69),661959),((.product 69 50),151927037),((.product 62 61),18652545),((.product 68 50),16916740),((.product 62 50),215210356),((.product 97 68),90909091),((.product 86 86),18418653),((.product 87 86),22087379),((.product 88 86),29680788),((.product 94 86),22889821),((.product 93 86),10407473),((.product 95 61),21476905),((.product 94 91),8605472),((.product 50 50),1323919),((.product 96 94),113415711),((.product 96 96),49426302),((.product 96 48),8470138),((.product 61 32),19105619),((.product 69 25),10914975)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨11168,6,18834912,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,68948165,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10720,9,393383117,⟨2,[(88,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨95,12,41709984,⟨2,[(50,2),(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1119,12,65766248,⟨2,[(50,2),(91,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14496,0,101557005,⟨2,[(96,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨14496,4,46978009,⟨2,[(96,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨14752,4,200061272,⟨2,[(97,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨1375,9,37374231,⟨2,[(50,2),(91,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1615,4,25387058,⟨2,[(61,2),(91,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 86 14),1750014),((.product 61 44),368138),((.product 61 47),15136360),((.product 61 34),8335884),((.product 61 21),447769),((.product 91 50),4749613),((.product 95 91),9140444),((.product 84 61),12626156),((.product 86 61),32513043),((.product 97 62),28409160),((.product 84 68),69630225),((.product 88 62),45106130),((.product 91 68),9097605),((.product 97 54),57742590),((.product 94 54),135009158),((.product 61 0),83653368),((.product 86 69),20714790),((.product 72 45),561766),((.product 72 47),22810708),((.product 72 19),12233941),((.product 72 38),3552145),((.product 92 72),3854355),((.product 85 72),30786306),((.product 97 72),11520283),((.product 94 72),32924405),((.product 98 72),1509669),((.product 94 58),624881),((.product 94 70),46837880),((.product 61 2),130190937),((.product 69 3),13293931),((.product 88 83),2161683),((.product 91 83),10334280),((.product 61 4),93668424),((.product 87 82),35413616),((.product 86 82),49857992),((.product 62 4),4799529),((.product 82 4),20029375),((.product 79 70),47800640),((.product 61 8),19657064),((.product 86 77),15722377),((.product 69 8),327994600),((.product 71 8),128002268),((.product 70 8),177018384),((.product 82 8),226615954),((.product 62 10),1061155),((.product 69 10),30840961),((.product 82 10),90138749),((.product 77 69),2831320),((.product 77 62),13913282),((.product 94 8),176763197),((.product 93 8),91239462),((.product 86 79),48407493),((.product 87 79),37053238),((.product 88 79),38706684),((.product 84 79),108618161),((.product 82 70),4235920),((.product 82 58),65446619),((.product 82 69),72159943),((.product 95 82),3940622),((.product 86 3),2559248),((.product 97 3),7113654),((.product 71 70),15948293),((.product 70 69),10705928),((.product 70 62),20726145),((.product 62 52),4943750),((.product 61 58),2353866),((.product 95 58),3908512),((.product 70 50),56273659),((.product 71 54),25072663),((.product 72 50),74928131),((.product 72 32),14094575),((.product 72 26),5133776),((.product 72 49),3313391),((.product 98 86),3586006),((.product 68 54),34960162),((.product 95 54),13356677),((.product 69 50),12085016),((.product 54 50),182335441),((.product 62 61),120825573),((.product 62 50),86693682),((.product 88 86),20872725),((.product 94 86),6227853),((.product 97 86),17469464),((.product 95 61),31723721),((.product 95 95),15746285),((.product 95 50),1222813),((.product 94 91),21899041),((.product 50 50),7742332),((.product 97 94),9114066),((.product 97 97),21594435),((.product 86 36),6707566),((.product 86 20),4848185),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),35391),((.square #[12,-1,-6,-7,-2,-5,3,-3,-6,0,7,1,4,10]),22120)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14704,7,35558279,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,115839153,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10720,9,300731345,⟨2,[(88,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14497,4,122772230,⟨2,[(98,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14497,9,64868129,⟨2,[(98,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨14752,4,236194270,⟨2,[(97,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨11168,12,14011843,⟨2,[(93,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨95,12,94448360,⟨2,[(50,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨12192,12,15576391,⟨2,[(94,1)]⟩,⟨2,[(50,2),(88,1)]⟩⟩],[((.product 86 14),4916378),((.product 86 25),4364095),((.product 94 18),5921661),((.product 61 20),17233004),((.product 61 47),9980835),((.product 61 16),3170856),((.product 61 27),7243646),((.product 91 50),30732022),((.product 91 61),49994107),((.product 86 50),4383918),((.product 97 62),69099514),((.product 88 62),20069632),((.product 91 62),18194857),((.product 94 54),28599628),((.product 61 0),34561235),((.product 62 0),69751731),((.product 98 94),25125054),((.product 98 0),53513416),((.product 72 47),14100706),((.product 72 37),10413739),((.product 72 16),2162162),((.product 72 36),6890802),((.product 72 27),4977827),((.product 86 63),23403147),((.product 96 72),1903412),((.product 97 72),86741676),((.product 94 72),88845398),((.product 91 72),5168901),((.product 70 47),18297818),((.product 70 27),4352257),((.product 84 70),30883206),((.product 91 70),26107027),((.product 86 70),9994891),((.product 70 2),15502860),((.product 84 82),20504618),((.product 87 82),40509181),((.product 86 82),74895857),((.product 82 0),45075936),((.product 82 3),7511729),((.product 79 61),81490330),((.product 79 54),82038727),((.product 79 70),70766807),((.product 82 80),2967701),((.product 94 56),6335719),((.product 61 8),159723572),((.product 69 8),110801005),((.product 98 8),69125116),((.product 71 8),121850817),((.product 70 8),189384302),((.product 83 8),138707357),((.product 82 10),2109493),((.product 83 11),19120723),((.product 70 12),9093814),((.product 62 13),11676941),((.product 62 56),86674562),((.product 94 8),206868159),((.product 86 79),13568290),((.product 91 79),49217241),((.product 84 79),51310592),((.product 82 76),3592606),((.product 82 70),101000257),((.product 82 71),44285891),((.product 82 51),52043608),((.product 82 25),23179943),((.product 87 3),13784471),((.product 91 3),19176033),((.product 70 66),15505578),((.product 58 50),56941374),((.product 70 17),3253382),((.product 70 25),17055790),((.product 70 14),4773045),((.product 98 71),14794838),((.product 72 69),2492943),((.product 71 54),18209817),((.product 72 50),127102673),((.product 72 25),22932196),((.product 98 69),58825018),((.product 98 50),37861008),((.product 86 0),20163274),((.product 54 50),72854067),((.product 62 50),126816471),((.product 91 86),6572874),((.product 88 86),32571865),((.product 94 86),14128388),((.product 97 86),36876238),((.product 94 91),29145020),((.product 97 91),9582764),((.product 50 50),28829755),((.product 94 22),2216287),((.product 61 26),5573692),((.product 61 25),17906445),((.product 61 49),791880),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),415896),((.square #[12,-1,-6,-7,-2,-5,3,-3,-6,0,7,1,4,10]),50226)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1887 (.normal d0) (.cut 1631 (.normal d1) (.cut 1886 (.normal d2) (.normal d3))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 1887))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 1887))).push (cutRow 1631))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 1887))).push (flip (cutRow 1631))).push (cutRow 1886))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (flip (cutRow 1887))).push (flip (cutRow 1631))).push (flip (cutRow 1886)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩)
end H14Root10400.C071

namespace H14Root10400.C072
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4223),(-1,16383,2,5215),(-1,16383,2,4191),(-1,16383,2,5151)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14704,7,1801835,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11744,9,169444569,⟨2,[(91,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨11232,10,245189578,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1887,7,83064865,⟨2,[(97,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1887,12,87666842,⟨2,[(97,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10656,12,51760801,⟨2,[(85,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14368,7,63276598,⟨5,[(47,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨10400,12,297794912,⟨5,[(43,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 86 49),5708823),((.product 95 25),2211578),((.product 86 17),1229787),((.product 86 32),11052795),((.product 54 43),23056725),((.product 54 47),6869970),((.product 69 47),21288779),((.product 61 38),9160673),((.product 96 35),5318438),((.product 96 95),15368691),((.product 91 61),28155933),((.product 95 61),12095504),((.product 97 86),7190879),((.product 96 86),41826276),((.product 94 62),41660215),((.product 88 68),96350996),((.product 95 62),17174925),((.product 94 54),35684448),((.product 94 69),33077561),((.product 86 54),20281785),((.product 86 69),5578950),((.product 72 39),8421313),((.product 86 74),10814906),((.product 84 72),7132073),((.product 94 75),44734339),((.product 94 58),4947067),((.product 94 70),30737382),((.product 96 3),86910340),((.product 86 59),7950770),((.product 82 4),78908544),((.product 61 60),979330),((.product 79 68),14414679),((.product 82 81),73170732),((.product 54 6),40557243),((.product 72 6),121748700),((.product 72 7),27866018),((.product 14 8),8057310),((.product 33 8),2599813),((.product 68 8),379223276),((.product 71 8),257406570),((.product 70 8),77018407),((.product 71 10),34349850),((.product 82 77),6213721),((.product 77 72),5705063),((.product 91 8),34349850),((.product 94 8),7248055),((.product 92 8),40311038),((.product 47 8),38888936),((.product 91 79),207317073),((.product 82 70),87411278),((.product 82 51),10636876),((.product 83 61),28742523),((.product 97 82),34135834),((.product 76 72),32764503),((.product 72 52),34858508),((.product 68 58),54978250),((.product 70 61),42388876),((.product 97 70),1801835),((.product 70 32),3603670),((.product 72 68),124144254),((.product 75 61),3482367),((.product 96 71),2840165),((.product 72 15),19775570),((.product 72 25),4758291),((.product 96 69),33077561),((.product 97 69),33811506),((.product 68 53),54978250),((.product 96 68),134214014),((.product 97 68),7166624),((.product 97 62),16278552),((.product 86 84),10261221),((.product 90 86),9239975),((.product 61 61),60167169),((.product 97 96),35489066),((.product 97 50),65922676),((.product 86 36),7696507),((.product 86 45),2162981),((.product 69 32),16407538),((.product 61 33),10206255),((.product 61 18),9066852),((.product 61 26),5839853),((.product 62 25),8115187),((.product 62 14),2521689),((.product 61 15),2008537)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨11232,10,210750336,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨95,12,86266657,⟨2,[(98,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1631,8,35121158,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14496,8,227187171,⟨2,[(97,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10656,12,165585145,⟨2,[(85,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨1567,7,98890088,⟨2,[(98,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10720,12,176199444,⟨2,[(88,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 91 14),2071831),((.product 91 18),63163),((.product 69 44),2041843),((.product 98 91),8815545),((.product 95 50),24110613),((.product 97 61),150818005),((.product 94 61),60874374),((.product 86 50),83100785),((.product 95 62),40551037),((.product 95 68),170632248),((.product 86 68),10541145),((.product 97 69),85907771),((.product 94 54),46007507),((.product 94 69),60594515),((.product 86 69),10711943),((.product 69 0),4176498),((.product 97 72),103356697),((.product 93 72),97155709),((.product 94 72),58563398),((.product 91 72),89384481),((.product 87 72),43395614),((.product 86 75),32437769),((.product 97 70),125459685),((.product 94 58),32301165),((.product 94 70),32747738),((.product 91 70),1849776),((.product 86 67),8945955),((.product 50 3),83668890),((.product 86 76),6912490),((.product 70 3),4021812),((.product 97 83),91407583),((.product 86 83),15858445),((.product 72 4),34550815),((.product 82 4),79209575),((.product 79 61),23133835),((.product 79 70),17221607),((.product 82 79),38684164),((.product 61 8),179846122),((.product 86 77),18900585),((.product 68 8),262800558),((.product 69 8),40409757),((.product 71 8),342854957),((.product 82 8),146510713),((.product 83 8),58143997),((.product 68 9),420742376),((.product 77 68),32561212),((.product 95 8),53881550),((.product 91 8),75628468),((.product 77 50),52873897),((.product 79 79),4524539),((.product 91 79),67189524),((.product 97 79),39776377),((.product 82 82),51419903),((.product 83 70),2887455),((.product 82 58),39818521),((.product 82 69),60428818),((.product 82 68),20624679),((.product 82 61),23527109),((.product 96 82),13584153),((.product 91 3),36516334),((.product 72 70),2010906),((.product 70 68),21114515),((.product 70 61),28161101),((.product 98 70),33093811),((.product 75 72),50586503),((.product 74 72),16765965),((.product 75 69),6599897),((.product 69 55),180466),((.product 71 69),14758044),((.product 71 54),6084280),((.product 75 62),24551782),((.product 72 68),62226556),((.product 72 50),262438468),((.product 98 74),9955769),((.product 98 71),31459506),((.product 72 14),23976190),((.product 96 69),38859021),((.product 68 61),25858732),((.product 68 50),205591079),((.product 62 50),46208158),((.product 98 68),54920271),((.product 95 86),11933219),((.product 91 86),32276412),((.product 94 86),3233051),((.product 86 85),45994467),((.product 61 61),51303890),((.product 97 95),18674076),((.product 50 50),10433834),((.product 97 94),81582995),((.product 97 97),62104464),((.product 95 36),2632001),((.product 91 36),4911977),((.product 95 47),3963806),((.product 69 32),6599897),((.product 69 26),3209417),((.product 69 25),7727905),((.product 43 43),19859729),((.square #[12,-1,-6,-7,-2,-5,3,-3,-6,0,7,1,4,10]),12890)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨11744,9,289224686,⟨2,[(91,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨11232,10,44108647,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨7072,13,519885448,⟨2,[(99,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨15904,7,70597840,⟨2,[(99,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨15520,2,76183379,⟨2,[(99,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩],[((.product 98 49),10986026),((.product 36 14),13355362),((.product 95 29),18514525),((.product 50 42),112693725),((.product 50 45),21171760),((.product 50 37),88904715),((.product 69 16),412135),((.product 96 39),9718433),((.product 50 35),22025804),((.product 69 39),15555909),((.product 85 50),256118444),((.product 99 53),69440636),((.product 91 65),47542293),((.product 99 68),163233243),((.product 85 54),52225159),((.product 84 71),63109166),((.product 99 63),12513689),((.product 94 72),86004708),((.product 69 1),112380834),((.product 70 42),11424198),((.product 58 43),11836333),((.product 58 37),11012063),((.product 58 16),412135),((.product 70 38),11424198),((.product 97 58),9298941),((.product 90 70),80785654),((.product 95 76),100794505),((.product 79 69),114441507),((.product 68 8),612289013),((.product 69 8),184467441),((.product 73 8),593848223),((.product 82 9),80097009),((.product 25 10),16391955),((.product 82 10),293077805),((.product 25 11),11012063),((.product 95 13),11739468),((.product 86 11),28760023),((.product 92 11),28560495),((.product 48 10),77884950),((.product 87 9),247805096),((.product 87 8),291196847),((.product 27 8),92716716),((.product 31 8),40816098),((.product 77 32),79811),((.product 86 7),36382207),((.product 99 80),218926355),((.product 95 6),80103679),((.product 99 6),147815298),((.product 91 81),94586574),((.product 82 72),22918755),((.product 84 4),163710704),((.product 98 4),88763851),((.product 73 72),34601290),((.product 59 50),285836360),((.product 95 3),16290958),((.product 71 70),399055),((.product 70 51),2060673),((.product 86 2),56290181),((.product 91 2),83876664),((.product 99 2),483077007),((.product 67 50),242314047),((.product 72 29),6920258),((.product 72 17),18424267),((.product 69 61),34601290),((.product 62 50),227222429),((.product 87 86),14380011),((.product 86 39),5752005),((.product 99 36),8072322),((.product 99 16),58147909),((.product 99 31),8109540),((.product 99 22),31116991),((.product 86 43),57619815),((.product 86 24),1770410),((.product 91 47),5571458),((.product 98 47),36569949),((.product 84 48),9752020),((.product 95 20),51782478),((.product 91 44),46881774),((.product 54 17),412135),((.product 54 14),332323),((.product 96 25),48361008),((.product 41 22),2202413),((.product 43 43),31563091),((.product 33 14),19545801),((.product 96 49),439299)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14704,7,117343280,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11232,10,396984376,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨95,12,64916323,⟨2,[(99,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,12,121124859,⟨2,[(93,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨1119,9,129135049,⟨2,[(50,2),(91,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨14496,9,162749916,⟨2,[(97,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨14752,9,7746196,⟨2,[(98,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩],[((.product 86 49),3851329),((.product 95 14),8193238),((.product 86 14),14606366),((.product 95 33),980852),((.product 61 47),18883347),((.product 69 44),3098367),((.product 69 43),4248578),((.product 69 47),7694218),((.product 69 22),2730413),((.product 69 16),425000),((.product 98 61),137729595),((.product 88 61),30346403),((.product 86 51),2806001),((.product 98 62),2437186),((.product 91 62),16808432),((.product 91 68),23990226),((.product 95 62),85536271),((.product 95 68),31064058),((.product 86 62),14398552),((.product 86 68),17085585),((.product 97 69),23756047),((.product 94 54),120702601),((.product 61 0),70596044),((.product 72 47),19404538),((.product 72 37),1520303),((.product 72 36),7054355),((.product 91 71),15473163),((.product 95 71),38436805),((.product 86 74),9226882),((.product 94 72),38819241),((.product 61 1),7999356),((.product 86 75),5975119),((.product 94 58),17442129),((.product 94 70),30096488),((.product 61 2),102966431),((.product 97 82),5832690),((.product 95 82),44982287),((.product 86 82),28275242),((.product 61 5),59686415),((.product 79 70),52283602),((.product 25 8),21940768),((.product 15 8),2271201),((.product 86 56),4317747),((.product 68 8),258107534),((.product 69 8),134144935),((.product 71 8),210138877),((.product 70 8),171532214),((.product 83 8),190540603),((.product 83 9),319642620),((.product 82 10),59847006),((.product 79 9),70842083),((.product 77 72),25352888),((.product 95 8),4755190),((.product 94 8),212352458),((.product 48 8),27587009),((.product 44 8),5547877),((.product 91 79),67056816),((.product 98 79),36537208),((.product 82 82),35911105),((.product 82 58),30962275),((.product 82 68),100581044),((.product 82 62),26705141),((.product 86 3),5961415),((.product 98 3),55621653),((.product 70 70),5747488),((.product 62 58),12051185),((.product 61 58),95181616),((.product 70 50),164654973),((.product 58 50),7516281),((.product 52 50),1015044),((.product 72 63),57338790),((.product 71 54),35201583),((.product 75 62),62609460),((.product 72 32),14044900),((.product 72 29),5743588),((.product 72 25),13709083),((.product 72 14),3009613),((.product 68 54),27831819),((.product 96 69),35322668),((.product 54 50),9043709),((.product 62 50),172303199),((.product 51 50),232334232),((.product 94 86),3717153),((.product 95 95),8426885),((.product 91 91),11852381),((.product 95 94),2317804),((.product 94 91),19049581),((.product 98 98),21044759),((.product 98 97),15934379),((.product 95 47),2799209),((.product 69 32),3804324),((.product 69 26),2771773),((.product 61 33),16489934),((.product 61 25),29041920),((.product 61 14),6529864),((.square #[9,2,10,3,-5,-4,-6,5,-5,-4,3,-1,-12,-4]),787962),((.square #[12,-1,-6,-7,-2,-5,3,-3,-6,0,7,1,4,10]),28524)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨12256,12,26127628,⟨2,[(96,1)]⟩,⟨5,[(14,1)]⟩⟩,⟨14387,7,147115746,⟨2,[(97,1)]⟩,⟨20,[(14,2),(20,2),(25,4),(34,2),(57,10),(86,5),(87,10),(96,5)]⟩⟩,⟨1887,7,38931599,⟨2,[(50,2),(96,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1631,12,221323226,⟨2,[(50,2),(96,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14387,3,98247406,⟨2,[(97,1)]⟩,⟨20,[(41,2),(62,10),(70,10),(96,5)]⟩⟩,⟨11168,12,9408096,⟨2,[(93,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩,⟨10656,12,445782485,⟨2,[(85,1)]⟩,⟨2,[(50,2),(96,1)]⟩⟩,⟨14384,7,13063814,⟨5,[(47,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩],[((.product 43 32),7447987),((.product 34 32),10530617),((.product 39 14),5811516),((.product 36 14),1128613),((.product 38 18),449438),((.product 38 33),3579377),((.product 93 14),2969374),((.product 96 25),7759439),((.product 25 0),24875007),((.product 96 26),31931975),((.product 96 32),3265953),((.product 86 33),11843449),((.product 33 0),7838288),((.product 61 43),34105693),((.product 69 47),19859147),((.product 97 36),3658405),((.product 97 35),1228429),((.product 62 39),2247191),((.product 62 38),14241170),((.product 90 50),3906600),((.product 95 61),42591796),((.product 86 61),86868090),((.product 91 54),18681791),((.product 88 69),18292027),((.product 91 69),9797860),((.product 96 69),143390588),((.product 97 0),46771679),((.product 75 43),12988549),((.product 72 39),46825439),((.product 86 71),13310216),((.product 86 72),9063133),((.product 70 40),4988979),((.product 70 31),784904),((.product 70 21),4392237),((.product 70 19),11187571),((.product 92 70),45400785),((.product 97 6),194277189),((.product 80 70),39970969),((.product 94 77),96419547),((.product 61 8),269922764),((.product 86 56),48783220),((.product 82 8),368958658),((.product 14 9),9228895),((.product 50 9),86375284),((.product 97 9),46247514),((.product 70 9),189989785),((.product 62 10),36584055),((.product 25 13),29423149),((.product 86 11),33089619),((.product 96 10),81198591),((.product 96 9),48404656),((.product 22 9),8988764),((.product 96 8),140973604),((.product 77 14),22339301),((.product 82 70),239610774),((.product 97 82),43505725),((.product 82 61),132224074),((.product 96 4),38875598),((.product 47 4),365572),((.product 86 3),52734620),((.product 96 3),12214845),((.product 70 58),8601688),((.product 70 50),81635396),((.product 74 69),9811300),((.product 72 32),48707059),((.product 74 26),5617978),((.product 68 62),16988334),((.product 95 0),4314284),((.product 95 86),7306955),((.product 86 85),76225741),((.product 61 61),147115746),((.product 91 91),456965),((.product 86 38),18421949),((.product 95 36),16095909),((.product 96 39),10308138),((.product 41 0),16095909),((.product 86 22),5833020),((.product 86 34),17496371),((.product 96 34),9912998),((.product 86 47),21083992),((.product 95 47),9641955),((.product 97 33),9824741),((.product 50 18),24219128),((.product 50 26),2671899),((.product 54 14),13848718),((.product 68 14),48647922),((.product 38 34),1624644),((.product 43 35),7646184),((.product 47 34),2126767),((.product 43 34),9708080),((.product 32 18),10106983),((.product 33 14),1228966),((.product 32 25),8006021),((.product 26 25),1463362),((.product 50 49),2259735)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨14704,7,18633540,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨12256,12,403726708,⟨2,[(96,1)]⟩,⟨5,[(14,1)]⟩⟩,⟨10656,12,70981845,⟨2,[(85,1)]⟩,⟨2,[(50,2),(96,1)]⟩⟩,⟨10400,12,338956043,⟨5,[(43,1)]⟩,⟨2,[(50,2),(96,1)]⟩⟩,⟨1631,12,95513715,⟨2,[(50,2),(96,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨1887,7,43478261,⟨2,[(50,2),(96,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨1887,12,28709887,⟨2,[(50,2),(96,1)]⟩,⟨5,[(43,1)]⟩⟩],[((.product 96 14),27691095),((.product 96 25),12137276),((.product 86 25),9495399),((.product 86 15),354802),((.product 96 18),354802),((.product 61 42),6135867),((.product 54 47),2838414),((.product 69 36),709604),((.product 69 35),3815623),((.product 89 61),2911584),((.product 95 61),10884146),((.product 87 61),1661761),((.product 86 50),13946676),((.product 97 61),11149844),((.product 84 68),154519216),((.product 96 62),109596762),((.product 95 68),1774009),((.product 96 68),200661772),((.product 86 68),68798494),((.product 96 71),38092257),((.product 94 72),91134673),((.product 95 72),1774009),((.product 87 72),41641459),((.product 86 75),58310713),((.product 70 35),1619374),((.product 25 4),17154826),((.product 84 82),49041402),((.product 87 82),34161491),((.product 61 60),12397105),((.product 81 68),32387482),((.product 62 6),74028020),((.product 54 6),164153846),((.product 69 6),48800287),((.product 70 6),70762781),((.product 80 50),64585972),((.product 80 72),114592562),((.product 86 77),8238260),((.product 62 8),136839618),((.product 68 8),28260282),((.product 71 8),437252116),((.product 57 8),3548018),((.product 70 8),21962494),((.product 83 9),12928502),((.product 79 9),390798206),((.product 96 8),149257680),((.product 47 8),11477211),((.product 48 8),9050454),((.product 86 7),10396202),((.product 82 70),8096870),((.product 82 69),6149616),((.product 82 54),2284449),((.product 82 68),117186982),((.product 82 50),134961729),((.product 36 4),1036885),((.product 47 4),44878484),((.product 70 62),8096870),((.product 70 32),6477496),((.product 74 72),98116043),((.product 75 68),41004091),((.product 72 68),137412410),((.product 75 61),6070923),((.product 75 25),8726926),((.product 75 14),21370580),((.product 68 61),145083674),((.product 86 86),21296242),((.product 87 86),33178887),((.product 96 86),128456851),((.product 95 86),887004),((.product 86 85),32290654),((.product 61 61),60602781),((.product 96 96),143761899),((.product 50 50),41004091),((.product 96 35),4933517),((.product 96 36),50508563),((.product 86 40),354802),((.product 62 33),3815623),((.product 69 32),7187100),((.product 62 32),3295304),((.product 61 29),3611192),((.product 69 25),7365790),((.product 54 14),709604),((.product 62 14),5817574),((.product 39 36),1257458),((.product 43 39),3711486)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 4127 (.cut 1887 (.normal d0) (.cut 1631 (.normal d1) (.cut 16288 (.normal d2) (.normal d3)))) (.cut 14387 (.normal d4) (.normal d5)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 4127)).push (cutRow 1887))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 4127)).push (flip (cutRow 1887))).push (cutRow 1631))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 54 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 54 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 4127)).push (flip (cutRow 1887))).push (flip (cutRow 1631))).push (cutRow 16288))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 54 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 54 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 4127)).push (flip (cutRow 1887))).push (flip (cutRow 1631))).push (flip (cutRow 16288)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((base.push (flip (cutRow 4127))).push (cutRow 14387))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((base.push (flip (cutRow 4127))).push (flip (cutRow 14387)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)
end H14Root10400.C072

namespace H14ResourceBA347
open H14Moment H14Packet H14Detailed
private def base:Rows:=((((#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416)]).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Packet.flip (H14Detailed.cutRow 2103))).push (H14Detailed.cutRow 14704)
set_option maxRecDepth 16384 in
private def tree:Chart:=(Chart.cut 5663 H14Root10400.C064.tree (Chart.cut 4671 H14Root10400.C065.tree (Chart.cut 4703 H14Root10400.C066.tree (Chart.cut 4639 H14Root10400.C067.tree (Chart.cut 4223 H14Root10400.C068.tree (Chart.cut 5215 H14Root10400.C069.tree (Chart.cut 4191 H14Root10400.C070.tree (Chart.cut 5151 H14Root10400.C071.tree H14Root10400.C072.tree))))))))
set_option maxRecDepth 16384 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C064.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C065.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C066.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C067.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C068.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C069.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C070.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C071.checked,H14Root10400.C072.checked⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end H14ResourceBA347

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:H14ResourceBA347.base=((((baseOf 10400).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Packet.flip (H14Detailed.cutRow 2103))).push (H14Detailed.cutRow 14704):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:∀w:Wt 14,Region 10400 w→side 5919 false w→side 10656 true w→side 2103 false w→side 14704 true w→ErdosPhysicalShrink25.Sol (mat false) w:=by
 intro w h h0 h1 h2 h3
 apply convert
 apply H14Detailed.chartSound H14ResourceBA347.tree H14ResourceBA347.base H14ResourceBA347.checked w h.1.1
 · rw[baseEq];exact pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ false w h0)) _ (massSide ⟨10656,by decide⟩ true w h1)) _ (massSide ⟨2103,by decide⟩ false w h2)) _ (massSide ⟨14704,by decide⟩ true w h3)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1.H3:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H3.Actual.closed
