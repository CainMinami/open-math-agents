import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib
/-
Exact 52-cell subregion of the mask10400 chart from @damred,
all integer coefficients and finite half-mass capacity tests explicitly
replayed; inherited strict profile and original chart queries only.
This is one spectral template chamber, not the unrestricted problem.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H4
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

namespace H14Root10400.C018
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(1,16383,-2,14770),(1,16383,-2,13226)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5919,5,17819354090,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1804,6,3488517120,⟨2,[(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5902,6,1254496110,⟨2,[(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5919,6,4314707650,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,2967718430,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,6,13561281100,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10419,6,8629415300,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,5018414500,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,6,1718660140,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,11414225570,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,14140036190,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,15941973870,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,8820504220,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1117,11,9486026460,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 61 41),396291356),((.product 61 23),215970368),((.product 61 31),2089928402),((.product 61 16),171322232),((.product 69 43),238484726),((.product 93 84),2815330315),((.product 55 44),1261387788),((.product 55 42),948602646),((.product 90 55),3952511025),((.product 67 43),1390280254),((.product 70 43),596608806),((.product 70 48),2019567342),((.product 93 70),7244713675),((.product 89 57),10801979440),((.product 55 3),5273116090),((.product 59 1),4743013230),((.product 33 4),710895864),((.product 83 47),3156966092),((.product 82 40),1481804830),((.product 83 21),385070328),((.product 92 4),3087501525),((.product 93 83),800537960),((.product 82 0),13582971860),((.product 89 82),890833210),((.product 89 83),4381819545),((.product 85 82),2228832065),((.product 83 3),1715494360),((.product 79 71),698680130),((.product 79 52),4320197720),((.product 78 57),3162008820),((.product 83 81),950516560),((.product 83 6),5937106690),((.product 26 12),1379101472),((.product 92 12),3729771245),((.product 66 12),2674739380),((.product 58 12),10799520700),((.product 93 12),9563520625),((.product 34 12),1004776438),((.product 45 12),871415830),((.product 20 7),1698044950),((.product 28 7),1138705958),((.product 79 60),3303383490),((.product 64 4),13744221980),((.product 79 0),5141343710),((.product 79 23),984165426),((.product 79 20),1400926428),((.product 79 42),135826984),((.product 79 44),1249109872),((.product 90 4),1320616750),((.product 93 4),6249510345),((.product 24 4),2964713986),((.product 44 4),515363732),((.product 82 32),1068421440),((.product 59 57),6324017640),((.product 89 3),5630660630),((.product 59 54),4743013230),((.product 92 70),985792950),((.product 86 70),1515907495),((.product 61 57),9279864480),((.product 67 17),2187367408),((.product 93 1),6058966210),((.product 63 61),4848912750),((.product 55 26),526381192),((.product 55 25),425637194),((.product 90 89),2815330315),((.product 92 69),4536170805),((.product 92 66),1538313525),((.product 88 69),1464626115),((.product 86 66),2834563415),((.product 62 61),1672946390),((.product 84 61),58122040),((.product 61 50),816335230),((.product 69 17),2035876694),((.product 61 25),1226275092)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5919,5,80429397191,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1807,6,199834847238,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14512,6,23947151112,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,6,95623451692,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,119900908342,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,77621800162,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14770,9,322708505375,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1117,11,79933938891,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 18),66061107),((.product 61 44),10371593722),((.product 61 48),5615194055),((.product 54 44),1318469584),((.product 54 43),432149738),((.five 6084321700),1146780),((.five 5107759200),50578),((.product 61 0),15689512799),((.product 89 53),2642444261),((.product 53 1),144673823287),((.product 90 55),47811725846),((.product 70 21),5565648225),((.product 93 2),39966969447),((.product 55 3),55656482244),((.product 26 4),14467382328),((.product 91 82),43517753921),((.product 92 4),42444260941),((.product 54 4),84723369122),((.product 89 82),37544728880),((.product 89 83),24222405723),((.product 93 79),997797963),((.product 61 8),495458299),((.product 93 8),28075970275),((.product 69 8),176383154422),((.product 67 8),192568125514),((.product 25 12),6672171759),((.product 18 12),29083402147),((.product 92 12),31379025599),((.product 62 12),122667217180),((.product 58 12),71098265881),((.product 70 12),55656482246),((.product 89 12),3220478943),((.product 27 12),17407101569),((.product 44 12),17481420314),((.product 83 56),24277456648),((.product 90 7),55656482247),((.product 89 7),126259289847),((.product 60 4),67052023121),((.product 64 4),73988439307),((.product 91 79),6406551059),((.product 79 27),24789430225),((.product 79 34),26983209469),((.product 79 23),1483622351),((.product 79 40),7418111753),((.product 79 20),5865675750),((.product 79 41),4580236719),((.product 79 43),13377374071),((.product 79 45),20209193505),((.product 79 42),4046242774),((.product 83 82),48554913295),((.product 83 67),24277456647),((.product 83 62),24277456651),((.product 91 4),3798513625),((.product 28 4),10140379851),((.product 59 57),79933938900),((.product 59 54),55656482251),((.product 58 55),39966969448),((.product 93 57),19983484725),((.product 70 17),16696944675),((.product 70 25),5565648225),((.product 93 55),1),((.product 21 1),5615194054),((.product 23 1),4855491330),((.product 48 1),957886045),((.product 43 1),35081200110),((.product 44 1),5843655381),((.product 90 89),1),((.product 69 53),39966969448),((.product 93 53),35672997523),((.product 84 53),33526011560),((.product 54 25),13608587944),((.product 61 25),23980181668)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨10400,6,154716981,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,45265394,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,198609378,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,27823341,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,11320755,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1117,11,33962264,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14514,0,528301887,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 48 25),90718),((.product 61 44),11192483),((.product 61 43),15364805),((.product 61 47),23224285),((.product 61 27),9387477),((.five 6085884200),5932),((.five 5109321700),35),((.five 6085726075),47),((.five 6085571700),118),((.product 92 69),22641509),((.product 89 87),41495518),((.product 89 53),94739298),((.product 89 62),22214001),((.product 53 1),113207547),((.product 92 57),5660377),((.product 92 70),16981132),((.product 92 59),16981132),((.product 59 1),33962264),((.product 88 4),54006010),((.product 91 82),41981132),((.product 62 4),32061777),((.product 54 4),200478545),((.product 69 4),77358491),((.product 89 82),46054537),((.product 58 4),243874772),((.product 79 14),266738),((.product 79 15),5120359),((.product 79 32),2743761),((.product 88 79),22641509),((.product 79 76),13718807),((.product 88 7),25000000),((.product 92 77),39622642),((.product 89 77),14294989),((.product 82 8),57886108),((.product 83 8),164058125),((.product 61 11),48591753),((.product 26 12),56680640),((.product 33 12),18075320),((.product 88 12),19971977),((.product 86 12),91858072),((.product 54 12),262528784),((.product 59 12),230300010),((.product 90 12),137678725),((.product 34 12),54732020),((.product 24 12),15464470),((.product 89 11),121869991),((.product 61 56),32307897),((.product 88 77),22641509),((.product 90 7),44339623),((.product 89 7),262408196),((.product 79 64),85937310),((.product 60 4),35849057),((.product 79 16),14176963),((.product 79 47),14810864),((.product 79 46),2743761),((.product 90 4),95987142),((.product 82 69),4716981),((.product 88 59),16981132),((.product 73 61),81364501),((.product 67 61),46937386),((.product 89 1),60777034),((.product 90 89),41495518),((.product 87 69),22641509),((.product 86 61),21814326),((.product 88 84),16981132),((.product 89 22),12155407),((.product 89 42),8998986),((.product 61 30),330873),((.product 61 26),16272900),((.product 61 25),6792453),((.product 48 47),188679),((.product 48 44),475320),((.product 53 49),11320755)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5919,5,143126479,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1807,6,86252957,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14512,6,267494086,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,56873521,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨14768,9,88057507,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,178701365,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5212,11,161747043,⟨2,[(85,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨9123,11,17747043,⟨2,[(91,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.five 6084321650),400),((.product 89 53),56873521),((.product 53 1),112873521),((.product 57 43),22022930),((.product 91 2),28000000),((.product 66 2),11632393),((.product 70 2),32976160),((.product 59 23),6749409),((.product 61 3),16873521),((.product 53 3),61379436),((.product 85 59),32377070),((.product 55 3),17747043),((.product 59 1),65747043),((.product 82 47),7860673),((.product 83 27),2263439),((.product 62 4),256873521),((.product 54 4),115018744),((.product 82 0),270792),((.product 89 83),23720837),((.product 85 82),42937944),((.product 63 4),35494086),((.product 79 14),527316),((.product 91 79),32586351),((.product 79 67),83222566),((.product 64 59),10997634),((.product 91 7),7315014),((.product 54 7),70351228),((.product 69 8),250911738),((.product 67 8),53482075),((.product 82 8),130304641),((.product 86 12),8062238),((.product 61 12),35916288),((.product 53 12),94363603),((.product 91 12),8062238),((.product 62 12),272717743),((.product 54 12),48596178),((.product 70 12),16124477),((.product 56 12),34453867),((.product 89 12),65680073),((.product 22 12),12582056),((.product 48 12),56051),((.product 44 12),28501838),((.product 83 56),4092448),((.product 56 53),873521),((.product 89 7),76627480),((.product 60 4),23367425),((.product 79 3),50911738),((.product 79 1),45985805),((.product 79 45),4759818),((.product 79 24),3379509),((.product 79 44),3023694),((.product 82 82),50820746),((.product 89 4),81804550),((.product 83 66),13064240),((.product 82 66),2616197),((.product 82 62),15680437),((.product 91 82),525205),((.product 24 4),7852520),((.product 44 4),33894522),((.product 70 59),24393813),((.product 59 58),18004732),((.product 63 59),12625296),((.product 91 59),14501183),((.product 86 59),5995268),((.product 69 57),11923567),((.product 70 53),74054959),((.product 70 17),2244368),((.product 70 25),4779472),((.product 57 25),19724113),((.product 91 55),8873521),((.product 91 53),30689718),((.product 91 61),8436761),((.product 61 61),80000000),((.product 69 17),232939),((.product 69 25),58235)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 3156 (.cut 14515 (.cut 5836 (.normal d0) (.normal d1)) (.normal d2)) (.normal d3))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(((base.push (cutRow 3156)).push (cutRow 14515)).push (cutRow 5836))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 59 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 59 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 3156)).push (cutRow 14515)).push (flip (cutRow 5836)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (cutRow 3156)).push (flip (cutRow 14515)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(base.push (flip (cutRow 3156)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),p2⟩),p3⟩)
end H14Root10400.C018

namespace H14Root10400.C019
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(1,16383,-2,14770),(-1,16383,2,13226),(1,16383,-2,11460)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5919,5,58739678,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1807,6,37067260,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,213939719,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,45668124,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,47079275,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,47001559,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨1117,9,16832579,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,9,7085410,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,143661324,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,176710893,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5213,11,4042232,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨4915,3,72277526,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11460,3,129894419,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 47),1333436),((.product 61 19),1392336),((.five 5573551268),311),((.five 5572380643),260),((.product 91 61),29445510),((.product 61 0),37321881),((.product 89 53),33092006),((.product 85 61),13720377),((.product 61 1),27440755),((.product 70 44),897410),((.product 70 43),35820538),((.product 70 21),11607843),((.product 59 44),9990541),((.product 59 41),25978884),((.product 59 48),2836005),((.product 82 47),22288417),((.product 84 4),10873022),((.product 54 4),185420150),((.product 89 82),35554874),((.product 84 79),19577677),((.product 79 61),59859396),((.product 79 67),54034819),((.product 88 7),1568627),((.product 66 8),186907994),((.product 56 4),54335455),((.product 61 10),58891019),((.product 26 12),151545),((.product 18 12),64391237),((.product 88 12),41479152),((.product 61 12),92979523),((.product 16 12),446865),((.product 48 12),15049007),((.product 41 12),2919651),((.product 82 56),37743181),((.product 77 53),13815988),((.product 56 53),66184012),((.product 89 7),64233453),((.product 92 7),45068896),((.product 37 7),7564997),((.product 79 78),6153846),((.product 79 79),63650075),((.product 82 73),81931641),((.product 82 52),10137792),((.product 92 4),7299128),((.product 86 82),17302963),((.product 82 33),14739781),((.product 82 30),3287778),((.product 59 54),4042232),((.product 59 53),1568627),((.product 88 59),2021116),((.product 59 25),15131222),((.product 57 55),60573152),((.product 63 57),63650075),((.product 69 57),124223228),((.product 61 57),12763760),((.product 69 53),45972851),((.product 84 53),20747501),((.product 84 61),28473554),((.product 61 30),8242759),((.product 61 32),2230846),((.product 69 17),4042232),((.product 61 25),6274510)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4891,5,223092783505,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,6,72577319588,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,61254295523,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,99841645770,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,191116838498,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,72874988377,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,169347079038,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14770,9,101235255875,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5213,11,8659793814,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 93 14),3062691558),((.product 93 25),11143494009),((.product 93 17),1282808582),((.product 93 18),6263583171),((.product 61 37),3634067057),((.product 61 27),1285037615),((.five 6084321650),798783),((.five 5573551318),335237),((.product 91 53),19896907217),((.product 89 53),36548713662),((.product 53 1),48767530417),((.product 93 63),23148509334),((.product 91 55),31649484536),((.product 61 2),30103092784),((.product 91 57),18384879725),((.product 94 70),5773195876),((.product 59 43),2254295533),((.product 59 37),3450171821),((.product 93 73),2624686542),((.product 93 59),31958762887),((.product 92 59),22680412371),((.product 89 59),46479985140),((.product 59 1),41069935915),((.product 59 2),67216494845),((.product 82 47),12170706789),((.product 82 23),2247794186),((.product 82 37),13580756015),((.product 82 21),22291446085),((.product 82 27),5436054611),((.product 61 4),3160583257),((.product 93 82),30267948361),((.product 94 83),1221788799),((.product 62 4),58101606774),((.product 89 82),47022847588),((.product 85 82),27136156776),((.product 73 4),49690721654),((.product 83 4),2925606018),((.product 79 53),65567010309),((.product 79 69),7010309276),((.product 78 57),56907216495),((.product 64 59),9278350515),((.product 54 7),56212501161),((.product 94 56),23814432990),((.product 94 77),5773195877),((.product 66 8),164058697873),((.product 69 8),233879446457),((.product 55 8),48247422681),((.product 56 4),207422680408),((.product 82 8),12199312718),((.product 61 10),6241292839),((.product 88 12),35979381443),((.product 54 12),225429553275),((.product 83 12),23989969351),((.product 83 77),4641032785),((.product 56 53),24329896908),((.product 80 79),2369276493),((.product 92 7),1),((.product 91 7),4536082474),((.product 94 79),2798829758),((.product 89 4),56026748400),((.product 44 4),11546391753),((.product 82 33),928206557),((.product 82 15),4507848055),((.product 59 54),42611683849),((.product 84 59),33451286338),((.product 69 57),102268041237),((.product 93 2),48041237113),((.product 94 1),11616049039),((.product 63 61),55293024984),((.product 94 89),17715241014),((.product 93 89),8002229033),((.product 62 61),7959505898),((.product 93 93),21907216495),((.product 94 91),9759450172),((.product 91 91),34656357388),((.product 84 53),65306956441),((.product 61 18),2957926999),((.product 61 14),4549828179)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨4891,5,130000000001,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11460,5,49999999999,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,113333333333,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14768,6,241880189962,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,327750252264,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14770,9,123702891107,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1117,11,13333333335,⟨2,[(86,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 91 33),1169619796),((.product 61 28),1616691430),((.product 61 44),8469582303),((.product 61 23),3575069894),((.product 61 37),6866567612),((.product 94 42),2072537979),((.product 94 45),1707318484),((.product 94 43),9607111696),((.product 94 47),5627886013),((.product 94 21),4035060312),((.product 94 16),424760000),((.five 6084321650),3595689),((.five 5107759150),154311),((.product 93 61),89693028438),((.product 93 69),17499884281),((.product 89 53),83288752881),((.product 94 92),6867718430),((.product 53 1),73450660055),((.product 94 1),13735436859),((.product 91 70),26786620194),((.product 94 2),44571130845),((.product 59 45),565478009),((.product 59 41),17682314087),((.product 59 38),1014180113),((.product 92 59),14410600716),((.product 89 59),4329754168),((.product 59 2),38981181900),((.product 82 43),30828001036),((.product 82 47),13241936752),((.product 82 23),16274481351),((.product 82 21),21260875201),((.product 82 35),16616475037),((.product 54 4),54447757843),((.product 89 82),59531902363),((.product 82 1),45236655372),((.product 83 4),11313980616),((.product 79 53),46873154294),((.product 78 59),14670399737),((.product 54 7),156348846518),((.product 73 7),10000000000),((.product 83 7),90139162758),((.product 66 8),275415335909),((.product 69 8),172608289124),((.product 90 8),22654854150),((.product 55 8),86666666668),((.product 56 4),116666666666),((.product 78 77),1),((.product 25 12),9927803391),((.product 15 12),1333000065),((.product 18 12),26750772998),((.product 87 12),12061532017),((.product 90 12),2316239435),((.product 82 12),53477900132),((.product 19 12),4417441979),((.product 93 10),42147811536),((.product 56 53),26666666669),((.product 89 7),61571106542),((.product 93 6),22037532054),((.product 89 4),37160528971),((.product 59 54),42551610335),((.product 88 59),14410600716),((.product 70 57),69461123299),((.product 93 2),129859980928),((.product 63 61),43852647863),((.product 71 61),8083457153),((.product 93 92),12083275474),((.product 90 61),3220314221),((.product 54 53),21873131150),((.product 69 61),50129193630),((.product 62 53),44587047888),((.product 91 91),20593669287),((.product 94 86),6867718430),((.product 84 53),64417723174),((.product 91 19),2502953129),((.product 93 31),5154849520),((.product 93 37),1757729978),((.product 93 41),3821516187),((.product 93 43),25976613344),((.product 61 30),1739923256),((.product 94 17),3304120264),((.product 94 25),7885280987),((.product 61 25),8180903482)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1807,6,21621621622,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14512,6,291891891892,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,79279279280,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10658,9,231531531531,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14754,9,129729729730,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14768,9,154054054054,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,91891891892,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 43 25),16360360360),((.product 61 28),11531531532),((.product 61 45),7567567568),((.product 61 23),10810810811),((.five 6084321700),1418919),((.five 5573551268),472973),((.five 5572380643),810811),((.product 70 21),3603603604),((.product 89 57),27027027027),((.product 57 1),16216216216),((.product 49 4),13513513514),((.product 88 4),13513513513),((.product 54 4),57657657658),((.product 89 82),50000000000),((.product 89 83),7207207207),((.product 55 4),9909909910),((.product 83 1),70270270271),((.product 76 4),36036036036),((.product 61 5),91891891892),((.product 79 65),18018018018),((.product 92 79),38738738739),((.product 90 79),27927927928),((.product 79 55),133333333333),((.product 88 7),18918918919),((.product 84 7),36936936937),((.product 53 8),91891891892),((.product 92 8),278378378378),((.product 55 8),427027027027),((.product 70 8),93693693694),((.product 82 8),129729729730),((.product 61 10),57657657658),((.product 61 11),16216216216),((.product 88 12),56306306306),((.product 84 12),40540540541),((.product 61 12),105405405405),((.product 62 12),51351351351),((.product 54 12),44144144144),((.product 92 12),46846846847),((.product 59 12),36036036036),((.product 56 12),244144144144),((.product 77 12),80180180180),((.product 78 12),49549549550),((.product 89 12),5855855856),((.product 83 56),18018018018),((.product 82 56),19819819820),((.product 77 57),37837837838),((.product 57 56),37837837838),((.product 56 53),37837837838),((.product 89 7),230180180180),((.product 79 78),72072072072),((.product 79 5),23423423423),((.product 64 4),54954954955),((.product 91 79),9009009009),((.product 79 38),14774774775),((.product 79 41),12252252252),((.product 82 82),37837837838),((.product 42 4),7207207207),((.product 92 57),18918918919),((.product 70 53),18018018018),((.product 70 25),14414414414),((.product 84 53),37837837838),((.product 88 53),18918918919),((.product 87 61),28828828829),((.product 43 43),4900900901),((.product 44 43),20900900901)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 13218 (.cut 5939 (.normal d0) (.cut 124 (.normal d1) (.normal d2))) (.normal d3))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 13218)).push (cutRow 5939))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 13218)).push (flip (cutRow 5939))).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (cutRow 13218)).push (flip (cutRow 5939))).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(base.push (flip (cutRow 13218)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),p3⟩)
end H14Root10400.C019

namespace H14Root10400.C020
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(1,16383,-2,14770),(-1,16383,2,13226),(-1,16383,2,11460)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5919,5,135562059843,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1807,6,55549051267,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,183371898290,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,38850323943,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,89479220710,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,78262171197,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14754,9,270402477137,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14768,9,32967242067,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨11412,6,52536793069,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10436,10,63018762487,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 92 14),4910334686),((.product 92 15),5238144853),((.product 61 28),4293666993),((.product 61 20),5561729933),((.product 91 41),9852818085),((.product 91 37),14566671770),((.product 91 21),15081147772),((.product 91 16),443321655),((.product 61 38),895951449),((.five 6085571700),166667),((.product 92 69),41933016129),((.product 89 53),61403024878),((.product 55 21),4479757247),((.product 53 1),60548514732),((.product 70 43),20149999913),((.product 70 47),8294444531),((.product 89 57),8076195832),((.product 59 45),9620715304),((.product 59 43),23117396133),((.product 49 4),4188855248),((.product 26 4),16016398728),((.product 82 46),11601957634),((.product 82 35),3778255884),((.product 89 82),45940602043),((.product 79 49),4298088091),((.product 90 79),19517092746),((.product 79 63),18016862749),((.product 79 70),27923074389),((.product 87 7),4479757247),((.product 69 8),215555555556),((.product 55 8),15484929952),((.product 67 8),75555555555),((.product 25 12),13840208703),((.product 18 12),10660256839),((.product 54 12),248359414713),((.product 81 12),34925134229),((.product 44 12),8346606258),((.product 77 59),67451979036),((.product 57 56),16152391664),((.product 77 53),22222222225),((.product 56 53),62257535024),((.product 89 7),81902895623),((.product 79 42),6280340865),((.product 79 44),6786033889),((.product 83 59),15186577159),((.product 82 58),4264627310),((.product 83 55),30777445520),((.product 83 54),5280365515),((.product 82 68),523927255),((.product 83 50),5280365515),((.product 39 4),13510301888),((.product 48 4),31101255489),((.product 41 4),10560993935),((.product 28 4),3745547513),((.product 82 18),1293729084),((.product 82 29),3202727651),((.product 59 25),2817444118),((.product 70 57),46666666668),((.product 57 55),23706357126),((.product 63 57),46666666668),((.product 69 57),104444444445),((.product 92 2),30585250010),((.product 61 57),50334919625),((.product 67 25),7111111111),((.product 92 1),50742397698),((.product 69 53),57777777779),((.product 91 68),39932154643),((.product 91 65),18485006496),((.product 84 61),13185750378),((.product 86 61),22398613692),((.product 92 27),6851650538),((.product 92 16),20185119736),((.product 92 22),10085460997),((.product 92 45),6555989083),((.product 91 17),4995686774),((.product 61 25),9607938852)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5919,5,125452090429,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,43013105870,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,61352206392,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,47051900923,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,141214576241,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,132157215431,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,91769421461,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10674,9,47463358186,⟨2,[(89,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14770,9,194970569514,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨11396,6,84920695720,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨15492,6,30634859838,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 93 17),8689005673),((.product 61 24),7111111111),((.product 91 23),18772846724),((.product 61 21),10758091742),((.five 5107759200),107670),((.five 5597368575),23339),((.five 6085569200),35657),((.product 93 53),18522173467),((.product 91 0),65865243741),((.product 89 53),72932732959),((.product 53 1),137423181899),((.product 67 48),9461424317),((.product 70 43),9649686795),((.product 70 21),9333333333),((.product 89 57),28888888889),((.product 59 43),19864161023),((.product 59 41),13649686795),((.product 59 47),2041707738),((.product 82 43),11877803251),((.product 82 47),2687590630),((.product 83 48),956808377),((.product 83 40),2696752414),((.product 82 34),1123101100),((.product 82 35),5899684760),((.product 54 4),107266166112),((.product 89 82),113484137580),((.product 63 4),26498194744),((.product 79 53),49679772543),((.product 78 53),22222222222),((.product 91 81),23731679093),((.product 78 59),47307121582),((.product 91 7),75263497499),((.product 69 8),215555555553),((.product 55 8),24444444445),((.product 67 8),61306381836),((.product 70 8),14249173718),((.product 56 4),100380177396),((.product 32 12),4775532862),((.product 88 12),64593874951),((.product 56 12),36182873929),((.product 19 12),49722605554),((.product 44 12),6521155840),((.product 93 10),16757696205),((.product 57 56),57777777779),((.product 56 53),8442284019),((.product 80 79),11751566027),((.product 79 79),53634190809),((.product 78 4),18188484028),((.product 93 5),17905287975),((.product 89 4),41097126546),((.product 83 61),30675104972),((.product 88 82),1),((.product 82 26),2521297908),((.product 63 57),46666666668),((.product 90 57),13715863923),((.product 66 57),77012716601),((.product 61 57),33677408715),((.product 70 25),7111111111),((.product 55 53),49335493759),((.product 90 54),1),((.product 93 0),65865243742),((.product 69 53),57777777778),((.product 91 91),8378848102),((.product 84 53),17239547247),((.product 84 61),13699526171),((.product 93 31),6298728340),((.product 93 23),28423114305),((.product 93 45),11045064159),((.product 61 25),17617537627)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5919,5,125088938195,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5919,6,59355506250,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,222222222221,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,83799950695,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,122809916599,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10674,9,56520554778,⟨2,[(89,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14752,9,214647355706,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨11412,6,115555555555,⟨2,[(94,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 94 14),24267408376),((.product 94 29),15117826780),((.product 61 20),3470238638),((.product 91 44),7882338638),((.product 92 44),4252113069),((.product 92 47),21014096002),((.product 61 34),13112910145),((.product 91 22),362372851),((.product 90 44),3632023039),((.product 61 36),290674875),((.five 41525606),166667),((.product 91 0),102020734237),((.product 89 53),35000000000),((.product 92 89),4140493014),((.product 55 48),3194510822),((.product 55 47),9027711400),((.product 94 63),32320248507),((.product 67 43),50947673411),((.product 94 57),50071657624),((.product 91 2),10826327504),((.product 59 42),6455840831),((.product 59 41),16655270280),((.product 17 4),11310157354),((.product 82 42),15655082262),((.product 83 44),2921671799),((.product 82 37),7631249631),((.product 82 38),1390237517),((.product 88 4),71050952043),((.product 94 82),36951771184),((.product 79 18),669897272),((.product 93 64),9578702834),((.product 79 63),1560779313),((.product 49 7),2311256731),((.product 90 8),84253275736),((.product 70 8),37075260920),((.product 17 12),40428655449),((.product 62 12),85463524495),((.product 31 12),4581609881),((.product 20 12),15093552063),((.product 45 12),4581609883),((.product 77 53),22222222220),((.product 56 53),70000000000),((.product 80 7),5462142032),((.product 85 7),34315058805),((.product 48 7),1302052854),((.product 81 79),53550090921),((.product 79 64),13664054785),((.product 89 79),8506770577),((.product 79 34),13348837115),((.product 83 83),16833473568),((.product 83 55),22626442230),((.product 83 69),28805879871),((.product 28 4),30000720805),((.product 82 30),10986334694),((.product 93 59),36254981821),((.product 76 61),5893563045),((.product 73 61),26670922440),((.product 59 25),12444444444),((.product 70 57),65906813984),((.product 57 55),70000000000),((.product 63 57),46666666667),((.product 69 57),127968946490),((.product 70 17),3848029464),((.product 94 0),42934613367),((.product 91 68),75589133902),((.product 93 61),21241312909),((.product 93 86),30137365841),((.product 84 53),25466617361),((.product 61 61),44782451934),((.product 84 61),20962123754),((.product 94 19),4419532366),((.product 94 24),14073516393),((.product 93 26),2589839312),((.product 61 33),2551130839),((.product 69 17),16260455963),((.product 93 14),15061844712),((.product 61 14),3179563764)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1807,6,107778348,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,6,65387378,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,266803,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,256049256,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,135992817,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨1119,9,12139559,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,9,10651616,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,115479733,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,104032837,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨11332,7,126131349,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4923,7,66090303,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 61 44),42403284),((.product 61 23),773730),((.product 93 44),773730),((.product 91 43),13678810),((.product 94 44),2168805),((.product 91 48),5487943),((.product 91 47),5551052),((.product 61 34),8839405),((.five 6084321700),550),((.product 95 62),25174448),((.product 95 54),7870703),((.product 89 53),89155977),((.product 93 89),967163),((.product 53 1),116213443),((.product 70 44),11234479),((.product 70 43),32962545),((.product 95 58),7870703),((.product 89 57),29692150),((.product 59 44),11621344),((.product 59 43),28164187),((.product 26 4),17818368),((.product 82 47),1831709),((.product 62 4),71852232),((.product 85 82),10659312),((.product 61 60),12467932),((.product 94 79),116056952),((.product 90 8),97942535),((.product 67 8),21400718),((.product 59 11),13868651),((.product 26 12),28933812),((.product 54 12),8004105),((.product 16 12),773730),((.product 22 12),19144177),((.product 77 59),112262699),((.product 57 56),59384300),((.product 95 8),42467932),((.product 77 53),17901488),((.product 56 53),62098512),((.product 89 7),72467932),((.product 79 78),11975372),((.product 79 79),56049256),((.product 60 4),8270908),((.product 95 79),69969215),((.product 82 82),72673166),((.product 82 57),150287327),((.product 22 4),15889174),((.product 41 4),17678810),((.product 59 17),386865),((.product 59 25),5958953),((.product 70 57),54114931),((.product 57 55),779887),((.product 63 57),56049256),((.product 69 57),116213443),((.product 61 58),36049256),((.product 95 1),60041047),((.product 95 89),30987686),((.product 69 53),62098512),((.product 84 53),48704464),((.product 61 61),132016419),((.product 94 25),11968702),((.product 93 25),360185),((.product 91 25),15205747)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10432,5,63754333710,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,47272727274,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,79672682513,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,75966923172,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,124183439197,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,10290568148,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14770,9,282495689627,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,10,101818181821,⟨2,[(96,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4923,10,85715028798,⟨2,[(91,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨5035,10,128830425744,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 96 25),14851434101),((.product 84 43),453734947),((.product 61 24),8579224560),((.product 61 41),9667477174),((.product 61 23),4437660447),((.product 94 47),289951579),((.product 84 21),13515151515),((.product 95 21),17067280694),((.product 90 44),181818182),((.product 61 27),17655680164),((.five 6084319200),621588),((.five 5595806075),499624),((.product 89 53),19970507477),((.product 55 21),4000000000),((.product 70 47),242424242),((.product 59 44),12363636363),((.product 59 42),20363636364),((.product 59 43),21460443960),((.product 59 47),19024404525),((.product 59 21),11636363636),((.product 82 21),19956690366),((.product 89 82),152311106787),((.product 75 4),17065825596),((.product 79 55),5454545453),((.product 78 57),4848484846),((.product 83 81),1212121211),((.product 25 7),4174584900),((.product 52 7),2424242425),((.product 83 7),65364907611),((.product 90 8),156969696966),((.product 61 9),22024629480),((.product 50 12),7272727274),((.product 62 12),77142958306),((.product 54 12),32735041491),((.product 22 12),28143703417),((.product 48 12),1001752924),((.product 42 12),242424242),((.product 44 12),27948899928),((.product 57 56),37575757574),((.product 56 53),4242424243),((.product 39 7),297059305),((.product 22 7),13072981522),((.product 44 7),6262259064),((.product 89 79),17849295356),((.product 92 82),58685433143),((.product 83 61),114427484452),((.product 22 4),32603677289),((.product 34 4),6430544501),((.product 20 4),4390582273),((.product 42 4),6672968744),((.product 44 4),4002252904),((.product 28 4),9948705990),((.product 82 49),2042511084),((.product 59 53),4848484851),((.product 70 57),53333333333),((.product 90 57),6851554987),((.product 69 57),40236283966),((.product 90 53),303030305),((.product 90 61),24471723237),((.product 92 61),21782108832),((.product 89 21),7327434828),((.product 89 47),10521860527),((.product 96 47),9148565899),((.product 96 44),15878787879),((.product 95 17),15757575757),((.product 94 25),5673070757),((.product 61 15),2734792246),((.product 61 25),15683551674)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5919,5,72555838,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,14821429,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,33337019,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,56820344,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,86729876,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,190143942,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1117,9,24107143,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,9,67243533,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14770,9,231919448,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1101,11,7142857,⟨2,[(86,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨10436,10,137857143,⟨2,[(98,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5051,10,15980845,⟨2,[(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨5923,3,61340584,⟨2,[(96,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 61 47),4962797),((.product 66 48),1599359),((.product 69 47),3000000),((.product 90 47),6563564),((.five 6085726075),572),((.five 6085569200),44),((.product 98 61),64624533),((.product 89 53),56462019),((.product 97 94),1964286),((.product 53 1),62898031),((.product 70 43),15905463),((.product 70 21),11977686),((.product 59 42),13250000),((.product 59 45),12750000),((.product 59 43),11646821),((.product 26 4),12028946),((.product 82 16),14210616),((.product 82 27),3191924),((.product 84 4),21484400),((.product 96 4),4825267),((.product 65 4),4628779),((.product 89 82),115411264),((.product 55 4),14899202),((.product 83 1),7142857),((.product 52 4),9530650),((.product 67 4),26904928),((.product 79 67),36990292),((.product 88 7),16931739),((.product 69 8),152220696),((.product 90 8),1341736),((.product 67 8),26555129),((.product 18 12),13679259),((.product 86 12),23831911),((.product 95 12),25950149),((.product 62 12),144527429),((.product 24 12),3724113),((.product 44 12),19705853),((.product 57 56),7142857),((.product 96 77),3928571),((.product 56 53),42883150),((.product 97 7),46366479),((.product 31 7),302736),((.product 44 7),6910511),((.product 79 78),9821429),((.product 79 79),61071429),((.product 78 4),23676563),((.product 64 4),46249641),((.product 82 73),22768155),((.product 90 83),1293418),((.product 83 61),41710687),((.product 88 59),3571429),((.product 59 25),19496036),((.product 67 57),36923290),((.product 63 57),61071429),((.product 90 57),39398958),((.product 96 57),32500000),((.product 95 57),70605540),((.product 61 57),31312656),((.product 63 61),20740292),((.product 96 54),3571429),((.product 69 53),53466780),((.product 96 53),11058425),((.product 91 53),1441717),((.product 95 53),4394719),((.product 96 61),20144151),((.product 92 87),1964286),((.product 84 61),4510529),((.product 95 18),1500000),((.product 61 33),9121927),((.product 95 25),3770147),((.product 61 25),16080843)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨10656,6,160702254,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,260869565,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,32336860,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,9,9793976,⟨2,[(89,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14768,9,536297344,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 43 25),41643912),((.product 48 25),893648),((.product 34 25),4973215),((.product 95 43),1295596),((.product 98 43),12882003),((.product 95 47),443534),((.product 61 16),346953),((.product 98 21),4873711),((.product 61 27),17742622),((.five 6085884200),3043),((.five 6084321700),217),((.product 89 61),19987999),((.product 89 53),19120616),((.product 53 1),38241232),((.product 70 43),18877117),((.product 82 43),17494755),((.product 82 47),33377043),((.product 83 47),29358612),((.product 83 21),5058694),((.product 95 4),59136153),((.product 98 4),66041134),((.product 89 82),23638051),((.product 90 4),4347826),((.product 58 4),151295620),((.product 82 3),171691280),((.product 79 14),9809016),((.product 79 15),315215),((.product 79 26),669011),((.product 79 61),70216377),((.product 79 63),50621157),((.product 79 67),189599840),((.product 95 7),119124716),((.product 98 8),377349846),((.product 90 8),4347826),((.product 70 8),366986371),((.product 56 4),8695652),((.product 77 4),241007544),((.product 61 10),42589058),((.product 57 10),4347826),((.product 18 12),49858704),((.product 86 12),48893036),((.product 87 12),134919899),((.product 51 12),58461087),((.product 62 12),176793435),((.product 59 12),267156739),((.product 79 13),23443638),((.product 97 12),213043478),((.product 24 12),14030330),((.product 79 10),29641298),((.product 31 8),11820117),((.product 48 8),49049448),((.product 60 4),205226119),((.product 78 4),193775065),((.product 79 2),49010868),((.product 83 72),23717395),((.product 89 4),4347826),((.product 84 82),104347826),((.product 83 26),14198699),((.product 67 57),213043478),((.product 84 57),126954340),((.product 70 17),42608696),((.product 68 61),88713108),((.product 62 61),39975998),((.product 84 53),107833724),((.product 61 61),38241232),((.product 98 17),4438928),((.product 95 17),434783),((.product 43 31),25338318),((.product 48 43),7150908)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨1807,6,7317073,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14512,6,287804878,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,29436004,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,185119897,⟨2,[(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨14768,9,217814947,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14770,9,272507201,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 44 25),5179063),((.product 25 19),4254280),((.product 61 45),23958586),((.product 61 23),9459383),((.product 61 34),37171462),((.product 61 31),1730492),((.product 97 44),9072592),((.product 97 21),5084067),((.five 6084321700),2805),((.product 53 0),81349252),((.product 89 53),91855015),((.product 55 47),36011552),((.product 89 57),112685365),((.product 82 47),52747831),((.product 95 4),146394961),((.product 62 4),150712315),((.product 97 4),76094869),((.product 89 82),65027677),((.product 90 4),75907845),((.product 67 4),51563062),((.product 58 4),107026079),((.product 59 4),171075257),((.product 83 3),79158250),((.product 79 17),4058011),((.product 79 29),564473),((.product 81 61),28458471),((.product 92 79),39579125),((.product 78 57),31707317),((.product 95 7),90104518),((.product 58 7),63444874),((.product 61 8),114887211),((.product 97 8),264369610),((.product 55 8),105221598),((.product 77 4),531707317),((.product 86 12),139154824),((.product 87 12),12847889),((.product 95 12),151846629),((.product 62 12),386051745),((.product 81 12),49235118),((.product 85 12),65797034),((.product 37 12),17021304),((.product 24 12),23902439),((.product 42 12),25380742),((.product 57 56),216418795),((.product 56 53),86055526),((.product 79 38),7521182),((.product 79 21),15403796),((.product 79 48),11899662),((.product 79 42),12482520),((.product 89 4),75356158),((.product 83 62),37605912),((.product 82 53),9167156),((.product 86 82),90028879),((.product 67 57),55360650),((.product 62 57),8951935),((.product 65 57),13575415),((.product 96 57),4589984),((.product 95 57),9065951),((.product 70 17),13242345),((.product 63 53),6455626),((.product 63 61),87456757),((.product 90 53),10928845),((.product 97 61),20905521),((.product 62 53),97654505),((.product 95 53),59756098),((.product 61 53),60487967),((.product 43 19),14784576),((.product 44 19),9822040),((.product 43 34),7025401),((.product 44 34),2277349),((.product 48 48),700827),((.product 25 25),4249147)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 11476 (.normal d0) (.cut 15556 (.normal d1) (.cut 15572 (.normal d2) (.cut 11332 (.normal d3) (.cut 10460 (.normal d4) (.cut 13234 (.cut 10452 (.normal d5) (.normal d6)) (.normal d7)))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 11476))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 11476))).push (cutRow 15556))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (cutRow 15572))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (flip (cutRow 15572))).push (cutRow 11332))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (flip (cutRow 15572))).push (flip (cutRow 11332))).push (cutRow 10460))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (flip (cutRow 15572))).push (flip (cutRow 11332))).push (flip (cutRow 10460))).push (cutRow 13234)).push (cutRow 10452))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((((((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (flip (cutRow 15572))).push (flip (cutRow 11332))).push (flip (cutRow 10460))).push (cutRow 13234)).push (flip (cutRow 10452)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 54 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 54 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=((((((base.push (flip (cutRow 11476))).push (flip (cutRow 15556))).push (flip (cutRow 15572))).push (flip (cutRow 11332))).push (flip (cutRow 10460))).push (flip (cutRow 13234)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 54 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 54 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩),p7⟩)⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C020

namespace H14Root10400.C021
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(1,16383,-2,9146)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1807,5,15073896176,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10436,5,16142889149,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,63857110858,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,28157377758,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,32204630797,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,76630299847,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,112564095270,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,214073192732,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,120527781354,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5197,11,40000000000,⟨2,[(87,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10913,6,393838805,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,8,43606161195,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10401,6,167999999999,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5406,6,27606161195,⟨2,[(84,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5214,8,41162564873,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 28),11755914772),((.product 61 47),12959882627),((.product 61 34),2773665173),((.product 61 27),9597611290),((.five 6085491077),72739),((.five 6084319200),19218),((.five 5841352952),8043),((.five 5107759150),35435),((.five 5596040400),964565),((.product 90 86),12774137612),((.product 88 0),5917461862),((.product 92 61),13383815155),((.product 85 61),32949250096),((.product 55 43),14864500256),((.product 55 47),1695142102),((.product 55 38),4158176181),((.product 91 55),61504554626),((.product 92 55),39470812856),((.product 55 1),20717818540),((.product 90 57),27852098011),((.product 85 70),38000000001),((.product 55 2),3009109253),((.product 92 59),60000000003),((.product 55 3),222741615872),((.product 59 3),39999999999),((.product 15 4),1592237385),((.product 82 42),8370489840),((.product 82 45),6008644839),((.product 82 48),6606071463),((.product 82 23),16524282579),((.product 90 83),34856806592),((.product 82 0),110972045318),((.product 83 0),99231273932),((.product 55 4),63187791413),((.product 58 4),70751130980),((.product 59 4),116905642705),((.product 79 70),36917828380),((.product 60 59),80000000007),((.product 18 7),7307043989),((.product 88 7),13025832270),((.product 25 12),10873973624),((.product 62 12),81445996527),((.product 55 13),3533098828),((.product 85 12),13407337282),((.product 92 12),17980593463),((.product 22 12),13004607914),((.product 34 12),7192237387),((.product 90 7),1566122350),((.product 78 4),2334505858),((.product 79 3),80000000000),((.product 92 79),18458914190),((.product 91 79),21541085810),((.product 82 73),26538361571),((.product 93 83),14000000000),((.product 84 83),22906732361),((.product 44 4),9983212386),((.product 28 4),339174432),((.product 82 30),14379134678),((.product 82 26),5307672314),((.product 93 59),52000000000),((.product 87 59),38233450584),((.product 76 61),32011943549),((.product 70 57),21162564873),((.product 89 70),39231562398),((.product 89 67),10187155165),((.product 88 70),25849087552),((.product 55 53),985311920),((.product 84 55),40641966758),((.product 88 63),7615636966),((.product 93 69),80295736555),((.product 89 61),5974656758),((.product 69 53),75408526889),((.product 88 66),42895033039),((.product 61 53),44456468839),((.product 87 84),14807144825),((.product 87 86),7000000000),((.product 87 33),233450586),((.product 61 29),2579860888)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1803,5,1980198019,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10432,5,70880270663,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,5,30495049506,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,112607666076,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,36314043465,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,72001732036,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,77316017075,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,57934817263,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,103638522731,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5213,11,63366336634,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14515,6,1188118812,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,9,49504950502,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1374,9,109258604708,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14513,6,151683168319,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5470,9,61830504207,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 61 44),27735929753),((.product 61 43),25304767011),((.product 61 23),9691976505),((.five 6085884200),1138614),((.five 6084321650),386139),((.product 90 87),222744877),((.product 94 90),46362765841),((.product 90 89),67824486781),((.product 55 28),23162798014),((.product 91 55),57527511886),((.product 89 1),594059405),((.product 92 55),4062165350),((.product 93 55),15858140614),((.product 70 44),4857003965),((.product 67 0),15412431643),((.product 85 67),26190878221),((.product 33 4),1174151740),((.product 82 47),42215658101),((.product 82 19),26447958305),((.product 94 4),76185547612),((.product 54 4),29565592076),((.product 83 3),4672183447),((.product 79 62),396039634),((.product 78 59),29680895023),((.product 83 79),17843857453),((.product 26 7),2154672222),((.product 80 55),40555427680),((.product 70 7),56793094773),((.product 80 59),16259699037),((.product 93 77),792079208),((.product 67 8),30610615865),((.product 82 8),21447164259),((.product 61 11),15984634998),((.product 32 12),1174151740),((.product 18 12),34808157962),((.product 94 12),94634529296),((.product 58 12),129869024287),((.product 56 12),126847225080),((.product 19 12),21886122682),((.product 48 12),20740533185),((.product 44 12),13826397083),((.product 56 55),54483039635),((.product 80 79),19428015869),((.product 92 7),36188930702),((.product 28 7),11386463369),((.product 60 4),2421796981),((.product 64 4),42228358772),((.product 79 3),37659903629),((.product 79 0),108536926751),((.product 91 79),21364063341),((.product 82 59),45126439572),((.product 82 70),15584766634),((.product 82 54),70994751134),((.product 90 4),20446756657),((.product 88 82),11791268338),((.product 20 4),36950530907),((.product 82 25),7620927259),((.product 59 59),32475247530),((.product 93 3),1),((.product 89 67),26388898022),((.product 70 53),53536762342),((.product 89 63),24554455446),((.product 62 55),7365364404),((.product 94 55),72973056435),((.product 94 63),24356435645),((.product 84 55),70217226056),((.product 89 69),83564356434),((.product 89 61),41091813514),((.product 94 69),25015311217),((.product 94 66),58549045221),((.product 94 84),14726343068),((.product 87 84),5720553789),((.product 94 33),198019802),((.product 61 32),4168327793),((.product 61 25),31514840524)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14768,1,63248006710,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1803,5,14859636368,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10452,5,49112369666,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,204715973906,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,72017656094,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,107559173495,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,104716390558,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10672,9,4476429242,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5213,11,14859636369,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10401,9,140280727264,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5468,9,29448521838,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨5470,9,38015207098,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1374,9,83564265030,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14497,6,73126006369,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 94 18),3042265593),((.product 61 48),2969397645),((.product 61 23),3743353603),((.product 61 31),737820144),((.product 61 19),28685006486),((.five 6085726075),94115),((.five 6085571700),1530885),((.product 90 61),15387990862),((.product 90 53),12823806946),((.product 91 61),38685240409),((.product 93 62),2429818184),((.product 55 24),9146149514),((.product 55 43),15326239402),((.product 55 20),2957429268),((.product 90 55),71947055050),((.product 91 55),90293815660),((.product 92 63),2287545615),((.product 92 55),22067226314),((.product 70 43),10179241678),((.product 85 67),13758326309),((.product 61 3),77370480818),((.product 92 59),22268639218),((.product 63 3),4575091229),((.product 55 3),178991336378),((.product 82 43),12275551381),((.product 82 20),3),((.product 90 82),41526967070),((.product 94 83),48364084660),((.product 91 83),25712414960),((.product 92 82),4905275992),((.product 85 82),53921382180),((.product 93 83),8013996983),((.product 79 25),7838328816),((.product 79 26),3770732123),((.product 95 64),31839227756),((.product 95 78),30345312834),((.product 79 70),30271357185),((.product 60 59),44537278437),((.product 83 78),20092115509),((.product 53 7),51581334803),((.product 67 8),39180851960),((.product 17 12),4815605154),((.product 26 12),16744518559),((.product 85 12),12743275591),((.product 92 12),50935329328),((.product 22 12),7580518039),((.product 48 12),14926451950),((.product 28 12),266691816),((.product 94 8),7235464404),((.product 93 80),8013996983),((.product 79 60),7544939394),((.product 79 3),25026229913),((.product 94 60),30619666408),((.product 90 79),52087228253),((.product 83 55),8538373964),((.product 19 4),6988594595),((.product 28 4),12889228885),((.product 82 30),5980533499),((.product 82 17),6770145016),((.product 59 59),19434727598),((.product 93 3),23829733465),((.product 94 3),4428282649),((.product 89 70),49200765165),((.product 86 70),40756087654),((.product 88 70),7117394726),((.product 55 54),48508219218),((.product 95 63),39640702502),((.product 63 53),60705636034),((.product 87 55),6877529272),((.product 63 61),116135577879),((.product 93 92),13129775825),((.product 89 69),12632607397),((.product 94 93),6155193427),((.product 94 92),15818970810),((.product 89 84),43058479383),((.product 66 53),54313694305),((.product 66 61),11065232188),((.product 95 95),1469442253),((.product 87 84),5382794882),((.product 94 43),6806476227),((.product 94 46),2603282512),((.product 94 28),3715070725),((.product 95 33),4033214232),((.product 95 14),1970773340)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14768,1,173965246315,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1803,5,10000000000,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10436,5,22378238466,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,5,47621761534,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,130005091677,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,144994908323,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,70000000000,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,36034753685,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5213,11,10000000000,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10401,9,150000000000,⟨2,[(96,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,6,70000000000,⟨2,[(96,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5470,9,135000000000,⟨2,[(93,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 61 47),21671309000),((.product 61 22),1000000000),((.product 96 22),3678418735),((.product 96 27),9081972008),((.five 6085881700),854438),((.five 6085884200),732929),((.five 5353304200),16649),((.five 6085569200),20985),((.product 90 61),34983561728),((.product 95 62),30225336609),((.product 90 89),28321727501),((.product 92 61),31694710771),((.product 55 28),22805415523),((.product 55 45),11677884309),((.product 91 55),45202450652),((.product 92 55),27818828037),((.product 61 2),16610578457),((.product 94 58),38904358901),((.product 94 70),8534208623),((.product 92 59),35000000000),((.product 55 3),16713089996),((.product 49 4),9928086380),((.product 82 48),4914752303),((.product 82 47),1529194053),((.product 82 21),10714823559),((.product 82 19),19959239997),((.product 91 83),12686510912),((.product 62 4),60346154255),((.product 89 4),27445261151),((.product 84 79),67500000000),((.product 61 60),58389421543),((.product 96 79),43413942686),((.product 79 68),5000000000),((.product 81 55),1308188692),((.product 60 59),70000000000),((.product 18 7),1537218429),((.product 67 8),45000000000),((.product 96 9),37688524982),((.product 26 12),43208883713),((.product 61 13),68389421543),((.product 92 12),49840356657),((.product 91 12),43256014294),((.product 95 8),42262379555),((.product 96 56),39981115596),((.product 60 7),24533639632),((.product 79 3),80000000000),((.product 91 79),27313489088),((.product 95 4),49840356657),((.product 84 82),47506268213),((.product 88 82),35030982122),((.product 42 4),1071065450),((.product 82 15),11291554995),((.product 59 59),10000000000),((.product 93 3),40000000000),((.product 95 3),13310214728),((.product 94 3),8577474582),((.product 70 53),8388504243),((.product 67 53),70973839683),((.product 86 70),44840356657),((.product 88 67),20478471380),((.product 70 17),5000000000),((.product 89 63),37500000000),((.product 62 55),15302389765),((.product 55 32),851966477),((.product 93 92),13909414018),((.product 89 69),26643455002),((.product 93 91),6090585982),((.product 69 53),11713089996),((.product 95 91),29366797482),((.product 84 53),8356544998),((.product 87 61),4385808181),((.product 86 61),3919481048),((.product 95 34),464467275),((.product 95 48),6829508593),((.product 96 18),2808209963),((.product 96 26),2778339236),((.product 61 18),5328691000),((.product 96 25),6123295684),((.product 61 25),27000000000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14768,1,94450957922,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1823,5,12307692307,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10432,5,35925256299,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,5,93333333336,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,135136343081,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,111282051279,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,105861477546,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,121752351776,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14752,9,48924895432,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10387,5,122703676011,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10417,9,41876788251,⟨2,[(97,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,9,76445176765,⟨2,[(97,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 96 29),13745223330),((.product 96 32),14959371740),((.product 93 26),2052899962),((.product 61 28),12712384638),((.product 61 43),704281463),((.product 97 42),14967180595),((.product 97 20),18979538847),((.product 61 39),12540155023),((.product 97 27),5299959299),((.five 5596976702),822922),((.five 42697483),228360),((.product 90 61),24595126679),((.product 91 61),31780961594),((.product 94 62),28481254267),((.product 94 54),17277573005),((.product 93 84),3818940809),((.product 93 65),10179457334),((.product 55 43),13019233599),((.product 55 20),18871794872),((.product 91 55),55240380374),((.product 92 55),8766027056),((.product 59 24),1851717926),((.product 92 59),46666666667),((.product 55 3),128012814860),((.product 59 3),28717948718),((.product 14 4),23596792581),((.product 83 43),8205128204),((.product 82 23),24663198163),((.product 82 27),25304742067),((.product 84 4),108606757618),((.product 90 82),24761635160),((.product 92 83),36041670911),((.product 85 82),13987181035),((.product 83 3),88205128205),((.product 79 70),72083341823),((.product 60 59),55356794986),((.product 83 7),38365427061),((.product 68 12),6046123544),((.product 92 7),8162322764),((.product 91 7),20924211451),((.product 93 6),8786812084),((.product 92 81),1),((.product 91 79),8060893191),((.product 96 81),69943162952),((.product 90 79),44345064158),((.product 82 69),38365427061),((.product 82 65),50042560293),((.product 82 53),81656109548),((.product 19 4),15615695588),((.product 31 4),5308704784),((.product 20 4),42320463406),((.product 42 4),29432618911),((.product 63 59),28717948724),((.product 93 3),34156990178),((.product 59 25),3276487202),((.product 70 57),7972900213),((.product 89 70),49703737919),((.product 89 67),31390766474),((.product 70 53),17532054111),((.product 87 67),76922249217),((.product 89 63),76700307713),((.product 97 71),44725466532),((.product 63 53),39807686648),((.product 84 55),29583336163),((.product 87 63),14677900245),((.product 63 61),53361153734),((.product 93 93),7338950123),((.product 93 92),22210744995),((.product 89 69),17435897434),((.product 95 92),33806886747),((.product 97 65),126973060976),((.product 96 90),29376992002),((.product 93 19),2368590027),((.product 96 16),1118589461),((.product 96 34),496820446),((.product 94 34),3380569844),((.product 96 48),2466174731),((.product 95 43),17264020316),((.product 97 33),5813203524),((.product 61 18),10966255800),((.product 97 25),5714119539)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1884,1,38465912,⟨2,[(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨14548,5,67483829,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,149412809,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,156266274,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,92244193,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14497,6,90799308,⟨2,[(98,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,137528008,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨5470,9,99142413,⟨2,[(93,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10401,9,164572493,⟨2,[(98,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10656,9,4084761,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 93 18),130617),((.product 84 28),95495),((.product 61 28),7879725),((.product 61 44),19883695),((.product 61 34),12266902),((.product 84 35),95495),((.product 90 61),34904437),((.product 99 90),73567940),((.product 93 62),548069),((.product 55 23),4844973),((.product 90 55),14124220),((.product 92 55),23278643),((.product 70 47),1014930),((.product 94 58),11410890),((.product 91 70),25944159),((.product 92 67),5044920),((.product 93 67),4659867),((.product 93 58),11690200),((.product 59 35),37300),((.product 90 59),6967831),((.product 92 59),656657),((.product 67 3),59965834),((.product 17 4),38157499),((.product 83 48),6642415),((.product 82 27),9580174),((.product 84 4),28125076),((.product 96 82),3402004),((.product 92 83),14205216),((.product 85 82),33034753),((.product 99 79),42912387),((.product 79 59),35128674),((.product 60 59),1499814),((.product 83 78),12373113),((.product 99 7),16124566),((.product 80 69),30149746),((.product 55 8),87389618),((.product 67 8),35842768),((.product 55 11),41979309),((.product 26 12),15745468),((.product 99 12),33704933),((.product 98 12),69227730),((.product 92 12),53989176),((.product 91 12),16448749),((.product 22 12),22409352),((.product 96 10),2803403),((.product 77 63),32699470),((.product 92 7),29119349),((.product 96 7),14761477),((.product 90 80),37489018),((.product 60 4),138240158),((.product 79 3),28410433),((.product 93 79),11946502),((.product 96 81),19080628),((.product 82 72),26317648),((.product 97 4),10193634),((.product 87 82),25447230),((.product 83 61),11207543),((.product 82 30),14342229),((.product 82 29),837773),((.product 82 17),518016),((.product 83 25),15435993),((.product 82 14),3045384),((.product 59 59),14095698),((.product 93 3),18046480),((.product 69 59),8327430),((.product 94 3),20017010),((.product 70 62),2012324),((.product 99 70),24655969),((.product 88 70),27867446),((.product 89 55),3803734),((.product 63 61),83286519),((.product 55 26),9311457),((.product 93 92),14672213),((.product 93 90),14201435),((.product 69 66),40239587),((.product 68 61),3886879),((.product 96 95),1000608),((.product 94 91),14312249),((.product 99 61),49596576),((.product 97 90),15075592),((.product 61 50),39398624),((.product 93 38),188065),((.product 97 36),348077),((.product 93 42),4251471),((.product 96 48),2733682),((.product 61 33),3158525),((.product 61 25),12315897)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨10452,5,5747475887,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,6,93479824004,⟨2,[(98,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,183147430036,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,97932152338,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,112651414580,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,212772583956,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨1374,9,45681095541,⟨2,[(93,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10401,9,248588023658,⟨2,[(98,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 44),58197046459),((.product 61 43),25833426244),((.product 61 19),4537636852),((.five 5841350452),69893),((.five 6084321700),1163283),((.five 5596976702),12798),((.five 6085257950),329979),((.five 5595806075),323304),((.five 5572380643),114324),((.five 42697483),224415),((.five 41525606),619146),((.product 99 88),37356776028),((.product 96 61),40049785259),((.product 99 53),80842338880),((.product 61 0),54302309372),((.product 99 89),28860396074),((.product 98 93),6172164857),((.product 55 45),13435162479),((.product 96 55),21245780095),((.product 92 63),2873737944),((.product 96 70),5747475887),((.product 63 3),5747475887),((.product 83 48),4353918058),((.product 83 39),470492258),((.product 82 2),9402253560),((.product 58 4),48476827675),((.product 86 79),18019286755),((.product 79 53),14053249870),((.product 89 79),52200798560),((.product 78 55),94755274694),((.product 18 7),3622962523),((.product 97 77),37126262056),((.product 55 8),209105969838),((.product 70 8),154219333940),((.product 77 4),22793215165),((.product 83 8),164083638465),((.product 54 12),112442808269),((.product 58 12),67732706681),((.product 92 12),64931050826),((.product 91 12),69965945768),((.product 93 80),4120980896),((.product 92 7),30192841784),((.product 95 7),15666972970),((.product 90 7),45293409610),((.product 36 7),4333292427),((.product 93 78),33005281161),((.product 79 22),6736467490),((.product 79 34),418539643),((.product 79 40),6736467490),((.product 79 44),8412364034),((.product 79 46),1149495177),((.product 82 66),56730905895),((.product 84 82),4928421564),((.product 36 4),4128514143),((.product 23 4),9695365535),((.product 83 32),730955535),((.product 59 59),5747475887),((.product 93 3),27705455546),((.product 67 53),5747475887),((.product 86 70),2873737944),((.product 67 61),5747475887),((.product 55 53),47083166066),((.product 88 55),36463847752),((.product 63 61),11494951774),((.product 55 49),6586512441),((.product 93 92),12415858801),((.product 89 69),31378786169),((.product 93 91),1436868972),((.product 99 85),20504515601),((.product 69 53),156183611201),((.product 87 66),47336925254),((.product 86 69),6500894264),((.product 86 66),5246422198),((.product 99 95),8976002925),((.product 97 90),13902945103),((.product 94 90),26146840156),((.product 61 53),54335499545),((.product 84 61),21420273885),((.product 61 25),28558152502)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨10672,6,116312746,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,269230769,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,518302638,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,96153846,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 43 33),28778091),((.product 98 25),25887574),((.product 98 17),5621302),((.product 98 26),5621302),((.product 61 43),146425266),((.product 53 44),19230769),((.product 69 48),64461164),((.product 69 21),6533314),((.product 89 44),9615385),((.product 69 19),35110908),((.product 69 36),5571385),((.product 90 86),41927731),((.product 90 87),6149193),((.product 90 53),96153846),((.product 90 89),48076923),((.product 98 87),14053254),((.product 92 66),17600691),((.product 85 69),768243),((.product 98 63),14053254),((.product 98 76),28106509),((.product 83 48),29842660),((.product 88 4),141755753),((.product 84 4),21200123),((.product 51 4),98667859),((.product 95 82),26476430),((.product 62 4),14129949),((.product 89 4),26824804),((.product 79 25),41986876),((.product 79 17),7328855),((.product 86 79),70515854),((.product 87 79),38807313),((.product 89 79),67307692),((.product 82 81),53379229),((.product 62 7),112088061),((.product 83 7),11886316),((.product 90 77),76923077),((.product 66 8),21562796),((.product 62 12),40829962),((.product 58 12),385756700),((.product 66 13),35201381),((.product 92 12),211136791),((.product 98 8),238905325),((.product 69 56),21383409),((.product 92 7),63109005),((.product 96 7),22509125),((.product 79 79),81555932),((.product 82 58),49331330),((.product 98 4),123190535),((.product 83 53),97971111),((.product 87 83),6061449),((.product 48 4),13398883),((.product 41 4),69515708),((.product 28 4),31458699),((.product 83 25),50320816),((.product 89 69),91066025),((.product 98 90),102071006),((.product 89 84),57692308),((.product 66 54),50922411),((.product 88 66),76352419),((.product 84 53),115384615),((.product 88 84),57692308),((.product 98 34),2810651),((.product 98 48),23740134),((.product 98 44),2147440),((.product 69 26),7040276),((.product 88 30),9615385),((.product 69 15),2277431),((.product 61 25),46153846),((.product 47 47),8506463),((.product 47 43),15588648),((.product 48 43),24104159),((.product 33 25),11484178)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10913 (.normal d0) (.cut 14515 (.normal d1) (.cut 14499 (.normal d2) (.cut 10403 (.normal d3) (.cut 10419 (.normal d4) (.cut 14497 (.cut 611 (.normal d5) (.normal d6)) (.normal d7)))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 10913))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 10913))).push (cutRow 14515))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (cutRow 14499))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (flip (cutRow 14499))).push (cutRow 10403))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (flip (cutRow 14499))).push (flip (cutRow 10403))).push (cutRow 10419))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (flip (cutRow 14499))).push (flip (cutRow 10403))).push (flip (cutRow 10419))).push (cutRow 14497)).push (cutRow 611))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((((((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (flip (cutRow 14499))).push (flip (cutRow 10403))).push (flip (cutRow 10419))).push (cutRow 14497)).push (flip (cutRow 611)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=((((((base.push (flip (cutRow 10913))).push (flip (cutRow 14515))).push (flip (cutRow 14499))).push (flip (cutRow 10403))).push (flip (cutRow 10419))).push (flip (cutRow 14497)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 53 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 53 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩),p7⟩)⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C021

namespace H14Root10400.C022
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(1,16383,-2,10913)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1795,5,90885588,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10452,5,43234219,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,1820778,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,17509636,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5406,6,20024443,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10400,6,91109879,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,6,25132202,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,177151849,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,11638363,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,278434618,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨5214,8,138666917,⟨2,[(85,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10913,8,62086939,⟨2,[(94,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10672,9,15533208,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14752,9,26771361,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 84 43),552287),((.product 84 47),253431),((.product 84 21),1023687),((.product 69 43),37800560),((.product 69 47),12439169),((.product 69 21),620476),((.product 92 45),139518),((.product 92 23),162852),((.product 61 35),1420795),((.product 92 27),795490),((.product 92 35),220247),((.product 90 88),36442723),((.product 95 90),21718707),((.product 95 91),23279590),((.product 88 0),10012221),((.product 92 0),14062659),((.product 93 92),2613878),((.product 55 44),2824853),((.product 55 45),3669583),((.product 55 20),19567122),((.product 55 47),21789914),((.product 55 21),6576503),((.product 90 55),45032656),((.product 93 55),28724322),((.product 90 57),108721817),((.product 91 57),41178908),((.product 91 70),20255045),((.product 33 4),7375705),((.product 82 47),20823208),((.product 61 4),23523317),((.product 53 4),47642932),((.product 79 61),135281569),((.product 95 81),2495122),((.product 95 79),24670374),((.product 92 79),17007482),((.product 94 79),10012221),((.product 64 55),55353171),((.product 78 57),1551189),((.product 79 59),34314186),((.product 60 59),34314186),((.product 88 7),3190662),((.product 63 7),31420893),((.product 92 8),29121313),((.product 82 8),124643627),((.product 88 12),66142797),((.product 84 12),45983118),((.product 58 12),188473776),((.product 60 12),30862698),((.product 93 12),72801352),((.product 77 59),32762997),((.product 77 70),13414890),((.product 60 7),17911293),((.product 90 7),14792369),((.product 93 4),53940460),((.product 82 54),26405766),((.product 27 4),1194958),((.product 38 4),2728624),((.product 23 4),4466229),((.product 24 4),39099543),((.product 59 59),7497415),((.product 94 59),59321237),((.product 70 57),23522601),((.product 92 58),24671735),((.product 70 61),68574042),((.product 88 67),10012221),((.product 88 57),49309016),((.product 88 55),81744234),((.product 63 61),93393070),((.product 55 26),2059938),((.product 55 29),149321),((.product 94 92),550617),((.product 94 69),41055691),((.product 95 92),9759719),((.product 69 69),25265582),((.product 95 69),29887714),((.product 91 91),10936147),((.product 95 61),32777040),((.product 87 84),37896846),((.product 88 88),5006111),((.product 91 19),6504759),((.product 91 31),987431),((.product 91 41),462099),((.product 91 45),1047309),((.product 92 25),2298216),((.product 61 33),10040668),((.product 61 25),14075774)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14548,5,28517490283,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5406,6,46840644083,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5919,6,14392004443,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10401,6,136879511381,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,93237090506,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,65616774317,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,398703048006,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10913,8,155868961689,⟨2,[(94,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,20322043305,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5213,11,39622431982,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 95 25),2103275958),((.product 61 44),65274847307),((.product 61 43),30716268740),((.product 92 44),1139144523),((.product 92 19),228412948),((.five 6085491077),864697),((.five 6084319150),138812),((.five 6084321700),134616),((.five 5596976702),736635),((.five 5596976700),503363),((.product 95 88),11710161022),((.product 95 53),54169905608),((.product 91 53),13116680403),((.product 55 20),21305420156),((.product 55 22),14964786866),((.product 91 55),31672686994),((.product 85 55),15324238126),((.product 70 44),3425209011),((.product 70 43),22357166331),((.product 90 57),43997779012),((.product 95 57),94058856191),((.product 85 67),18367573573),((.product 33 4),19048834961),((.product 82 21),5617284215),((.product 82 36),17626722933),((.product 91 82),4845506079),((.product 91 83),13116680402),((.product 83 0),47401832526),((.product 85 82),81817767457),((.product 76 4),46063133360),((.product 81 57),17412548585),((.product 79 57),22965019433),((.product 79 58),28517490283),((.product 56 4),57409685741),((.product 72 12),149319754795),((.product 58 12),201265963344),((.product 93 12),130266417880),((.product 91 12),94625208219),((.product 90 12),23011099015),((.product 24 12),4019988895),((.product 82 56),38457442667),((.product 77 59),34069961132),((.product 85 7),59011185),((.product 79 79),51482509717),((.product 79 0),188555968688),((.product 82 82),38457442666),((.product 93 4),121967318935),((.product 82 53),58716390110),((.product 19 4),14633350417),((.product 23 4),5727738581),((.product 24 4),27491724310),((.product 82 25),6494780520),((.product 59 59),28517490283),((.product 94 59),82321514233),((.product 59 53),40753973198),((.product 88 59),58901192189),((.product 55 52),13762689820),((.product 94 70),79431903718),((.product 89 70),40000000000),((.product 87 70),14497075625),((.product 88 70),55236588897),((.product 87 67),31330665624),((.product 89 55),800718639),((.product 84 55),71249837000),((.product 88 55),62160352947),((.product 88 63),23420322044),((.product 55 49),15784467991),((.product 94 66),156413103828),((.product 94 61),23420322044),((.product 92 53),13116680403),((.product 86 69),78478622985),((.product 88 86),11710161022),((.product 95 21),7702387563),((.product 91 48),1367557471),((.product 61 33),5703498057),((.product 61 25),45068295392)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14768,1,142656100293,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10460,5,50791590170,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5406,6,134284683963,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,6,56302860038,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,112166708000,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,87782957898,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,8,202222222226,⟨2,[(94,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,202461057147,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14752,9,11331820251,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 91 17),5282911011),((.product 91 26),2623655462),((.product 91 30),5472292042),((.product 61 43),10510751689),((.product 86 47),6677618713),((.product 96 24),1065711752),((.product 96 45),4266037067),((.product 61 34),2310307173),((.product 88 19),26893552281),((.product 61 27),2310307172),((.product 96 35),7338268146),((.five 6085493577),3910036),((.five 5597367325),223668),((.five 5596976702),510625),((.five 6085571700),1185030),((.five 6085569200),3975),((.product 95 88),49568550735),((.product 95 87),14716133239),((.product 61 0),125125146135),((.product 85 61),11856057725),((.product 95 94),30713512982),((.product 92 0),37700122690),((.product 55 37),11822496286),((.product 55 16),7738779565),((.product 90 55),18730574529),((.product 85 67),92459637783),((.product 82 37),12620631067),((.product 93 82),13481427811),((.product 92 79),11557155843),((.product 78 59),23114311676),((.product 15 7),2799214721),((.product 77 23),5535455697),((.product 77 19),4940219624),((.product 61 8),92319115421),((.product 82 8),72013642825),((.product 96 10),24765129823),((.product 26 12),14236305728),((.product 18 12),16818715095),((.product 83 12),20864712489),((.product 91 13),657069636),((.product 20 12),18119008377),((.product 28 12),268342618),((.product 91 11),44813523359),((.product 77 57),145715316025),((.product 77 55),76741072606),((.product 80 7),12638636365),((.product 95 7),27890960978),((.product 36 7),14740044528),((.product 93 4),55318727987),((.product 82 69),12638636365),((.product 87 82),5094780887),((.product 23 4),6342630141),((.product 82 30),5392571120),((.product 59 53),29843845607),((.product 87 59),11856057725),((.product 94 67),110248292698),((.product 89 57),23712115449),((.product 96 58),32156148898),((.product 96 57),31489893227),((.product 88 70),53372172436),((.product 87 67),11105930788),((.product 62 55),31579818646),((.product 65 55),57376508392),((.product 84 55),20677561807),((.product 55 18),15232933236),((.product 55 14),2799886672),((.product 94 92),17416695290),((.product 93 93),2),((.product 94 69),172081394672),((.product 94 66),5378665209),((.product 89 69),64564481444),((.product 89 66),11656140492),((.product 96 94),15679092945),((.product 87 69),23522951487),((.product 88 69),117190561494),((.product 96 50),16381958428),((.product 86 86),33571170994),((.product 91 27),806287131),((.product 91 16),13956190413),((.product 91 21),8909089328),((.product 91 37),1817368331),((.product 95 48),3270150364),((.product 95 43),1649969403),((.product 96 32),907038366),((.product 61 30),2312555165),((.product 61 25),1917438389)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 611 (.normal d0) (.cut 124 (.normal d1) (.normal d2)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 611))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 611))).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 611))).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩)
end H14Root10400.C022

namespace H14Root10400.C023
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(1,16383,-2,14515)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,34646723547,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14532,5,28070175439,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1823,6,350877193,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,34329327631,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,126817254388,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,29557014618,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,298536169445,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,68745089319,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5197,11,20584795322,⟨2,[(87,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,9,126549707602,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14499,6,38947368421,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1372,9,47114086454,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1358,9,145751410622,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 61 44),16624331317),((.product 61 48),10416604355),((.product 95 43),2101929768),((.product 69 43),4210526316),((.product 92 44),4476898396),((.product 89 34),643274854),((.five 6085884200),1085968),((.five 5597366075),36652),((.five 5353304200),345216),((.product 90 61),20233918129),((.product 90 53),60648277106),((.product 95 90),2871329424),((.product 90 89),13009194780),((.product 94 92),3355988679),((.product 55 28),21613091422),((.product 55 46),3256055477),((.product 91 55),62074079276),((.product 93 63),3742690058),((.product 89 1),19473684211),((.product 61 2),39181286550),((.product 18 4),17712162017),((.product 82 20),7290290126),((.product 82 16),327485380),((.product 82 0),158907629995),((.product 63 4),42593047737),((.product 84 79),19707602339),((.product 89 79),6491228070),((.product 79 55),19618378898),((.product 79 70),26978817587),((.product 18 7),7612616338),((.product 95 7),69172712499),((.product 62 7),171342298),((.product 83 80),31345029240),((.product 94 77),25964912281),((.product 67 8),116621355974),((.product 82 8),53997373601),((.product 17 12),17854983678),((.product 61 12),37500334856),((.product 70 12),33257454287),((.product 83 12),72266930390),((.product 56 12),102388317358),((.product 93 12),34010783017),((.product 91 12),34213933395),((.product 22 12),20236777301),((.product 42 12),3489609924),((.product 77 63),20584795322),((.product 93 7),20417679363),((.product 79 78),22222222222),((.product 60 4),61102272644),((.product 79 4),42095336679),((.product 90 79),43742690058),((.product 82 82),43340845381),((.product 83 59),29707602339),((.product 93 4),10453739790),((.product 82 66),72180387965),((.product 27 4),3010920427),((.product 48 4),14912869355),((.product 59 59),28070175439),((.product 89 70),49661901523),((.product 95 70),11331860400),((.product 86 70),28343209963),((.product 70 25),5016226976),((.product 55 55),84552278951),((.product 89 63),39181286550),((.product 68 55),25957497764),((.product 95 55),16055249742),((.product 95 63),32690058480),((.product 87 55),52730806893),((.product 55 33),1700665941),((.product 55 26),3216540288),((.product 89 66),5672514620),((.product 94 91),3355988679),((.product 89 84),15827046925),((.product 95 69),38128654971),((.product 69 61),21169590643),((.product 84 53),28228947087),((.product 91 44),4476898396),((.product 95 25),5032573156),((.product 61 25),26760233918)]⟩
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
end H14Root10400.C023

namespace H14Root10400.C024
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(-1,16383,2,14515),(1,16383,-2,14499)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,17864349030,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1803,5,10000000000,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14548,5,69999999988,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,105011844170,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,240174922272,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,101980253822,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10672,9,55143552976,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5197,11,10000000000,⟨2,[(87,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,9,31835027584,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10403,9,92147062703,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14499,4,26017909713,⟨2,[(96,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1374,9,135000000000,⟨2,[(94,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10401,6,104825077738,⟨2,[(96,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 95 33),1808043029),((.product 96 24),8235242154),((.product 61 19),5241729046),((.product 61 27),15043240856),((.product 96 19),13802259178),((.product 96 27),11606336003),((.five 5109319200),49434),((.five 6085884200),1575566),((.product 90 53),64349484951),((.product 96 90),8188544116),((.product 91 53),26493108704),((.product 93 61),27264087120),((.product 95 63),13104026520),((.product 91 55),55614737142),((.product 55 0),29728892416),((.product 93 63),17412538869),((.product 93 55),44665083208),((.product 70 44),652361106),((.product 90 57),4576501050),((.product 93 59),17587461130),((.product 83 44),2796427459),((.product 82 47),7302965366),((.product 90 83),20887391175),((.product 91 83),1550445496),((.product 82 0),197612184441),((.product 82 2),37725440727),((.product 84 79),11782673637),((.product 60 55),79431895972),((.product 96 7),16447212885),((.product 63 7),45198398729),((.product 92 8),4131434615),((.product 70 8),45432408578),((.product 56 4),68289605235),((.product 56 7),36514826839),((.product 83 10),9822948465),((.product 69 12),112088166563),((.product 70 12),58670168756),((.product 61 13),81621381613),((.product 64 12),29356645201),((.product 94 12),25958366899),((.product 93 12),95071776487),((.product 91 12),4558203427),((.product 96 77),1150127991),((.product 95 8),37263145590),((.product 93 7),8873393961),((.product 60 4),477582765),((.product 64 4),62410234046),((.product 79 3),64466716121),((.product 91 79),23970488834),((.product 79 45),2796427459),((.product 79 42),1274819010),((.product 83 74),4822948465),((.product 92 83),8873393961),((.product 89 82),10177611782),((.product 82 53),52793032812),((.product 82 15),14690718376),((.product 83 25),18311506881),((.product 59 59),80000000000),((.product 73 55),19597182584),((.product 94 3),57412538869),((.product 96 59),4392642573),((.product 89 70),55464506461),((.product 61 58),9124011541),((.product 86 70),17913641684),((.product 72 55),26901238282),((.product 89 63),20087461131),((.product 71 61),13255446153),((.product 55 26),11105239102),((.product 89 69),9870410330),((.product 94 91),29739128088),((.product 95 93),24120228699),((.product 92 53),22361674091),((.product 89 61),16966160283),((.product 89 84),17784488004),((.product 95 0),1727523410),((.product 66 53),45259179340),((.product 69 61),8384231470),((.product 96 61),71587158903),((.product 88 84),6464710520),((.product 91 44),2065717307),((.product 95 28),7822098692),((.product 96 18),7822098692),((.product 96 32),1874232169),((.product 61 25),2953329867)]⟩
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
end H14Root10400.C024

namespace H14Root10400.C025
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(-1,16383,2,14515),(-1,16383,2,14499),(1,16383,-2,10403)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,179600993390,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1803,5,4444444446,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10432,5,67608530450,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,5,74309214330,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,45186811030,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,91919563280,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,72357452367,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,36930442961,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5213,11,4444444431,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,9,155555555691,⟨2,[(97,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10401,6,135285095295,⟨2,[(97,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5470,9,132357452375,⟨2,[(94,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 91 17),692012540),((.product 61 44),7747216711),((.product 61 47),20406141659),((.product 97 44),9043337472),((.product 97 20),10671316112),((.product 92 44),5368220984),((.product 92 47),5413944280),((.five 6085881700),152634),((.five 6084319200),86024),((.five 6085884200),994958),((.five 6085648575),227105),((.five 6085257950),25088),((.five 6085569200),125303),((.product 90 53),67558571096),((.product 91 87),1660086188),((.product 61 0),116324587774),((.product 96 62),67051920443),((.product 96 54),14294552317),((.product 93 84),1),((.product 92 91),1),((.product 55 44),26592544569),((.product 55 45),5641089080),((.product 55 47),15102007048),((.product 55 31),626070075),((.product 93 63),37154607159),((.product 95 70),28246195074),((.product 96 58),7846099210),((.product 85 67),1954397535),((.product 49 4),8334420956),((.product 82 34),1),((.product 82 35),7606058402),((.product 83 0),49423243777),((.product 63 4),75040389390),((.product 82 2),105518162704),((.product 79 49),1632999049),((.product 79 26),10428234079),((.product 79 69),14692925090),((.product 60 59),1),((.product 95 56),30008478277),((.product 96 8),114921694330),((.product 93 7),27069721460),((.product 64 4),105751851040),((.product 94 79),152238737),((.product 94 81),623170621),((.product 93 79),20652706781),((.product 91 79),53063928913),((.product 79 28),60895495),((.product 82 72),42174062206),((.product 90 4),50486037351),((.product 88 82),44393398700),((.product 23 4),4525727429),((.product 24 4),20639643496),((.product 59 59),78753658719),((.product 96 3),18977629785),((.product 88 70),84068412708),((.product 70 17),5505390929),((.product 89 63),1734281734),((.product 62 55),75166075256),((.product 97 63),27069721492),((.product 55 51),22655660077),((.product 75 61),61196380712),((.product 63 61),51683937261),((.product 55 18),10901655136),((.product 55 17),2982413544),((.product 94 93),37954132959),((.product 92 89),1730031351),((.product 93 93),12),((.product 89 69),17691069088),((.product 95 93),17931233050),((.product 92 88),2021743543),((.product 89 84),16532299796),((.product 69 53),24617861876),((.product 69 61),101378935754),((.product 95 91),17880673891),((.product 96 90),24351217975),((.product 97 84),10585926548),((.product 97 88),26163820643),((.product 88 61),8931114936),((.product 91 19),6824594979),((.product 91 21),144662919),((.product 91 47),3120894837),((.product 97 18),9894992394),((.product 97 26),12170209932),((.product 61 18),7316279437),((.product 97 25),3324856682),((.product 61 25),15946425136)]⟩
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
end H14Root10400.C025

namespace H14Root10400.C026
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(-1,16383,2,14515),(-1,16383,2,14499),(-1,16383,2,10403),(1,16383,-2,10419)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,45729513615,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,5,12307692314,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10436,5,65397452976,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,27935880353,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,176742707916,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,100180369001,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,182273617299,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,148407125502,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5197,11,8,⟨2,[(87,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,9,95928445794,⟨2,[(98,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10387,5,145097195213,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 97 17),31039713422),((.product 94 17),1750656778),((.product 61 24),9557064091),((.product 98 37),10172855771),((.product 61 19),19796936640),((.product 61 38),11343435166),((.product 98 38),13183428452),((.five 5353069202),72395),((.five 6085257952),63900),((.five 6060660641),43939),((.five 42697483),871048),((.product 91 61),9687918469),((.product 98 96),43986079987),((.product 96 62),2887273219),((.product 93 61),2509765549),((.product 91 89),31608574457),((.product 55 28),8992175217),((.product 55 20),2213386007),((.product 55 40),11169240457),((.product 55 37),1134314051),((.product 91 55),49636029120),((.product 93 55),74861450369),((.product 90 57),70991566021),((.product 59 43),5128205128),((.product 93 59),46666666661),((.product 82 20),9007399847),((.product 83 43),1892442456),((.product 82 47),12162612409),((.product 82 40),2444157895),((.product 82 39),8736095673),((.product 90 83),26811909291),((.product 96 83),5975863002),((.product 92 4),31551407514),((.product 94 83),3441409),((.product 71 4),21620740049),((.product 79 61),32830064157),((.product 18 7),3155212565),((.product 26 12),15299359193),((.product 87 12),7719897582),((.product 93 12),12891183161),((.product 97 9),36896498347),((.product 95 8),16672248330),((.product 91 7),12588565685),((.product 78 4),102892532859),((.product 79 3),88205128207),((.product 91 79),44102564104),((.product 97 60),4693990319),((.product 79 43),6312685747),((.product 82 63),118510464708),((.product 93 4),76896623990),((.product 23 4),20875810107),((.product 41 4),13674448399),((.product 59 59),64615384616),((.product 63 59),28717948718),((.product 94 3),35674640109),((.product 55 52),10605343137),((.product 89 70),42121952394),((.product 70 53),8440938447),((.product 88 70),23798108470),((.product 88 67),37411551768),((.product 89 63),97534741187),((.product 97 1),32010837890),((.product 87 63),13747310095),((.product 63 61),41334106222),((.product 55 32),2969532891),((.product 94 85),2967245886),((.product 89 69),17435897434),((.product 94 91),17837320054),((.product 92 53),63217148915),((.product 98 69),25045534037),((.product 69 61),5019531096),((.product 96 91),30572767865),((.product 98 98),9059456590),((.product 96 90),11493061196),((.product 88 61),28880398401),((.product 94 27),1345346768),((.product 94 43),4216472827),((.product 94 45),2908598712),((.product 97 31),2430870174),((.product 61 26),5661538462),((.product 98 17),28947536232)]⟩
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
end H14Root10400.C026

namespace H14Root10400.C027
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(-1,16383,2,14515),(-1,16383,2,14499),(-1,16383,2,10403),(-1,16383,2,10419),(1,16383,-2,1970)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,94246282,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1795,5,181854459,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1811,5,20255637,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1823,6,89251637,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10416,6,197542051,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,79135026,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,194124366,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,143590542,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 95 29),66965),((.product 96 33),2334580),((.product 94 25),2225335),((.product 61 28),5711207),((.product 61 44),12918007),((.product 69 43),46253465),((.product 69 22),3064318),((.product 92 28),763913),((.product 92 44),3100569),((.product 92 24),11838451),((.product 92 47),6714551),((.product 61 27),3535227),((.product 95 87),5367),((.product 91 88),4331473),((.product 91 86),8698938),((.product 96 61),14504382),((.product 100 90),25499762),((.product 100 91),11928634),((.product 98 66),26849643),((.product 91 69),67817223),((.product 92 90),7551434),((.product 94 84),6794635),((.product 93 69),7257583),((.product 94 68),4283198),((.product 93 92),5030406),((.product 55 43),8185313),((.product 99 55),23816520),((.product 99 59),24453338),((.product 59 2),76601710),((.product 59 3),55757914),((.product 82 48),7081465),((.product 82 47),5564818),((.product 98 82),10883005),((.product 94 83),534316),((.product 88 79),15602863),((.product 79 61),55181840),((.product 87 79),9631897),((.product 100 79),14048584),((.product 88 7),12881327),((.product 66 8),46584914),((.product 25 12),8450126),((.product 18 12),8060652),((.product 87 12),24992222),((.product 100 12),23138828),((.product 89 12),30506781),((.product 99 12),40673257),((.product 93 12),13127416),((.product 40 12),2800650),((.product 42 12),13926779),((.product 94 10),15722661),((.product 77 77),1977822),((.product 77 59),31826843),((.product 80 80),23191229),((.product 99 7),40941401),((.product 91 80),7656266),((.product 91 7),75468236),((.product 21 7),7283983),((.product 96 78),13304383),((.product 97 79),901861),((.product 99 4),15712177),((.product 97 4),90916421),((.product 100 82),33555890),((.product 42 4),29931204),((.product 82 30),23197118),((.product 82 26),4491831),((.product 92 59),2043170),((.product 61 59),37616540),((.product 84 59),895563),((.product 100 70),34485205),((.product 89 55),36138955),((.product 92 63),8765166),((.product 87 55),35494891),((.product 55 25),3199869),((.product 89 69),40585251),((.product 94 91),11881942),((.product 94 90),19077656),((.product 96 93),9475916),((.product 100 66),11269860),((.product 87 69),27766899),((.product 88 66),31916750),((.product 91 91),19016247),((.product 95 91),34694199),((.product 96 90),28055799),((.product 100 84),24000108),((.product 84 61),75229813),((.product 94 41),2377138),((.product 94 42),305208),((.product 96 44),2645684),((.product 92 25),18182762),((.product 61 33),1946683),((.product 69 17),11800784),((.product 66 25),4500096),((.square #[12,-2,6,0,3,-6,5,0,-10,-1,1,-10,-2,11]),21469)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14768,1,70475841110,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1795,5,116000000001,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,5,97608738725,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1823,5,55337779409,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14556,5,32222478762,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,31473657570,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10656,6,86897060088,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,33666281853,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,25349670852,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,180811823573,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,186379146813,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5197,11,83777521237,⟨2,[(87,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 23),2044336352),((.product 66 43),819727017),((.product 66 47),4958792320),((.product 69 21),11916819989),((.product 92 43),6176209681),((.product 92 48),5958409995),((.product 61 27),338212736),((.five 6084321650),682433),((.five 5353306075),10504),((.five 41525556),364786),((.five 41525606),142277),((.product 90 88),2657565888),((.product 100 86),10639703642),((.product 100 87),24676188787),((.product 100 53),6111239381),((.product 91 53),2189141100),((.product 99 61),13378036374),((.product 100 89),35315892430),((.product 99 66),14501268164),((.product 93 89),1211917416),((.product 99 92),18527809846),((.product 55 43),4627760217),((.product 55 22),230555092),((.product 55 19),755504248),((.product 97 55),40341761431),((.product 91 67),37055619690),((.product 55 3),8513506398),((.product 83 44),11448328077),((.product 82 48),15611258929),((.product 82 35),1151076105),((.product 90 82),16915806313),((.product 58 4),2273676944),((.product 79 25),10268322169),((.product 87 79),55991332923),((.product 89 79),47780521681),((.product 88 7),18483622478),((.product 54 7),55502937507),((.product 89 80),2944380309),((.product 80 59),74111239380),((.product 69 8),282943039490),((.product 55 8),46661121507),((.product 82 11),10266822166),((.product 26 12),4623980037),((.product 86 12),5706283635),((.product 99 12),5930645397),((.product 22 12),14603551111),((.product 43 12),5178189503),((.product 24 12),204986700),((.product 101 77),2891296945),((.product 86 77),53083364),((.product 91 7),4833140928),((.product 100 7),79675189579),((.product 60 4),6819505166),((.product 64 4),35632049952),((.product 99 79),38820883064),((.product 99 81),4833140928),((.product 79 27),6057687484),((.product 79 22),2518619618),((.product 79 48),6231385103),((.product 79 43),14161272320),((.product 79 24),6125198672),((.product 94 4),32040776426),((.product 89 83),1767273604),((.product 97 4),15671465381),((.product 98 4),6082436189),((.product 90 4),44029489687),((.product 83 18),2577415056),((.product 83 17),9924768180),((.product 70 53),31070593548),((.product 58 53),8744545545),((.product 101 55),40341761428),((.product 99 93),4834063618),((.product 89 69),42423834829),((.product 100 99),27388415145),((.product 87 69),14527139433),((.product 88 66),25472860565),((.product 91 91),18527809845),((.product 97 90),1445648473),((.product 87 53),2423834832),((.product 61 61),21516421142),((.product 92 17),3429610029),((.product 92 25),5380150606),((.product 61 25),14793766067)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1795,5,209488243427,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14556,5,104426002771,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1823,6,139399531468,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5919,6,31997425662,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10656,9,423191797865,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,67319958693,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5213,11,24177040112,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 96 25),6656828510),((.product 96 15),1408218851),((.product 95 33),5624140340),((.product 91 33),1119870909),((.product 94 25),543736452),((.product 102 28),3788838054),((.product 102 24),16519599014),((.product 102 45),5735232277),((.product 102 48),3026776494),((.product 102 47),10792038544),((.product 66 44),7911479945),((.product 92 43),11044260028),((.five 5353069202),56382),((.five 6085884200),2508034),((.five 5353306075),304364),((.five 5572380641),432553),((.five 6085571700),2122596),((.product 95 87),6790205780),((.product 101 100),7662517290),((.product 101 96),3904220416),((.product 101 91),5522130014),((.product 95 89),1179480933),((.product 97 89),33199344223),((.product 92 91),1274781005),((.product 94 61),17410505353),((.product 94 87),8887736284),((.product 101 94),19023515428),((.product 99 92),12689027201),((.product 94 89),28545364700),((.product 100 55),2544951591),((.product 97 75),42275039826),((.product 59 45),9001951954),((.product 59 43),1203319502),((.product 59 41),11883248600),((.product 90 59),12088520053),((.product 97 59),5028140911),((.product 82 44),10368103240),((.product 82 20),5088164609),((.product 82 47),19149424414),((.product 82 40),2616426183),((.product 82 35),16096366617),((.product 88 4),47252142793),((.product 91 82),28061384195),((.product 102 4),9964942550),((.product 88 7),15762725467),((.product 101 80),19778699863),((.product 69 8),375887505768),((.product 92 8),17886122633),((.product 17 12),1717376006),((.product 26 12),16526632722),((.product 101 12),21425929173),((.product 43 12),28395207578),((.product 24 12),8229594662),((.product 91 9),21784232366),((.product 89 77),1272475795),((.product 77 53),2268326418),((.product 99 7),33113607525),((.product 100 7),45870414307),((.product 48 7),9335404962),((.product 43 7),52316252695),((.product 23 4),8187187271),((.product 82 33),10151221760),((.product 94 2),33202488711),((.product 88 67),1201014292),((.product 61 55),33416320886),((.product 88 55),3142000920),((.product 99 94),13063299689),((.product 89 69),39653968541),((.product 89 66),16688215877),((.product 88 66),81855141541),((.product 91 91),16293222684),((.product 97 96),1607781069),((.product 102 101),5521391661),((.product 98 91),1033081642),((.product 102 87),7779242663),((.product 61 61),30650069155),((.product 94 34),3982590873),((.product 91 21),4116643615),((.product 91 34),4565698479),((.product 97 23),1412075829),((.product 95 48),6125631295),((.product 91 43),5612724757),((.product 97 24),604269727),((.product 98 44),3106594785),((.product 102 30),6855103186),((.product 66 17),20756108809),((.product 102 25),19546080167),((.product 102 49),90265708)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1795,5,120936698128,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,5,100161760232,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1823,5,61781208869,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10444,5,23241347347,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,22057030899,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10656,6,122369424100,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,60437247705,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,132932300065,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,268261028130,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5213,11,87821954525,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 101 30),2440731617),((.product 87 46),3578981832),((.product 53 45),181780316),((.product 66 43),10617485880),((.product 66 48),4646417825),((.product 69 47),11179745133),((.product 66 23),5312770290),((.product 92 43),6471833),((.product 92 48),15082770735),((.product 88 19),467562342),((.five 5353069202),184678),((.five 6085491077),225272),((.five 5572379391),750562),((.five 6061832568),39488),((.product 101 61),27386200129),((.product 101 51),43373879171),((.product 91 53),53488518311),((.product 99 61),33608642407),((.product 101 92),34159838928),((.product 92 91),2981202990),((.product 103 90),29815362249),((.product 103 101),23991495258),((.product 99 69),18218623853),((.product 85 69),28219667497),((.product 99 92),15314525769),((.product 55 19),4944366333),((.product 93 55),5182915741),((.product 99 55),12256217873),((.product 91 67),9393563340),((.product 91 70),15273082218),((.product 101 59),38480380331),((.product 83 47),9216719524),((.product 82 38),22756201560),((.product 90 82),37820673542),((.product 97 83),9829426717),((.product 93 83),33538355841),((.product 99 83),8295842735),((.product 104 82),8495627325),((.product 85 83),4243133741),((.product 87 81),3125802165),((.product 103 81),14307646591),((.product 82 81),3603767538),((.product 80 59),51384706821),((.product 101 56),5843062048),((.product 69 8),120657797288),((.product 59 9),31535235579),((.product 26 12),11925897316),((.product 87 12),40587943124),((.product 91 12),10892783608),((.product 22 12),20801881410),((.product 99 9),35651775032),((.product 86 77),37564485488),((.product 99 7),4108888232),((.product 100 7),16496902326),((.product 99 81),18218623853),((.product 79 27),18229822460),((.product 79 48),4074357421),((.product 103 83),45931022985),((.product 91 4),25093270850),((.product 97 4),23422087784),((.product 100 4),14158194817),((.product 86 83),39757700825),((.product 82 50),31144222844),((.product 82 29),6756800065),((.product 87 59),10817464124),((.product 88 59),16283775981),((.product 88 67),19638652236),((.product 103 55),43916402432),((.product 86 63),2603263405),((.product 94 93),5487039599),((.product 103 69),70883817705),((.product 103 66),9325798968),((.product 101 85),3949753191),((.product 92 87),21118134837),((.product 89 88),6060516930),((.product 87 69),18254234374),((.product 86 69),94199261342),((.product 86 65),13436496914),((.product 91 91),23711188589),((.product 101 100),18345620730),((.product 88 53),15592218615),((.product 88 50),9568366850),((.product 94 43),4352032825),((.product 94 44),1003163703),((.product 92 17),14750054958),((.product 69 25),7643491480),((.product 66 25),7904579135),((.product 61 25),13173140271)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14768,1,192785764,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1795,5,400000000,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,9,209158524,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10672,9,198055712,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 47 14),1244039),((.product 48 25),1315452),((.product 43 33),7273175),((.product 39 17),1092821),((.product 39 33),1999346),((.product 105 17),28985505),((.product 105 29),786828),((.product 101 30),14028385),((.product 91 33),8328604),((.product 86 46),595455),((.product 86 43),42033447),((.product 84 43),28453234),((.product 87 45),1865598),((.product 86 47),13563948),((.product 88 37),1971693),((.product 53 46),3773799),((.product 53 22),11712897),((.product 66 42),5000000),((.product 87 19),8971302),((.product 86 38),58198),((.product 87 35),3364169),((.product 90 87),35940188),((.product 97 87),18693186),((.product 102 53),68239767),((.product 101 54),17576136),((.product 95 69),34118119),((.product 99 51),82516732),((.product 101 92),3157931),((.product 94 53),43814493),((.product 102 55),33744032),((.product 85 55),3064545),((.product 82 44),15905203),((.product 83 47),3870625),((.product 88 4),123054108),((.product 86 64),61747341),((.product 82 64),99019520),((.product 69 8),358427920),((.product 30 12),34352648),((.product 105 13),33145736),((.product 91 12),51228464),((.product 100 12),3783819),((.product 36 12),33620367),((.product 22 12),37759148),((.product 23 12),24836847),((.product 41 12),19062038),((.product 101 11),26877910),((.product 94 10),6841264),((.product 102 9),45436854),((.product 105 9),13515068),((.product 77 77),25000000),((.product 105 8),55021830),((.product 99 7),45043447),((.product 41 7),3357885),((.product 105 6),8815024),((.product 101 64),28886353),((.product 82 70),29922236),((.product 82 65),61043283),((.product 22 4),24921443),((.product 88 59),46806083),((.product 103 55),27021805),((.product 63 61),58564485),((.product 105 104),8107499),((.product 102 93),2281573),((.product 100 99),8741634),((.product 92 86),21375119),((.product 87 69),42524505),((.product 88 68),60308387),((.product 102 91),31250000),((.product 91 91),25000000),((.product 105 100),47385806),((.product 87 51),49673660),((.product 86 86),5640463),((.product 91 19),5784915),((.product 101 39),18924798),((.product 105 27),4029827),((.product 94 46),80756),((.product 101 16),5142837),((.product 101 22),4858587),((.product 105 21),3286828),((.product 101 23),265310),((.product 91 43),15052441),((.product 105 43),19121208),((.product 105 24),17500000),((.product 66 18),14835219),((.product 66 17),20222149),((.product 88 15),16548772),((.product 39 19),948883),((.product 43 19),9445611),((.product 47 47),7987021),((.product 33 17),4373213),((.product 25 25),4320438)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1795,5,138728324,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14752,6,64518674,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,201377280,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,300578035,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5213,11,294797688,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 44 17),6990795),((.product 31 17),4322696),((.product 101 29),6575730),((.product 101 30),1694712),((.product 93 15),1786591),((.product 87 41),3698783),((.product 53 28),15397823),((.product 61 34),28577259),((.product 61 31),5760420),((.product 92 44),17105119),((.product 104 24),574346),((.product 92 22),183435),((.product 104 34),5382718),((.product 87 19),28198640),((.product 92 19),29018308),((.product 104 39),7551168),((.product 104 35),6626054),((.product 100 87),34850652),((.product 101 53),81374715),((.product 97 53),7668300),((.product 102 69),31791908),((.product 94 53),10683199),((.product 104 102),26996410),((.product 99 69),63583815),((.product 104 0),139761435),((.product 55 48),21919628),((.product 55 47),17886393),((.product 101 55),53025076),((.product 102 55),99273047),((.product 55 0),37973044),((.product 93 55),198776048),((.product 67 43),16562063),((.product 70 31),5096120),((.product 91 70),102395652),((.product 93 70),46242775),((.product 94 58),53890159),((.product 51 4),28146361),((.product 102 82),14287974),((.product 75 4),55907083),((.product 104 78),33130269),((.product 15 7),30251329),((.product 33 7),6161339),((.product 84 7),37755594),((.product 77 4),53616696),((.product 92 11),8932954),((.product 92 12),61329344),((.product 47 10),9302021),((.product 99 7),47821948),((.product 101 7),118113972),((.product 82 76),29342224),((.product 94 4),139516074),((.product 103 82),48286009),((.product 104 83),34121970),((.product 99 4),34937254),((.product 97 4),67186166),((.product 19 4),5982258),((.product 45 4),2540932),((.product 94 3),73422911),((.product 90 3),28639300),((.product 43 3),31661053),((.product 75 53),76527510),((.product 74 53),83641048),((.product 55 25),10467600),((.product 104 103),8535034),((.product 103 92),21086497),((.product 104 92),31154790),((.product 92 92),21217714),((.product 99 99),5780347),((.product 89 69),26011561),((.product 102 94),29220899),((.product 101 93),9289725),((.product 92 61),58663545),((.product 92 86),8125679),((.product 87 69),13253639),((.product 88 66),88879182),((.product 102 102),7225434),((.product 88 61),54353356),((.product 101 39),2302908),((.product 94 48),13871303),((.product 101 16),3880365),((.product 91 31),1250266),((.product 101 22),10167384),((.product 101 23),6399309),((.product 101 47),6458475),((.product 91 43),33114724),((.product 101 28),3131634),((.product 104 25),19925863),((.product 86 26),828726),((.product 66 25),6604397),((.product 88 17),4591449),((.product 61 25),4621269),((.product 34 19),11525862),((.product 47 39),2599063),((.product 47 31),4621453),((.product 47 47),2909344),((.product 104 49),1182246),((.product 17 17),6337145)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨14768,1,83732368688,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1795,5,153817502953,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,5,76242810905,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1823,5,34583721652,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10460,5,55413266278,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,5,27692307694,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1823,6,70711928985,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10656,6,187046157131,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,68367109145,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,242392826575,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 66 47),25274136086),((.product 69 21),6571119624),((.product 92 44),14328055350),((.product 92 47),5840421334),((.product 92 21),3187511050),((.five 6084321700),1425819),((.five 6061832518),1009860),((.five 41525606),372013),((.product 101 88),13879502088),((.product 96 88),487201588),((.product 97 53),5102729007),((.product 91 53),83478542672),((.product 99 53),81878773585),((.product 101 89),20569344706),((.product 101 92),25402009319),((.product 92 91),9254103709),((.product 103 88),31825783041),((.product 99 66),33999374206),((.product 99 92),37564161472),((.product 103 89),15994630779),((.product 55 43),2072060519),((.product 98 55),4896113013),((.product 91 57),9292391452),((.product 91 67),9053234151),((.product 102 67),6675276282),((.product 101 70),12691262488),((.product 91 70),22583286992),((.product 59 41),2532593629),((.product 59 23),8486944772),((.product 59 19),7635114920),((.product 93 59),32154471945),((.product 59 2),21874220034),((.product 59 3),36616636198),((.product 82 46),27248217152),((.product 88 4),39403265965),((.product 100 82),4235166099),((.product 75 4),19944704524),((.product 79 18),16230313555),((.product 88 79),70794637213),((.product 86 79),13811543027),((.product 81 59),6133661937),((.product 25 7),3944624952),((.product 87 80),21377629291),((.product 83 80),16289991246),((.product 53 8),33535486375),((.product 66 8),61404372306),((.product 69 8),96108486198),((.product 99 77),44738794643),((.product 77 4),52475983625),((.product 82 10),39329546010),((.product 88 12),44208008924),((.product 76 12),7216843716),((.product 16 12),1401127089),((.product 24 12),8561971561),((.product 103 8),38608799143),((.product 89 77),52307692308),((.product 101 8),13219657002),((.product 87 77),30930063016),((.product 90 7),14303063693),((.product 60 4),57981068878),((.product 99 78),7568897665),((.product 79 48),12023766650),((.product 89 83),1657067862),((.product 82 69),49995619769),((.product 83 53),8500061647),((.product 86 83),7933268200),((.product 82 33),6280114629),((.product 82 25),8047654559),((.product 59 17),3652705550),((.product 89 67),4393782927),((.product 101 2),40922461138),((.product 55 33),1004862558),((.product 94 94),407801225),((.product 103 99),17783721017),((.product 92 89),9746140385),((.product 89 69),87753789843),((.product 94 91),291997237),((.product 103 101),22441594517),((.product 101 99),5573015922),((.product 92 87),6344281278),((.product 92 88),16885160568),((.product 89 61),22726664904),((.product 66 53),46841814022),((.product 87 66),65857121560),((.product 88 69),62819129430),((.product 102 91),23997634546),((.product 103 43),219571716),((.product 101 21),1897981087),((.product 101 44),2765636231),((.product 92 17),17541389257),((.product 53 25),24444731750)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨1795,5,299999999999,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14556,5,66666666700,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,544085396164,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10672,9,89247937178,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 91 33),5527740097),((.product 102 24),9239867462),((.product 102 43),17303063522),((.product 102 23),2406861255),((.product 86 22),2574266914),((.product 66 44),12551094235),((.product 69 21),17438531801),((.product 92 44),3053350506),((.product 88 19),11297899350),((.product 102 27),175622487),((.five 6084319200),8214),((.five 5107759200),604025),((.five 6085726075),1666667),((.five 41525606),3804428),((.product 101 53),2628254275),((.product 95 53),4984180636),((.product 91 53),35699016688),((.product 97 66),39214289922),((.product 91 66),2392210256),((.product 97 69),52321912471),((.product 99 61),52680839974),((.product 102 93),4353219973),((.product 102 99),6804256028),((.product 101 92),23322244059),((.product 102 85),3444332464),((.product 99 92),19368675343),((.product 101 63),18638500872),((.product 97 55),684004325),((.product 102 1),47078232817),((.product 99 55),9542125377),((.product 67 43),12277853140),((.product 59 41),13333333333),((.product 59 47),342553182),((.product 89 3),4501530668),((.product 99 59),25824931975),((.product 25 4),27120350114),((.product 82 22),10083391603),((.product 82 38),5868531993),((.product 82 27),12397848202),((.product 82 35),5372587606),((.product 100 82),26547898869),((.product 88 78),42214956194),((.product 102 7),34904028652),((.product 82 80),23194245875),((.product 97 77),15187612702),((.product 69 8),329348611976),((.product 92 8),37378913652),((.product 25 12),3513115164),((.product 63 12),92813125227),((.product 100 12),28428502870),((.product 47 12),41909834866),((.product 43 12),83890369150),((.product 24 12),12739971624),((.product 94 8),45948685594),((.product 87 77),1952719181),((.product 94 7),48771331179),((.product 91 7),37191764873),((.product 47 7),25578331877),((.product 43 7),13315777849),((.product 101 6),33333333336),((.product 95 79),55273238394),((.product 94 4),23594088277),((.product 82 33),20133789450),((.product 89 59),24466519947),((.product 87 59),29723325401),((.product 61 59),4825276643),((.product 94 2),2213748586),((.product 87 57),21016142736),((.product 97 93),13386079886),((.product 96 93),26563877063),((.product 92 53),7121305958),((.product 89 61),18376176220),((.product 89 84),4582609615),((.product 88 66),75622457535),((.product 102 102),16560733306),((.product 91 91),25833333333),((.product 102 87),7594965423),((.product 61 61),22029209892),((.product 94 35),112320797),((.product 96 39),1064018509),((.product 94 37),3502679602),((.product 94 46),2020745873),((.product 101 21),3203678831),((.product 96 23),636350604),((.product 101 23),2065319279),((.product 101 48),5919041142),((.product 98 42),1222737011),((.product 101 44),402699571),((.product 89 30),3208992783),((.product 89 32),2517731481),((.product 86 29),8852409475),((.product 66 17),27501916154),((.product 102 15),16269864651),((.product 88 15),951697711)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 611 (.normal d0) (.cut 115 (.cut 124 (.normal d1) (.normal d2)) (.cut 124 (.cut 737 (.cut 806 (.cut 63 (.normal d3) (.normal d4)) (.normal d5)) (.normal d6)) (.normal d7))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 611))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (flip (cutRow 611))).push (cutRow 115)).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 611))).push (cutRow 115)).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((((base.push (flip (cutRow 611))).push (flip (cutRow 115))).push (cutRow 124)).push (cutRow 737)).push (cutRow 806)).push (cutRow 63))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((((base.push (flip (cutRow 611))).push (flip (cutRow 115))).push (cutRow 124)).push (cutRow 737)).push (cutRow 806)).push (flip (cutRow 63)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((base.push (flip (cutRow 611))).push (flip (cutRow 115))).push (cutRow 124)).push (cutRow 737)).push (flip (cutRow 806)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((base.push (flip (cutRow 611))).push (flip (cutRow 115))).push (cutRow 124)).push (flip (cutRow 737)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 62 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 62 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=(((base.push (flip (cutRow 611))).push (flip (cutRow 115))).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 62 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 62 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩),p5⟩),p6⟩),p7⟩)⟩)⟩)
end H14Root10400.C027

namespace H14Root10400.C028
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(1,16383,-2,9138),(-1,16383,2,10913),(-1,16383,2,14515),(-1,16383,2,14499),(-1,16383,2,10403),(-1,16383,2,10419),(-1,16383,2,1970)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,146656726915,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,5,193897798720,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10452,5,57550376257,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,77327013151,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14512,6,133125705043,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,66874294957,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,42648625079,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10672,9,52001012729,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14768,9,229918447148,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 97 17),2590882622),((.product 69 44),12115293621),((.product 69 48),7731255363),((.product 99 44),9612968563),((.product 92 44),4906702300),((.five 6085493577),2661613),((.product 90 88),8451564808),((.product 98 61),44138631409),((.product 97 61),19592404529),((.product 90 89),8267008932),((.product 93 87),5978746747),((.product 93 53),40489879738),((.product 99 98),2893072649),((.product 97 89),3871144244),((.product 99 97),23309431043),((.product 94 88),5959842464),((.product 94 61),24358365567),((.product 94 53),12808383149),((.product 99 0),9700457135),((.product 92 0),16646965328),((.product 93 89),4675560869),((.product 94 89),14887446375),((.product 55 44),6370608341),((.product 55 43),4422555735),((.product 91 55),32831647795),((.product 70 44),8934400450),((.product 70 43),26136476545),((.product 97 70),9205879457),((.product 88 3),34651128771),((.product 93 59),28775188129),((.product 59 2),1389746114),((.product 84 4),32972248400),((.product 90 83),59522301146),((.product 91 82),9813404599),((.product 69 4),103188353611),((.product 93 83),61417708700),((.product 82 2),77177185456),((.product 59 4),86453955974),((.product 60 53),2127350728),((.product 99 79),4747056755),((.product 92 79),10680863633),((.product 69 7),127613587453),((.product 99 8),81747858499),((.product 92 8),86567015965),((.product 55 8),124790266545),((.product 77 4),125883507982),((.product 82 8),8812377804),((.product 79 56),10352120402),((.product 79 77),2771165342),((.product 26 12),14345110064),((.product 18 12),4123643013),((.product 88 12),111671144244),((.product 62 12),157536366833),((.product 93 12),116711808144),((.product 91 12),108748125747),((.product 97 12),6852071172),((.product 90 12),8567831774),((.product 93 7),21717223433),((.product 79 60),23429383220),((.product 60 4),104405879457),((.product 94 79),8084703566),((.product 98 79),8844166256),((.product 79 41),979759477),((.product 82 82),185896673465),((.product 94 4),1855517266),((.product 93 4),125073915184),((.product 82 62),19626809199),((.product 59 59),56160630143),((.product 97 3),62667895070),((.product 58 55),51770279204),((.product 89 70),13756916801),((.product 88 70),35084605106),((.product 88 67),15894957451),((.product 70 17),12666094662),((.product 89 69),65473436951),((.product 95 93),4197932344),((.product 99 87),20266980800),((.product 69 53),101477403474),((.product 87 69),31667177720),((.product 97 91),8072860257),((.product 97 97),5056459667),((.product 87 84),16718573739),((.product 97 43),3344640270),((.product 99 25),1176566566),((.product 61 33),10334431395),((.product 69 25),6431192067),((.product 61 25),22583607849)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C028

namespace H14Root10400.C029
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(1,16383,-2,14556),(-1,16383,2,9146),(-1,16383,2,9138)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,20055710,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,5,80222841,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,6,205491444,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,308635097,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,85873458,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,299721448,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 43 25),1889694),((.product 61 47),2083565),((.product 61 40),167131),((.five 6084321700),2185),((.five 5107759200),99),((.product 90 53),152506964),((.product 85 61),67966574),((.product 93 0),38161560),((.product 55 0),13370474),((.product 85 55),24791086),((.product 90 57),177158774),((.product 49 4),27298050),((.product 90 82),104233983),((.product 86 79),27011540),((.product 79 61),34967502),((.product 87 79),9322191),((.product 79 53),55413185),((.product 89 79),20575673),((.product 79 52),14261838),((.product 53 8),95264624),((.product 93 8),181615599),((.product 55 8),205013928),((.product 67 8),171587744),((.product 77 4),26740947),((.product 55 11),13370474),((.product 49 12),17126940),((.product 25 12),3004643),((.product 51 12),4695583),((.product 62 12),148786311),((.product 53 13),13370474),((.product 81 12),4695583),((.product 85 12),44807004),((.product 91 12),62912853),((.product 35 12),3799973),((.product 19 12),18097891),((.product 83 56),49582173),((.product 77 57),62952646),((.product 79 60),14261838),((.product 60 4),30640669),((.product 79 0),54521820),((.product 83 83),38607242),((.product 82 82),24345404),((.product 83 54),13370474),((.product 91 4),15320334),((.product 84 83),14150418),((.product 86 83),4745988),((.product 88 83),10972277),((.product 61 58),835655),((.product 55 54),49582173),((.product 89 69),31476323),((.product 89 61),49025070),((.product 87 69),13370474),((.product 61 54),37883008),((.product 86 69),2347791),((.product 88 66),15758058),((.product 84 53),9331476),((.product 61 61),74651811),((.product 43 43),14485422),((.product 44 44),672238)]⟩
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
end H14Root10400.C029

namespace H14Root10400.C030
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(1,16383,-2,14768),(-1,16383,2,14556)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14768,1,131903973508,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1807,6,132146799114,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1823,6,42555187633,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,145033112591,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,20093818976,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,72753863128,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,85562913885,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,221059602644,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14768,9,23592715253,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1827,12,86357615892,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10460,12,38940397353,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 44),32695364231),((.five 6085493577),92715),((.product 90 86),17582781447),((.product 90 53),1920529801),((.product 92 87),10638796906),((.product 92 54),4219094925),((.product 69 0),20529801328),((.product 90 89),22715231783),((.product 88 1),10264900664),((.product 91 2),25496688733),((.product 92 70),11),((.product 70 0),22516556286),((.product 59 0),1986754966),((.product 85 59),10264900660),((.product 82 28),1),((.product 82 47),11725165562),((.product 82 27),5245033112),((.product 88 4),29922737308),((.product 87 4),11012693154),((.product 90 83),79395695363),((.product 54 4),102836644592),((.product 85 82),35041390727),((.product 82 2),12715231788),((.product 79 25),4254966891),((.product 78 61),15761589404),((.product 91 64),5827814570),((.product 91 79),96829470185),((.product 79 70),22516556299),((.product 79 59),36953642388),((.product 54 7),62649006624),((.product 83 7),5943708609),((.product 92 56),27105408385),((.product 91 8),10046909493),((.product 66 8),91545253858),((.product 69 8),111103752771),((.product 67 8),173774834445),((.product 59 11),34304635754),((.product 90 12),54238410595),((.product 92 10),31324503301),((.product 79 9),28874172182),((.product 77 59),4635761588),((.product 57 56),4370860938),((.product 77 55),26225165554),((.product 77 69),2),((.product 77 53),26887417232),((.product 60 4),22461368640),((.product 79 3),14437086093),((.product 79 1),49403973505),((.product 92 78),7),((.product 92 79),72723509910),((.product 79 44),5943708609),((.product 79 46),4503311258),((.product 83 83),5513245028),((.product 83 57),26887417206),((.product 82 54),7433774834),((.product 90 4),69310154514),((.product 84 83),7889072848),((.product 48 4),16548565117),((.product 44 4),3545253864),((.product 70 57),3),((.product 70 55),3),((.product 69 58),4),((.product 69 57),18410596021),((.product 57 54),36688741714),((.product 88 70),10264900662),((.product 55 49),3841059603),((.product 89 69),10264900664),((.product 92 85),20685706404),((.product 89 61),927152318),((.product 69 53),53112582773),((.product 91 62),6026490066),((.product 61 54),9271523180),((.product 92 90),2),((.product 91 61),31324503309),((.product 84 53),31655629127),((.product 87 87),5132450332),((.product 61 61),92880794675),((.product 88 61),5562913908),((.product 61 33),3152317881),((.product 61 25),5741721854)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14768,1,250689842477,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,103346007605,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,75824519922,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,93307984791,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,90021407803,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,82737642586,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,41378406876,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,159348180337,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5923,4,28060836502,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14540,4,75285171103,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.five 6085493577),201521),((.product 90 88),14837045084),((.product 90 53),18331682483),((.product 93 88),32851711027),((.product 93 84),14391634981),((.product 92 90),7670650009),((.product 87 0),336773493),((.product 90 89),16520912548),((.product 85 61),12457424034),((.product 85 66),23536121673),((.product 70 0),20836501901),((.product 59 0),20836501901),((.product 82 47),16548082351),((.product 90 83),16549829057),((.product 93 83),1985387311),((.product 82 2),79255945724),((.product 79 33),3831975376),((.product 64 61),14543459970),((.product 91 79),27829717438),((.product 92 60),14030418251),((.product 79 66),5647399644),((.product 79 70),11869934285),((.product 54 7),78769637132),((.product 61 8),31625608418),((.product 93 56),69948344357),((.product 66 8),64527590504),((.product 69 8),105890660447),((.product 67 8),171102661597),((.product 56 4),13392337924),((.product 82 9),4761052710),((.product 59 11),41673003802),((.product 88 12),28060836502),((.product 84 12),26965949878),((.product 54 12),71846715873),((.product 58 12),28060836502),((.product 83 12),25026040835),((.product 56 12),81442310765),((.product 77 59),33612167300),((.product 57 56),4714828897),((.product 77 55),684410646),((.product 93 8),18275340554),((.product 77 53),25551330798),((.product 90 7),19373528879),((.product 93 79),25844330127),((.product 79 31),4032335368),((.product 79 23),6406322225),((.product 79 20),1091776635),((.product 79 44),4464922091),((.product 79 46),11367777529),((.product 82 58),3970774622),((.product 89 83),10790278088),((.product 86 83),10151984748),((.product 82 25),7772885580),((.product 93 2),37642585551),((.product 88 67),1010320478),((.product 61 52),4201254646),((.product 55 54),28212927757),((.product 92 63),37642585551),((.product 88 55),11749049430),((.product 88 63),1010320478),((.product 55 49),3650190114),((.product 89 69),37642585551),((.product 89 61),25233089433),((.product 91 54),18275340554),((.product 93 0),19367244997),((.product 69 53),26235741445),((.product 88 66),13096143400),((.product 93 90),12100307804),((.product 84 53),679724361),((.product 84 61),27690513468),((.product 86 61),16679660457),((.product 61 25),2518878274),((.product 88 49),336773493)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14768,1,209789473684,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,77473684211,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨1807,6,54736842105,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,234105263158,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,29714681441,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,40052631579,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,53916897507,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10656,9,132421052632,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4899,3,80105263158,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11476,3,87684210526,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 61 27),3551800554),((.five 6085493577),415789),((.five 5572379391),255263),((.product 90 88),18918282548),((.product 94 61),32300554017),((.product 90 89),23105263158),((.product 85 69),40210526316),((.product 55 19),105263158),((.product 70 43),7684210526),((.product 70 0),5473684211),((.product 59 44),3347368421),((.product 59 42),4336842105),((.product 59 0),5473684211),((.product 82 20),5941643583),((.product 82 47),13342197599),((.product 82 16),8060203139),((.product 82 19),6668882733),((.product 88 4),75122807018),((.product 92 4),17535087719),((.product 85 82),8501385042),((.product 82 2),40132963989),((.product 84 79),19915512465),((.product 79 69),5368421053),((.product 79 52),19591874423),((.product 79 67),2315789474),((.product 79 76),14723915051),((.product 83 79),31697137581),((.product 88 7),8421052632),((.product 54 7),37002770083),((.product 61 8),60703601108),((.product 66 8),112736842105),((.product 67 8),137368421053),((.product 56 4),162277931671),((.product 61 10),16706371191),((.product 59 11),66000000000),((.product 54 12),127207756233),((.product 83 12),34653739612),((.product 79 10),16513388735),((.product 77 55),46210526316),((.product 77 53),20000000000),((.product 90 7),6127423823),((.product 79 79),2842105263),((.product 60 4),17543859649),((.product 94 79),25414589104),((.product 90 79),9301477378),((.product 82 73),4474607572),((.product 82 71),43076638966),((.product 93 82),84025854),((.product 94 4),17535087719),((.product 76 61),40063711911),((.product 70 57),14947368421),((.product 57 55),13894736842),((.product 63 57),14947368421),((.product 84 57),23789473684),((.product 61 52),7831024931),((.product 55 55),13368421053),((.product 69 55),13894736842),((.product 63 61),6778393352),((.product 89 69),40210526316),((.product 69 53),60000000000),((.product 61 54),16747922438),((.product 66 61),7684210526),((.product 84 61),8167590028),((.product 88 84),4186980609),((.product 61 25),10669806094)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14768,1,70616739508,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,38112522686,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,93926496348,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,6,78185117967,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,27385947936,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,96509697274,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,27152293668,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,92152321940,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,292256503327,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14548,3,106606170599,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨811,10,77096188748,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 61 48),2780037428),((.product 61 40),1062853718),((.product 61 37),2035389257),((.product 69 21),9258318209),((.product 61 35),4560845663),((.product 94 19),834845735),((.product 93 19),834845735),((.five 6085493577),788566),((.product 90 88),18983666062),((.product 90 89),18983666062),((.product 70 0),6884452511),((.product 85 70),4513006655),((.product 59 44),9880760554),((.product 59 41),7085299456),((.product 82 45),2115193810),((.product 82 40),3136553383),((.product 82 37),8895050315),((.product 82 21),3291131829),((.product 82 19),3438450748),((.product 82 27),8385403298),((.product 90 82),52788341029),((.product 93 4),1),((.product 92 4),9413188142),((.product 79 70),13575317604),((.product 83 79),15680580762),((.product 93 7),9643073203),((.product 66 8),156116152451),((.product 70 8),118354506960),((.product 56 4),38112522681),((.product 59 11),49328493649),((.product 84 12),13346261776),((.product 92 12),9413188142),((.product 54 12),38572292800),((.product 95 12),40907441018),((.product 77 55),37967332123),((.product 93 77),10925589837),((.product 94 77),10925589837),((.product 90 7),38262933626),((.product 79 78),20000000000),((.product 95 79),14537205082),((.product 90 79),7576821525),((.product 83 59),15097104669),((.product 92 82),15147951520),((.product 95 4),27331294177),((.product 88 82),5058099468),((.product 82 30),2115193810),((.product 82 26),2115193809),((.product 82 49),769205931),((.product 89 59),7713248639),((.product 88 59),7713248639),((.product 59 25),3215428193),((.product 57 55),37047791894),((.product 63 57),15680580762),((.product 89 70),4742891712),((.product 92 57),114942529),((.product 94 57),114942529),((.product 88 67),229885057),((.product 61 57),35465508759),((.product 84 57),3445411251),((.product 69 55),44404113733),((.product 92 55),114942529),((.product 93 55),6636418633),((.product 94 55),6751361162),((.product 72 61),9717176172),((.product 63 61),5774038707),((.product 89 69),22202056867),((.product 69 61),15426497278),((.product 88 69),22202056867),((.product 84 53),9289331396),((.product 61 51),5774038707),((.product 61 26),7659088639),((.product 69 17),6168179068),((.product 61 25),7806126122)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,6,289156626508,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14512,6,293975903613,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,9,416867469878,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 44 25),6850426095),((.product 61 20),18134978940),((.five 6085884200),1626506),((.five 6084321700),1024096),((.product 90 61),4731119600),((.product 90 53),125746889999),((.product 95 0),20481927711),((.product 90 55),24855519640),((.product 90 57),105264962288),((.product 70 0),40963855422),((.product 49 4),31325301205),((.product 82 44),2624155158),((.product 82 48),4069938290),((.product 90 82),7767655990),((.product 90 83),27975315898),((.product 82 0),40963855422),((.product 85 82),49397590363),((.product 79 49),6347340582),((.product 79 17),8192771084),((.product 79 65),24360858066),((.product 78 57),40963855422),((.product 79 59),24360858066),((.product 61 8),107542364580),((.product 95 8),344578313249),((.product 70 8),260240963863),((.product 82 8),110049955921),((.product 83 8),340552453711),((.product 49 12),31325301205),((.product 54 12),3),((.product 85 12),2),((.product 77 55),40963855422),((.product 31 8),13012048193),((.product 34 8),80963855420),((.product 90 7),45783132529),((.product 79 19),4872171613),((.product 79 46),4872171613),((.product 84 82),77510040162),((.product 82 18),19759036145),((.product 73 61),6513860319),((.product 69 57),40963855424),((.product 72 61),97188755020),((.product 89 84),22668723675),((.product 69 53),40963855424),((.product 88 84),22668723675),((.product 61 26),1302772064),((.product 47 47),3137819571),((.product 43 43),23171907141),((.product 25 25),5875991772)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10460 (.normal d0) (.cut 14540 (.normal d1) (.cut 11476 (.normal d2) (.cut 14548 (.normal d3) (.normal d4)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 10460))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 10460))).push (cutRow 14540))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 10460))).push (flip (cutRow 14540))).push (cutRow 11476))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 10460))).push (flip (cutRow 14540))).push (flip (cutRow 11476))).push (cutRow 14548))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 10460))).push (flip (cutRow 14540))).push (flip (cutRow 11476))).push (flip (cutRow 14548)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩)
end H14Root10400.C030

namespace H14Root10400.C031
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(-1,16383,2,11168),(-1,16383,2,14770),(-1,16383,2,14768)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5919,5,49123994500,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5919,6,21145796600,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,285777021800,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,4,177356124800,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10656,9,169294973300,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 90 28),1947938010),((.product 90 31),284869210),((.product 66 43),1768547880),((.product 69 41),661420340),((.product 69 27),4833629380),((.product 90 0),39874070800),((.product 85 84),1813888075),((.product 85 69),2482930200),((.product 55 44),8401318450),((.product 55 41),2376535210),((.product 63 21),1877271680),((.product 55 22),363698460),((.product 55 16),363698460),((.product 55 36),1942138120),((.product 57 47),1608227870),((.product 67 44),1720569000),((.product 67 37),2325982140),((.product 70 22),134123010),((.product 57 27),1947762260),((.product 70 0),34410015500),((.product 59 36),1578439660),((.product 59 35),184298060),((.product 90 3),24161602250),((.product 85 59),731121050),((.product 70 3),11228324250),((.product 82 48),7137783550),((.product 82 23),2012754520),((.product 82 22),3319154220),((.product 82 38),3194459940),((.product 82 35),9530866450),((.product 82 0),38438771100),((.product 84 79),10128951400),((.product 84 60),5532898600),((.product 78 69),3146453700),((.product 78 55),6837043650),((.product 79 70),40115643650),((.product 79 59),40029947300),((.product 83 79),4843992000),((.product 83 78),4739328300),((.product 80 69),18244113500),((.product 91 56),35134895550),((.product 91 77),16059342600),((.product 69 8),170396353800),((.product 55 8),49917860800),((.product 59 8),3904694800),((.product 70 10),269028600),((.product 59 10),269028600),((.product 59 11),23899118300),((.product 88 12),12514233100),((.product 54 12),90332396900),((.product 91 12),11392755700),((.product 22 12),14417656680),((.product 77 77),14281177700),((.product 56 55),9710690600),((.product 66 56),4965860400),((.product 84 77),23576340100),((.product 84 56),9160674750),((.product 78 78),10416491200),((.product 91 60),35134895550),((.product 82 26),11732154310),((.product 82 29),4915028940),((.product 82 17),13001046070),((.product 59 54),18210729100),((.product 84 59),5040896050),((.product 88 59),4562658650),((.product 59 26),238103780),((.product 89 70),6190424325),((.product 84 70),30588052125),((.product 88 70),34760986000),((.product 70 18),11428224670),((.product 63 25),5863262520),((.product 90 89),12080801125),((.product 90 62),1233603250),((.product 90 84),11468265825),((.product 84 84),5156112375),((.product 84 50),392519350),((.product 91 91),5696377850),((.product 90 30),1556557130),((.product 69 17),1520607300),((.product 84 14),1028075850),((.product 47 21),1932874856),((.product 43 21),313391178),((.product 43 34),2759693446)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5919,5,33812478,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5919,6,4541313,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,413022378,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,249534078,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,9,206246981,⟨2,[(92,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10657,9,51653545,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10401,6,23987463,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5918,6,17201765,⟨2,[(84,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 33),3495606),((.product 47 33),1375332),((.product 91 43),1863591),((.product 61 43),15309478),((.product 90 28),1281871),((.product 90 47),15908670),((.product 84 23),196069),((.product 90 34),2033527),((.product 91 31),1186879),((.product 91 21),2820989),((.product 84 21),1682490),((.product 69 43),1628282),((.product 69 40),369097),((.product 69 34),4163363),((.product 92 42),2120291),((.product 92 22),3014806),((.product 62 19),4851642),((.product 62 27),948112),((.product 69 27),1200961),((.product 88 0),7504765),((.product 51 0),53686432),((.product 55 48),13251200),((.product 55 35),2310892),((.product 57 43),2918192),((.product 70 28),1845487),((.product 70 42),8471723),((.product 57 0),17186855),((.product 67 1),1630830),((.product 59 42),3016243),((.product 82 41),18091745),((.product 82 39),326166),((.product 82 2),128595095),((.product 64 25),5058508),((.product 84 81),2162931),((.product 84 60),13675357),((.product 79 63),844014),((.product 78 70),6063859),((.product 81 59),15076857),((.product 78 59),31347959),((.product 56 0),74232422),((.product 69 8),130400907),((.product 70 8),189990322),((.product 59 8),123426627),((.product 82 8),173290719),((.product 55 11),51117506),((.product 89 12),2477609),((.product 33 13),7872317),((.product 23 13),1382442),((.product 77 70),11755923),((.product 92 77),31328811),((.product 60 23),1845487),((.product 82 70),15498331),((.product 82 68),113459235),((.product 27 4),4352218),((.product 76 59),1264245),((.product 72 59),1264245),((.product 59 54),12122507),((.product 84 76),2273980),((.product 59 49),672500),((.product 70 58),3476316),((.product 58 57),4740561),((.product 84 52),12848915),((.product 70 49),4217674),((.product 89 63),422007),((.product 74 69),10858262),((.product 63 53),8440617),((.product 87 55),14369951),((.product 84 55),3481033),((.product 91 55),20304346),((.product 87 63),2792287),((.product 84 71),7217139),((.product 55 18),5378883),((.product 92 54),51617518),((.product 92 90),727185),((.product 92 88),18995513),((.product 91 69),44633550),((.product 47 0),11474072),((.product 41 0),12687576),((.product 90 25),6344422),((.product 91 25),2239044),((.product 43 19),199285),((.product 47 21),1460222),((.product 47 47),3618349),((.product 84 49),3791890)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5919,5,11438615,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5919,6,44116940,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,434420805,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,141901051,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10641,5,368122589,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 33 19),1164830),((.product 92 17),23341855),((.product 92 33),3860838),((.product 84 44),6212232),((.product 91 43),8526805),((.product 84 41),1318662),((.product 91 47),9605745),((.product 90 23),5310908),((.product 91 34),5008468),((.product 62 23),805064),((.product 93 21),32247399),((.product 84 38),915247),((.product 90 27),4803997),((.product 69 27),8655698),((.product 92 91),2202208),((.product 92 89),79561949),((.product 55 28),825124),((.product 55 44),13992781),((.product 55 43),14236732),((.product 55 41),10777334),((.product 57 34),6966081),((.product 70 19),8182785),((.product 69 2),12665276),((.product 93 2),24849779),((.product 59 46),12143373),((.product 59 35),2544860),((.product 93 3),49376430),((.product 15 4),16027713),((.product 18 4),89082757),((.product 82 43),25466737),((.product 82 41),1860858),((.product 82 37),13733614),((.product 82 2),18179866),((.product 58 4),47304317),((.product 64 25),1705626),((.product 93 5),35870859),((.product 64 63),4749956),((.product 79 70),90217330),((.product 82 64),64542450),((.product 84 80),19099252),((.product 90 7),14395258),((.product 80 70),40704722),((.product 69 8),139598713),((.product 77 0),194007458),((.product 70 8),88477990),((.product 77 4),63345812),((.product 55 11),71882558),((.product 59 11),35931626),((.product 62 12),34026230),((.product 87 13),2132033),((.product 37 13),377475),((.product 40 13),392270),((.product 77 63),4749956),((.product 80 0),55179451),((.product 21 4),22724464),((.product 82 29),15594472),((.product 82 17),12300734),((.product 82 15),13705925),((.product 76 69),276892),((.product 59 54),15886522),((.product 87 59),3836715),((.product 84 59),8015588),((.product 67 58),138446),((.product 93 52),44800196),((.product 87 70),33111729),((.product 84 70),28878845),((.product 70 18),11546695),((.product 67 26),797435),((.product 57 26),949991),((.product 68 63),3659770),((.product 84 55),6487191),((.product 34 1),391580),((.product 55 18),27689),((.product 55 25),10751487),((.product 63 49),1163755),((.product 93 87),16271772),((.product 93 84),10523615),((.product 90 69),38913853),((.product 84 54),18657478),((.product 90 84),21733431),((.product 84 84),8225141),((.product 88 84),9294128),((.product 91 91),13906315),((.product 92 47),2315129),((.product 93 18),39234891),((.product 93 17),21144747),((.product 34 27),43607),((.product 43 21),6235224),((.product 23 22),322986),((.product 34 20),272359),((.product 33 33),1628189),((.product 84 49),1471030)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5919,6,22264178164000,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,91531993612800,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,53821138094000,⟨2,[(94,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,0,29762233774200,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10672,6,25262237995000,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 47 33),830171360832),((.product 94 18),332429854940),((.product 91 23),1016235864120),((.product 91 21),55676044220),((.product 84 39),193974904920),((.product 94 88),13547671285850),((.product 94 51),346723758500),((.product 92 84),3318122660575),((.product 55 44),914224576480),((.product 66 1),1057369487800),((.product 67 43),4540164296400),((.product 94 58),11132089082000),((.product 92 70),8750026916600),((.product 59 44),1730660842380),((.product 59 41),211473897560),((.product 59 48),1525413153660),((.product 91 3),7564124850300),((.product 92 59),2231373254400),((.product 82 44),2281638876740),((.product 82 41),121669749140),((.product 82 38),1744770936140),((.product 82 35),1185040012040),((.product 88 4),29606870077800),((.product 85 82),7564124850300),((.product 92 82),11956935049300),((.product 75 4),5851681402700),((.product 84 79),12758382855150),((.product 84 78),5201181023650),((.product 78 69),5746315531600),((.product 79 70),21710634734400),((.product 69 6),4563977108600),((.product 83 80),4328404062600),((.product 94 56),29347881287200),((.product 69 8),49560733671000),((.product 56 4),46243426442300),((.product 77 4),22528237454500),((.product 70 9),1716721704400),((.product 59 56),6091207062800),((.product 77 70),1175192649200),((.product 81 80),6803685019400),((.product 93 7),2440152466700),((.product 94 80),12346085024600),((.product 64 4),36279552629100),((.product 83 83),4328404062600),((.product 82 62),14649054740900),((.product 22 4),1649760739780),((.product 43 4),2547797565600),((.product 82 17),3768648112500),((.product 82 25),2478453012180),((.product 59 54),10549704898600),((.product 88 59),8320455980700),((.product 89 67),1064165549250),((.product 87 70),9054150375650),((.product 70 61),724842876900),((.product 91 67),5305559160750),((.product 61 57),500609045600),((.product 70 18),3965004491140),((.product 70 15),425666219700),((.product 74 55),3209524022800),((.product 71 55),4587648168600),((.product 61 55),1318618871200),((.product 86 55),2994517175700),((.product 55 18),1197806870280),((.product 55 26),1559434438280),((.product 93 92),824501548700),((.product 69 68),117823161400),((.product 84 69),10131605298300),((.product 84 54),969874524600),((.product 88 69),528684743900),((.product 91 66),366118894300),((.product 84 62),2352710938650),((.product 91 90),641962324000),((.product 61 61),5899509960200),((.product 84 50),2352710938650),((.product 91 84),3680709742625),((.product 93 27),151583550740),((.product 93 21),115529352620),((.product 94 47),584941756540),((.product 94 41),680682390140),((.product 91 26),713592846340),((.product 43 19),399204354440),((.product 43 21),778638485160),((.product 47 31),437159976960),((.product 43 23),443764448848)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5919,5,35054704600,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5919,6,15590463000,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,217825205400,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,46119767800,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,9,123506989400,⟨2,[(95,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,4,68354545800,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 47 33),1243141036),((.product 94 28),1164834170),((.product 94 20),256014870),((.product 94 47),3238658410),((.product 91 21),1715605480),((.product 69 43),11635884620),((.product 84 35),359108260),((.product 94 0),13160100900),((.product 93 69),9533787300),((.product 55 42),503902440),((.product 55 41),6522638390),((.product 55 47),4072522670),((.product 84 1),4886308500),((.product 67 43),7066713850),((.product 95 58),26615323700),((.product 95 70),9950468975),((.product 69 2),19675567000),((.product 70 0),2913463450),((.product 92 57),9533787300),((.product 55 2),34524711750),((.product 66 3),10185551000),((.product 85 59),4441011800),((.product 82 48),5883437480),((.product 82 47),2229777640),((.product 82 34),7408425250),((.product 82 27),8786926120),((.product 82 35),4529835480),((.product 67 4),21889845800),((.product 84 60),1795541300),((.product 94 60),6286990650),((.product 79 69),2519512200),((.product 79 70),37535824250),((.product 59 5),30469110400),((.product 59 6),2912500200),((.product 80 69),4582073500),((.product 95 56),14208490400),((.product 69 8),44131150700),((.product 55 8),29113407100),((.product 70 8),8626357900),((.product 82 8),81301537400),((.product 69 11),15701485900),((.product 43 12),595809190),((.product 95 10),3540809650),((.product 77 77),15244535000),((.product 83 77),15244535000),((.product 82 77),42117445600),((.product 82 56),3487654400),((.product 77 59),19675567000),((.product 84 77),9560551700),((.product 84 56),3747309500),((.product 78 78),5039024400),((.product 82 52),13959218200),((.product 88 82),8637577100),((.product 59 54),8882023600),((.product 73 69),10185551000),((.product 72 70),34524711750),((.product 70 54),35624304450),((.product 87 70),549796350),((.product 84 70),19147794525),((.product 94 67),7009956800),((.product 91 67),20795712800),((.product 91 55),3571111100),((.product 94 63),10920385550),((.product 55 25),3317789230),((.product 89 69),9533787300),((.product 95 92),6156323750),((.product 91 89),42929600),((.product 86 69),9533787300),((.product 94 90),9909644100),((.product 90 84),8679742425),((.product 94 91),1420416550),((.product 84 84),7693861250),((.product 91 84),1153610725),((.product 92 34),1303527400),((.product 95 40),788993310),((.product 95 42),705805320),((.product 91 26),1403677200),((.product 84 29),574381800),((.product 84 15),1367615340),((.product 43 19),1098255204),((.product 43 21),2666603040)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5919,6,4459464000,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,18333352000,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,8,14493258000,⟨5,[(43,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨8608,11,7308566000,⟨5,[(41,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 33),337181064),((.product 33 23),3536556),((.product 34 30),8652680),((.product 33 21),52558268),((.product 84 42),557433000),((.product 84 43),127847530),((.product 84 48),173423600),((.product 66 43),260226620),((.product 69 44),428235800),((.product 69 24),46528840),((.product 69 45),164046000),((.product 66 27),36117600),((.product 69 35),375154100),((.product 55 44),80169900),((.product 55 41),154842500),((.product 55 38),396222700),((.product 67 43),919845840),((.product 70 45),271554140),((.product 70 48),602998540),((.product 67 22),85667200),((.product 70 35),381533040),((.product 67 1),966691500),((.product 55 2),33580000),((.product 70 2),146461500),((.product 59 28),179617300),((.product 59 43),1154260120),((.product 59 40),154842500),((.product 59 36),229166900),((.product 59 35),24774800),((.product 55 3),821100500),((.product 82 41),698827120),((.product 82 47),250790640),((.product 82 16),47775120),((.product 63 4),545622500),((.product 82 2),6030283800),((.product 95 79),1052929000),((.product 64 55),92035000),((.product 78 59),2105858000),((.product 26 7),158674100),((.product 82 8),5065990600),((.product 78 77),1362614000),((.product 70 9),143766300),((.product 94 12),449532300),((.product 62 12),884698000),((.product 89 12),791029900),((.product 67 12),927285700),((.product 60 12),2353059500),((.product 83 77),867118000),((.product 56 55),821100500),((.product 83 83),867118000),((.product 82 58),1009875300),((.product 82 74),1992706200),((.product 23 4),594595200),((.product 47 4),805181000),((.product 28 4),733218700),((.product 82 29),621830040),((.product 59 18),74324400),((.product 70 58),1479329200),((.product 95 67),52222400),((.product 70 18),216948000),((.product 67 25),423381240),((.product 62 55),1067978000),((.product 84 63),990992000),((.product 55 29),353389100),((.product 89 66),116322100),((.product 69 53),254740300),((.product 69 50),435328300),((.product 94 90),521675000),((.product 94 91),316740275),((.product 91 61),41921200),((.product 84 84),221569000),((.product 95 84),1555480275),((.product 69 30),119813940),((.product 69 26),415690920),((.product 84 33),225185380),((.product 84 30),73151340),((.product 84 25),267510150),((.product 23 19),17979140),((.product 47 19),88196544),((.product 43 19),145855676),((.product 47 21),96090532),((.product 31 23),30065000),((.product 47 43),93196240),((.product 69 49),135317580)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14752 (.normal d0) (.cut 10657 (.normal d1) (.cut 10673 (.normal d2) (.cut 10672 (.normal d3) (.cut 10656 (.normal d4) (.normal d5))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 14752))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 61 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 61 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 14752))).push (cutRow 10657))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 14752))).push (flip (cutRow 10657))).push (cutRow 10673))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 14752))).push (flip (cutRow 10657))).push (flip (cutRow 10673))).push (cutRow 10672))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 70 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 70 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 14752))).push (flip (cutRow 10657))).push (flip (cutRow 10673))).push (flip (cutRow 10672))).push (cutRow 10656))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 61 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 61 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((base.push (flip (cutRow 14752))).push (flip (cutRow 10657))).push (flip (cutRow 10673))).push (flip (cutRow 10672))).push (flip (cutRow 10656)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 57 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 57 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C031

namespace H14ResourceAB447
open H14Moment H14Packet H14Detailed
private def base:Rows:=(((((#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416)]).push (H14Detailed.cutRow 5919)).push (H14Packet.flip (H14Detailed.cutRow 11169))).push (H14Packet.flip (H14Detailed.cutRow 15264))).push (H14Packet.flip (H14Detailed.cutRow 11184))).push (H14Packet.flip (H14Detailed.cutRow 11168))
set_option maxRecDepth 16384 in
private def tree:Chart:=(Chart.cut 14770 (Chart.cut 13226 H14Root10400.C018.tree (Chart.cut 11460 H14Root10400.C019.tree H14Root10400.C020.tree)) (Chart.cut 14768 (Chart.cut 14556 (Chart.cut 9146 H14Root10400.C021.tree (Chart.cut 9138 (Chart.cut 10913 H14Root10400.C022.tree (Chart.cut 14515 H14Root10400.C023.tree (Chart.cut 14499 H14Root10400.C024.tree (Chart.cut 10403 H14Root10400.C025.tree (Chart.cut 10419 H14Root10400.C026.tree (Chart.cut 1970 H14Root10400.C027.tree H14Root10400.C028.tree)))))) H14Root10400.C029.tree)) H14Root10400.C030.tree) H14Root10400.C031.tree))
set_option maxRecDepth 16384 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C018.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C019.checked,H14Root10400.C020.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C021.checked,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C022.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C023.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C024.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C025.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C026.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C027.checked,H14Root10400.C028.checked⟩)⟩)⟩)⟩)⟩)⟩),H14Root10400.C029.checked⟩)⟩),H14Root10400.C030.checked⟩),H14Root10400.C031.checked⟩)⟩)
end H14ResourceAB447

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:H14ResourceAB447.base=(((((baseOf 10400).push (H14Detailed.cutRow 5919)).push (H14Packet.flip (H14Detailed.cutRow 11169))).push (H14Packet.flip (H14Detailed.cutRow 15264))).push (H14Packet.flip (H14Detailed.cutRow 11184))).push (H14Packet.flip (H14Detailed.cutRow 11168)):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:∀w:Wt 14,Region 10400 w→side 5919 true w→side 11169 false w→side 15264 false w→side 11184 false w→side 11168 false w→ErdosPhysicalShrink25.Sol (mat false) w:=by
 intro w h h0 h1 h2 h3 h4
 apply convert
 apply H14Detailed.chartSound H14ResourceAB447.tree H14ResourceAB447.base H14ResourceAB447.checked w h.1.1
 · rw[baseEq];exact pushStrict (pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ true w h0)) _ (massSide ⟨11169,by decide⟩ false w h1)) _ (massSide ⟨15264,by decide⟩ false w h2)) _ (massSide ⟨11184,by decide⟩ false w h3)) _ (massSide ⟨11168,by decide⟩ false w h4)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H4:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H4.Actual.closed
