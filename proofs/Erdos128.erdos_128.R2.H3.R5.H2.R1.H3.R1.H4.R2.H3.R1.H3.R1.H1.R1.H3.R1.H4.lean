import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib
/-
Exact 38-cell subregion of the mask10400 chart from @damred,
all integer coefficients and finite half-mass capacity tests explicitly
replayed; inherited strict profile and original chart queries only.
This is one spectral template chamber, not the unrestricted problem.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4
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

namespace H14Root10400.C073
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(1,16383,-2,2101),(1,16383,-2,14387)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14387,2,129095158,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5663,6,56277564,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,72966043,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,264547080,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14385,7,346229800,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14387,7,7441873,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1868,7,123442482,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 86 15),1499140),((.product 86 30),2011897),((.product 87 43),3330328),((.product 89 20),4421852),((.product 89 34),1427024),((.product 89 22),9979309),((.five 2026489427),394),((.product 84 50),4298378),((.product 85 61),38368928),((.product 87 84),31361385),((.product 86 61),12217940),((.product 89 84),7691733),((.product 84 68),65551470),((.product 85 54),36782099),((.product 85 69),56072244),((.product 84 69),4991789),((.product 62 0),64121539),((.product 90 50),15364251),((.product 90 87),2607595),((.product 84 63),77142546),((.product 50 1),22131746),((.product 87 1),7694163),((.product 86 55),20348455),((.product 63 1),10565835),((.product 70 48),15354857),((.product 70 21),12015544),((.product 84 70),11487189),((.product 82 43),34194169),((.product 82 47),40117160),((.product 86 83),35561849),((.product 64 54),1517646),((.product 78 69),18090019),((.product 64 58),1517646),((.product 80 50),36436415),((.product 85 77),23276681),((.product 77 0),91469246),((.product 70 8),63607420),((.product 77 64),74511943),((.product 69 9),3035293),((.product 87 10),39855549),((.product 30 12),10280803),((.product 61 12),43551956),((.product 69 12),60974864),((.product 52 12),39471708),((.product 61 13),24777384),((.product 86 13),44728416),((.product 34 12),10445986),((.product 47 12),6766078),((.product 43 12),3373999),((.product 82 56),107527408),((.product 77 63),31651991),((.product 77 69),26287581),((.product 68 56),65639185),((.product 89 77),8193156),((.product 87 56),25065332),((.product 77 50),41110821),((.product 82 67),23171522),((.product 89 82),74473786),((.product 86 4),29186190),((.product 87 82),36353333),((.product 82 18),4462871),((.product 82 14),13581923),((.product 70 58),5561463),((.product 70 67),34457343),((.product 68 52),7079110),((.product 89 70),31092855),((.product 70 61),12337771),((.product 70 30),11090330),((.product 72 68),45592443),((.product 89 72),66336776),((.product 63 61),77547236),((.product 88 69),18100421),((.product 69 69),76029590),((.product 69 68),8049386),((.product 69 61),52769852),((.product 87 62),38337902),((.product 62 50),1517646),((.product 87 61),41675225),((.product 85 84),65091792),((.product 41 0),26605282),((.product 86 16),3768251),((.product 86 31),5623541),((.product 86 40),1621660),((.product 86 47),11324631),((.product 86 24),4069691),((.product 86 28),1168456),((.product 89 18),5557457),((.product 43 31),460554),((.product 47 47),1992210)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1992,2,181078112,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14387,2,76538213,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10656,6,197641301,⟨2,[(85,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨5663,8,10702612,⟨2,[(61,2),(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,50833336,⟨2,[(84,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨14512,8,183777248,⟨2,[(90,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14512,6,299429178,⟨2,[(90,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩],[((.product 69 34),1584532),((.product 85 50),19929408),((.product 84 50),22244177),((.product 87 85),63828988),((.product 87 84),41920940),((.product 86 61),95907334),((.product 89 84),18812312),((.product 89 86),2718524),((.product 85 69),63010944),((.product 61 0),47970346),((.product 86 69),4603316),((.product 69 0),96444222),((.product 90 84),67989198),((.product 84 63),62446490),((.product 84 74),43323474),((.product 85 72),52343120),((.product 86 55),26529729),((.product 70 31),4025366),((.product 85 52),44273118),((.product 85 70),13851437),((.product 84 70),106858360),((.product 86 70),14485584),((.product 70 2),32367195),((.product 86 59),27072663),((.product 50 4),30555224),((.product 86 82),3958114),((.product 82 0),168265388),((.product 60 55),15194444),((.product 81 70),23751457),((.product 70 60),50031279),((.product 85 56),89668404),((.product 86 77),1335193),((.product 79 77),27226055),((.product 77 60),220584),((.product 69 10),772044),((.product 63 10),12904164),((.product 82 10),104230327),((.product 87 12),29006423),((.product 90 12),26336358),((.product 52 12),40426358),((.product 56 12),22710564),((.product 82 13),112655775),((.product 86 12),27188997),((.product 85 12),10569165),((.product 84 10),4204622),((.product 77 59),15089017),((.product 70 56),23612537),((.product 67 56),16054684),((.product 77 55),11579786),((.product 77 63),23500080),((.product 66 56),1812234),((.product 89 56),19470562),((.product 86 80),6626432),((.product 86 60),2288559),((.product 86 79),15126168),((.product 82 82),59405723),((.product 82 63),31988285),((.product 90 82),67997204),((.product 82 50),70947162),((.product 59 59),9478751),((.product 59 49),41920),((.product 70 52),51740805),((.product 58 55),2287370),((.product 89 57),25583721),((.product 89 52),3226041),((.product 87 70),46245706),((.product 70 61),180266345),((.product 70 33),2894822),((.product 70 32),22322),((.product 70 25),15763847),((.product 75 55),5045952),((.product 72 55),18292190),((.product 90 55),7116158),((.product 88 63),13516171),((.product 69 63),16599097),((.product 89 55),3386001),((.product 87 55),58640385),((.product 61 55),21103421),((.product 55 50),15331121),((.product 72 61),71517666),((.product 63 61),130898785),((.product 90 69),62253132),((.product 90 61),190559141),((.product 84 0),31221113),((.product 89 61),3840473),((.product 86 85),41172874),((.product 87 61),83983379),((.product 61 50),126088921),((.product 85 84),27241632),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),87315),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),103399)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1870 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 1870))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 1870)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C073

namespace H14Root10400.C074
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(1,16383,-2,2101),(-1,16383,2,14387),(1,16383,-2,15154)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,6,371412929,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,123977526,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1228,0,146306561,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1101,7,9393433,⟨2,[(61,2),(84,1),(86,1),(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1613,7,33392468,⟨2,[(61,2),(84,1),(86,1),(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14898,0,13386692,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14386,0,240891146,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14642,7,61239244,⟨2,[(90,1)]⟩,⟨2,[(61,2),(84,1),(86,1),(88,1)]⟩⟩],[((.product 43 25),18049475),((.product 41 33),2132691),((.product 84 14),21629253),((.product 86 14),834336),((.product 86 25),10549113),((.product 84 33),38782928),((.product 86 33),9689756),((.product 61 37),19321645),((.product 69 43),26200541),((.product 87 84),42578116),((.product 87 86),2517504),((.product 89 61),53948995),((.product 84 68),83490587),((.product 85 69),54458725),((.product 89 69),53163298),((.product 89 88),24452732),((.product 90 54),84035099),((.product 86 75),17946723),((.product 69 1),25180593),((.product 90 72),30191719),((.product 86 52),45315332),((.product 86 57),25063044),((.product 52 1),13225481),((.product 82 44),85989798),((.product 82 43),30869796),((.product 82 47),4316460),((.product 85 82),21361629),((.product 82 4),35021455),((.product 61 5),23602063),((.product 87 79),124166786),((.product 79 54),36538945),((.product 79 72),16589446),((.product 61 6),25332457),((.product 50 7),4226136),((.product 61 7),63766929),((.product 80 61),72896195),((.product 89 77),36390295),((.product 61 9),122388236),((.product 54 9),154128636),((.product 72 9),196744078),((.product 61 10),66051522),((.product 69 10),54590831),((.product 82 10),44915514),((.product 69 12),54410972),((.product 77 12),40796416),((.product 89 12),18043489),((.product 86 12),43281688),((.product 90 11),111142070),((.product 86 11),31040063),((.product 90 10),62626544),((.product 89 10),10450281),((.product 86 10),22324729),((.product 80 9),58435189),((.product 77 77),86863281),((.product 90 8),137953118),((.product 86 8),18990992),((.product 87 77),82300363),((.product 77 14),1870891),((.product 86 79),43136649),((.product 84 79),175906454),((.product 84 5),3018664),((.product 90 4),50584287),((.product 82 68),69968414),((.product 82 33),40929951),((.product 70 58),23363823),((.product 70 51),39403538),((.product 87 70),82141560),((.product 90 89),32864514),((.product 88 61),27139693),((.product 88 50),55394259),((.product 87 69),104623194),((.product 66 61),167343472),((.product 68 50),11771841),((.product 62 50),5819554),((.product 65 50),10545161),((.product 89 89),2875936),((.product 89 84),68564706),((.product 87 87),40334546),((.product 87 61),66638407),((.product 85 84),58205476),((.product 84 19),2364070),((.product 84 21),21536397),((.product 86 22),2815774),((.product 84 43),11017037),((.product 84 24),1015602),((.product 69 18),18234929),((.product 69 26),7178867),((.product 61 17),3932130),((.product 43 21),44370),((.product 43 41),9790914),((.product 25 14),616436),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),124962),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),146770)]⟩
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
end H14Root10400.C074

namespace H14Root10400.C075
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(1,16383,-2,2101),(-1,16383,2,14387),(-1,16383,2,15154),(1,16383,-2,14898)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1996,0,5284216,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14386,0,17028923,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,6,156780296,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1229,8,31650564,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10464,8,352213552,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10929,12,46618650,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10417,12,349412927,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1870,12,1438621,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1358,12,39572251,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 91 25),15129110),((.product 86 61),585654),((.product 86 51),12594304),((.product 89 61),114978606),((.product 84 68),96214238),((.product 86 69),49687820),((.product 91 61),150248098),((.product 93 84),13819456),((.product 93 86),7138919),((.product 84 63),125108052),((.product 85 72),82901753),((.product 85 75),4255311),((.product 91 72),3766197),((.product 91 75),65891299),((.product 70 47),8317422),((.product 86 52),8695356),((.product 85 58),839196),((.product 84 70),99612034),((.product 86 58),8695356),((.product 50 3),719310),((.product 86 59),4343599),((.product 82 46),10762181),((.product 82 42),9797838),((.product 82 41),2488205),((.product 82 47),26501585),((.product 82 22),9068897),((.product 82 36),15103710),((.product 82 38),16072220),((.product 85 82),9866119),((.product 50 4),33577998),((.product 87 4),39380883),((.product 69 4),115933586),((.product 92 82),120065999),((.product 79 50),959081),((.product 61 60),1678391),((.product 87 78),15757558),((.product 79 70),89980997),((.product 87 80),42822083),((.product 77 6),79957887),((.product 61 9),575808570),((.product 69 9),142919216),((.product 90 9),15992037),((.product 72 9),19810019),((.product 75 9),116021632),((.product 70 9),10007191),((.product 69 10),2637472),((.product 70 12),26340975),((.product 89 9),33423024),((.product 86 9),21148920),((.product 84 9),250519038),((.product 77 77),49597907),((.product 77 63),99195813),((.product 77 68),37133967),((.product 77 50),1918161),((.product 89 80),21211321),((.product 89 78),16986529),((.product 86 79),28480600),((.product 83 72),5450108),((.product 89 4),149865754),((.product 87 83),801580),((.product 82 49),9894946),((.product 89 3),1678391),((.product 93 70),25437639),((.product 86 2),4261844),((.product 70 61),130458800),((.product 70 25),8150858),((.product 75 75),22476190),((.product 93 72),24278954),((.product 75 68),8179247),((.product 72 68),111611465),((.product 72 61),48039373),((.product 63 61),125950544),((.product 93 93),10361430),((.product 93 90),4869785),((.product 92 91),9468620),((.product 93 69),108883436),((.product 93 54),15310900),((.product 92 89),36621836),((.product 93 61),58049993),((.product 93 50),18707160),((.product 91 89),3566538),((.product 91 86),37708003),((.product 91 84),108024528),((.product 69 69),49597907),((.product 69 68),37133967),((.product 69 61),71002462),((.product 86 84),28573255),((.product 87 61),18487089),((.product 85 84),74307204),((.product 91 47),3419909),((.product 91 41),626231),((.product 89 47),5985268),((.product 89 41),4032728),((.product 47 43),1065697),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),19981)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1996,0,9363865,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14386,0,49583853,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,6,145119861,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,369064456,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10417,9,142556310,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10417,12,260251610,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5454,9,24060045,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 91 17),4696904),((.product 93 18),3738202),((.product 93 33),631630),((.product 86 61),14723192),((.product 86 51),15712563),((.product 89 61),45301192),((.product 84 68),78720738),((.product 85 54),10680046),((.product 61 0),272825575),((.product 86 69),62323304),((.product 91 50),650382),((.product 91 53),41881491),((.product 94 84),54771798),((.product 93 61),10240307),((.product 94 86),3718146),((.product 93 53),25314354),((.product 91 68),1267986),((.product 93 69),11370407),((.product 91 90),4387474),((.product 93 90),2660787),((.product 84 63),152142836),((.product 86 71),4287594),((.product 85 72),76852917),((.product 93 72),23564569),((.product 70 44),176203),((.product 85 58),2991348),((.product 84 70),105871735),((.product 86 58),2067238),((.product 86 70),5444927),((.product 50 3),1541984),((.product 69 3),3234612),((.product 82 43),1447207),((.product 82 41),38521485),((.product 82 48),31060975),((.product 82 47),6853113),((.product 82 36),14753767),((.product 82 27),16181921),((.product 87 4),73885789),((.product 86 82),20831062),((.product 91 82),15000841),((.product 91 83),1976134),((.product 93 82),15513113),((.product 92 82),63929984),((.product 70 4),79066324),((.product 61 60),129259),((.product 87 79),18682633),((.product 94 79),18245802),((.product 94 78),2736953),((.product 82 60),50926414),((.product 77 6),81095313),((.product 70 10),1188803),((.product 93 10),4180151),((.product 91 9),39276888),((.product 84 9),128188112),((.product 77 77),72124054),((.product 77 63),111201818),((.product 91 8),31361339),((.product 77 69),33388779),((.product 86 8),10046023),((.product 87 77),63516953),((.product 77 50),2377606),((.product 91 80),6934047),((.product 86 79),31123540),((.product 83 70),69577731),((.product 93 4),49504364),((.product 82 62),34589029),((.product 89 4),647818),((.product 82 61),97365341),((.product 82 14),17459729),((.product 89 3),6251907),((.product 70 70),3624714),((.product 70 61),114643989),((.product 72 68),49947469),((.product 72 61),54445930),((.product 63 61),118681816),((.product 93 93),7274883),((.product 94 69),110845884),((.product 92 89),15083695),((.product 93 86),16862498),((.product 94 61),117465255),((.product 91 86),22395251),((.product 91 84),50544615),((.product 69 69),56027101),((.product 69 68),342489),((.product 69 61),146601740),((.product 68 51),96656313),((.product 89 85),14265905),((.product 86 84),27420106),((.product 87 61),23068622),((.product 85 84),61514022),((.product 89 43),17756992),((.product 89 44),1299568),((.product 89 46),10982704),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),24767),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),162595)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1996,0,5787104505,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨2101,1,60516856116,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5663,6,21600440429,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,226832151300,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1229,8,35098286862,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5663,8,49982188542,⟨2,[(82,2),(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,207524531235,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10401,4,206462320671,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10913,4,67115191554,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14497,4,119080928787,⟨2,[(95,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.five 2030395676),267739),((.five 5602835700),852683),((.five 1940763802),170504),((.product 89 61),20442695683),((.product 84 68),61519155413),((.product 61 0),378182583633),((.product 86 69),9025551346),((.product 90 85),25733508209),((.product 91 51),6131999093),((.product 95 89),53258687134),((.product 94 68),26430583892),((.product 95 91),39013569092),((.product 84 63),92953139674),((.product 85 72),1429774280),((.product 67 47),9307008359),((.product 70 44),16079536254),((.product 84 70),57061433337),((.product 50 3),34107322128),((.product 82 42),17173159753),((.product 82 24),4479419670),((.product 82 37),7525070976),((.product 82 22),1051019931),((.product 82 31),3682114058),((.product 82 38),16028188881),((.product 91 82),60605913404),((.product 94 82),77551356369),((.product 82 1),105349914181),((.product 61 60),48748340296),((.product 60 51),25706791023),((.product 79 69),8400531105),((.product 95 64),8925159494),((.product 95 60),29361378283),((.product 82 64),49228709911),((.product 85 77),56358690372),((.product 86 77),26058162505),((.product 89 77),69608795622),((.product 91 77),80091648046),((.product 77 64),41630234140),((.product 50 9),2623141941),((.product 61 9),18366851258),((.product 51 9),102114705787),((.product 54 9),37340911299),((.product 95 9),5275429904),((.product 58 9),6033226465),((.product 70 9),99242203439),((.product 69 12),170568995110),((.product 70 12),11768515820),((.product 91 12),3606010557),((.product 89 12),52770491272),((.product 31 12),465040966),((.product 47 12),9576231239),((.product 43 12),2112906650),((.product 86 10),17053661064),((.product 91 9),11001003919),((.product 86 9),100223452832),((.product 84 9),71778555005),((.product 77 63),26451633796),((.product 87 77),27817448752),((.product 77 50),14343081058),((.product 94 6),6170050844),((.product 94 64),1705042262),((.product 91 79),41555749862),((.product 89 79),81046989864),((.product 84 60),13643576541),((.product 82 59),19121949113),((.product 95 82),5222625229),((.product 87 83),42932899381),((.product 89 3),3410084523),((.product 90 70),27204572687),((.product 70 25),7187408919),((.product 95 71),1332620875),((.product 63 51),15178600343),((.product 63 61),67337025163),((.product 91 91),8411056058),((.product 95 69),93291557369),((.product 94 86),3794650086),((.product 95 87),37999530425),((.product 95 50),35248874640),((.product 94 85),27159639237),((.product 91 86),9772013342),((.product 91 84),68950581301),((.product 69 69),26451633796),((.product 68 51),80397681272),((.product 89 85),30112697950),((.product 51 50),18886621976),((.product 86 84),44731856602),((.product 87 61),22925774798),((.product 61 50),21461187215),((.product 85 84),35222157453),((.product 50 50),34107322128),((.product 85 36),21751028207),((.product 47 34),2918804941),((.product 43 43),9744169896)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5663,6,21433669,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,88860606,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,285750564,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10401,4,603955161,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 86 25),17960604),((.product 84 32),10846639),((.product 91 25),2964185),((.product 94 25),5442425),((.product 95 26),471980),((.product 61 34),9595226),((.product 85 50),25909158),((.product 89 61),123041699),((.product 84 68),117376865),((.product 86 65),7476998),((.product 85 54),1165180),((.product 91 50),4844584),((.product 91 61),205726027),((.product 94 61),14581328),((.product 95 61),214836795),((.product 96 86),653561),((.product 96 89),29659039),((.product 91 65),11829406),((.product 96 91),8804289),((.product 96 94),30712528),((.product 96 95),32780776),((.product 85 58),35297655),((.product 82 44),3392194),((.product 82 45),12619052),((.product 82 31),19213845),((.product 82 36),21732000),((.product 82 38),2313203),((.product 85 82),44673492),((.product 86 82),59087557),((.product 86 83),53585077),((.product 95 82),19100613),((.product 87 79),540706),((.product 79 69),53274669),((.product 78 69),49110347),((.product 90 79),24379939),((.product 85 77),100045104),((.product 86 77),50507101),((.product 89 77),1388723),((.product 94 77),60647513),((.product 77 64),1138575),((.product 87 12),125176291),((.product 69 12),101304326),((.product 72 12),214822359),((.product 70 12),18714085),((.product 89 12),126307126),((.product 86 12),11506869),((.product 95 10),6155152),((.product 86 10),8060159),((.product 77 56),65894405),((.product 82 77),295318369),((.product 77 68),84249228),((.product 87 77),150182250),((.product 91 7),12472661),((.product 95 78),4050414),((.product 89 78),11294802),((.product 83 70),74767503),((.product 83 58),18776993),((.product 83 72),59613085),((.product 86 4),15707459),((.product 82 32),14698353),((.product 82 25),44340779),((.product 82 49),1476291),((.product 94 3),1897625),((.product 91 3),2757196),((.product 89 3),9198734),((.product 96 58),5403483),((.product 61 58),22184),((.product 70 25),23336241),((.product 58 25),4174776),((.product 96 72),36761817),((.product 72 61),21544168),((.product 94 94),2441794),((.product 95 91),1230211),((.product 96 69),94881549),((.product 96 54),63572880),((.product 95 86),4392486),((.product 96 87),105766974),((.product 95 84),79718538),((.product 94 85),3478875),((.product 91 84),65372014),((.product 69 66),44320355),((.product 69 51),8957865),((.product 69 61),145005845),((.product 62 61),3194282),((.product 68 50),16120318),((.product 62 50),1138575),((.product 89 85),2359172),((.product 86 84),67174674),((.product 87 61),29850373),((.product 85 84),84854068),((.product 91 31),170007),((.product 95 48),6228935),((.product 94 47),3065000),((.product 95 41),19244038),((.product 91 47),5395566),((.product 91 41),15061719),((.product 91 44),13883514),((.product 86 21),344347),((.product 86 43),6980594),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),31627),((.square #[9,2,10,3,-5,-4,-6,5,-5,-4,3,-1,-12,-4]),299375)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5663,6,6827079,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,70142922,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1229,8,1505183,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10464,8,345306237,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10401,4,576218579,⟨2,[(97,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 25 22),425752),((.product 86 25),1693331),((.product 84 33),1768590),((.product 91 25),17874046),((.product 96 25),19459864),((.product 87 41),1881479),((.product 61 47),52216055),((.product 85 50),21406201),((.product 86 50),362857),((.product 86 61),66038728),((.product 89 61),33911021),((.product 84 68),173298197),((.product 91 50),4354279),((.product 91 61),6695609),((.product 94 61),73464725),((.product 95 50),725713),((.product 96 61),87303526),((.product 97 86),29130196),((.product 97 89),11642963),((.product 91 90),4784331),((.product 97 96),25434435),((.product 58 47),6579799),((.product 85 58),22373818),((.product 50 3),2902853),((.product 82 45),10770393),((.product 82 41),90228660),((.product 82 48),11211353),((.product 82 31),9802308),((.product 82 35),9304905),((.product 86 83),31473279),((.product 91 82),38416247),((.product 96 82),130835992),((.product 82 2),51941078),((.product 87 78),4658704),((.product 78 69),33201669),((.product 79 72),84789239),((.product 79 70),60769420),((.product 85 77),153429316),((.product 94 77),73078496),((.product 96 77),55585420),((.product 50 9),77952811),((.product 87 9),183612926),((.product 51 9),4474647),((.product 54 9),67741408),((.product 69 9),210322422),((.product 90 9),36182332),((.product 72 9),81615267),((.product 58 9),61987122),((.product 96 12),954178),((.product 94 12),13523273),((.product 86 11),3023805),((.product 96 9),78159657),((.product 94 9),115016185),((.product 86 9),39530916),((.product 77 77),58834184),((.product 77 69),73984177),((.product 77 68),36104521),((.product 77 62),967618),((.product 87 77),213931122),((.product 86 80),15149408),((.product 86 7),12116254),((.product 96 78),55027404),((.product 94 78),7198700),((.product 91 78),22057122),((.product 82 58),52973749),((.product 82 75),140657076),((.product 90 83),23611387),((.product 82 66),29204598),((.product 82 68),88746382),((.product 82 14),4880781),((.product 94 3),4596183),((.product 86 3),2781900),((.product 97 70),53566629),((.product 68 58),4838088),((.product 70 61),190425495),((.product 97 72),107354711),((.product 72 61),48138972),((.product 95 94),582849),((.product 96 91),5730621),((.product 94 91),3800596),((.product 93 91),13501118),((.product 97 69),96977364),((.product 96 86),4295556),((.product 97 87),73883676),((.product 96 84),16171123),((.product 95 84),62622803),((.product 94 85),4172851),((.product 91 84),66350458),((.product 69 69),47384044),((.product 69 51),3709201),((.product 69 50),1935235),((.product 89 86),349417),((.product 86 84),74420657),((.product 87 61),60106228),((.product 85 84),109666826),((.product 84 43),10635729),((.product 84 44),900422),((.product 61 33),34637436),((.product 43 43),4597212),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),80635)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨10656,6,200344432,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,239655568,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10401,4,300688863,⟨2,[(98,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10401,9,259311137,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 43 25),5522388),((.product 47 25),1426406),((.product 61 28),19694604),((.product 61 34),21354765),((.product 61 19),3216992),((.product 85 50),30000000),((.product 85 61),42634902),((.product 84 61),61182549),((.product 86 61),23386912),((.product 85 62),30000000),((.product 84 68),95000000),((.product 90 85),7672216),((.product 94 50),10000000),((.product 93 61),54075775),((.product 94 87),2413892),((.product 96 61),58226177),((.product 98 86),15000000),((.product 94 62),10000000),((.product 98 91),2586108),((.product 96 90),12413892),((.product 98 97),45172216),((.product 82 41),26316877),((.product 82 31),303100),((.product 82 21),22247991),((.product 82 19),16110218),((.product 94 82),58794489),((.product 79 69),80000000),((.product 90 79),140172216),((.product 79 70),40000000),((.product 82 64),109586682),((.product 82 78),37933410),((.product 85 77),150000000),((.product 86 77),10000000),((.product 89 77),15344432),((.product 94 77),14655568),((.product 97 77),35344432),((.product 96 77),64655568),((.product 91 12),70172216),((.product 96 9),30000000),((.product 77 56),40000000),((.product 77 69),40000000),((.product 77 68),80000000),((.product 87 77),104483352),((.product 97 80),20000000),((.product 86 80),10000000),((.product 86 7),30000000),((.product 96 79),30000000),((.product 97 81),20000000),((.product 91 79),104827784),((.product 91 81),55344432),((.product 86 78),20000000),((.product 84 79),14827784),((.product 88 82),18691160),((.product 82 32),330654),((.product 82 26),7889782),((.product 82 14),29807118),((.product 98 70),40000000),((.product 98 69),80000000),((.product 98 54),30344432),((.product 96 84),35086108),((.product 97 84),32500000),((.product 91 84),24827784),((.product 69 69),40000000),((.product 86 84),32500000),((.product 85 84),164827784),((.product 61 33),9862227),((.product 61 18),12275545),((.product 61 14),19694604),((.product 43 43),14610792),((.product 25 25),2440413)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨1996,0,52631579,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10656,6,552239099,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5663,8,52631579,⟨2,[(82,2),(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,316181954,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14898,8,26315789,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 25),28538404),((.product 43 33),50408964),((.product 84 32),26355037),((.product 84 30),6439944),((.product 85 18),28648756),((.product 85 33),1254301),((.product 95 25),9869239),((.product 98 25),18613041),((.product 98 17),4785640),((.product 97 33),5920235),((.product 98 33),9117312),((.product 61 42),3539516),((.product 61 45),10476602),((.product 61 48),42343368),((.product 69 48),16145322),((.product 61 38),6865131),((.product 85 51),25569260),((.product 85 53),48790998),((.product 90 85),66437883),((.product 98 68),50243992),((.product 91 55),15511140),((.product 91 70),15740087),((.product 61 3),34325654),((.product 25 4),45932598),((.product 30 4),10526316),((.product 82 44),36242919),((.product 82 45),8172744),((.product 82 20),35765402),((.product 82 38),10526316),((.product 85 82),214716041),((.product 97 82),38279891),((.product 79 69),113881366),((.product 85 77),203448592),((.product 68 8),8771930),((.product 69 8),106777477),((.product 91 9),15511140),((.product 87 77),105459398),((.product 98 81),25316601),((.product 84 79),127192982),((.product 97 4),26315789),((.product 88 82),48245614),((.product 90 83),184014286),((.product 86 4),26315789),((.product 82 15),9927130),((.product 91 3),228947),((.product 87 70),48245614),((.product 75 69),47009302),((.product 96 91),3170912),((.product 98 84),42068141),((.product 97 84),9520913),((.product 98 85),32268813),((.product 93 85),25942525),((.product 91 86),7870043),((.product 87 69),28086856),((.product 86 84),29257755),((.product 87 61),87089695),((.product 85 84),165225120),((.product 98 27),10048798),((.product 98 36),5263158),((.product 91 35),45789),((.product 84 27),10265971),((.product 98 16),5063320),((.product 97 48),5263158),((.product 97 41),5263158),((.product 98 43),35265644),((.product 98 24),5063320),((.product 92 43),7656959),((.product 91 48),35742507),((.product 91 41),6018355),((.product 91 44),7032916),((.product 91 46),751926),((.product 69 18),20117875),((.product 61 18),31866766),((.product 61 30),6815417),((.product 69 15),9401860),((.product 66 25),36720436),((.product 69 49),19974620)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨10656,6,245508982,⟨2,[(85,1)]⟩,⟨2,[(61,2),(92,1)]⟩⟩,⟨5663,8,56199237,⟨2,[(61,2),(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,288137721,⟨2,[(84,1)]⟩,⟨2,[(61,2),(92,1)]⟩⟩,⟨14513,1,245508982,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1868,1,63510081,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1996,1,101134997,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 91 25),505511),((.product 91 18),4331),((.product 61 24),10505720),((.product 61 39),17311630),((.product 61 36),16783754),((.product 61 38),10826966),((.product 61 27),21343704),((.product 84 61),11190417),((.product 89 61),24364204),((.product 84 68),15858442),((.product 85 54),25239459),((.product 85 69),46642409),((.product 92 85),17548068),((.product 84 63),187851110),((.product 85 72),105172285),((.product 85 75),38896575),((.product 89 55),32646736),((.product 70 44),1373981),((.product 84 70),25862836),((.product 86 70),48506527),((.product 89 70),63425426),((.product 91 52),4285301),((.product 91 70),82316650),((.product 14 4),8987152),((.product 82 45),8064073),((.product 82 48),23540478),((.product 82 34),3680732),((.product 82 39),2236255),((.product 82 38),14123747),((.product 82 27),9234392),((.product 84 82),61708043),((.product 86 83),686990),((.product 82 0),89061412),((.product 92 4),12682116),((.product 79 51),32908551),((.product 79 69),44935760),((.product 85 77),8491898),((.product 89 77),8233579),((.product 55 9),20357711),((.product 75 9),4393573),((.product 70 9),119980949),((.product 77 9),126122455),((.product 61 10),58281433),((.product 92 12),52673128),((.product 55 12),19507362),((.product 77 12),31365261),((.product 91 10),10157201),((.product 86 9),24664667),((.product 84 9),44935760),((.product 77 77),44935760),((.product 77 55),12637458),((.product 77 63),69600427),((.product 80 0),49786100),((.product 89 80),54827649),((.product 86 79),25902832),((.product 83 75),9007616),((.product 83 72),11263477),((.product 89 4),6477732),((.product 84 4),22526954),((.product 82 50),30516262),((.product 36 4),6547848),((.product 43 4),6873805),((.product 82 17),3383386),((.product 82 15),15915382),((.product 91 3),14442502),((.product 69 59),24664667),((.product 70 70),27412628),((.product 70 58),44935760),((.product 92 70),70126021),((.product 70 51),58947199),((.product 70 50),44935760),((.product 67 61),173936349),((.product 75 75),20271093),((.product 63 55),32908551),((.product 92 55),49101011),((.product 87 55),16767252),((.product 88 61),214458),((.product 91 86),11255594),((.product 61 54),26124161),((.product 62 61),59887662),((.product 89 85),36946821),((.product 86 86),6166167),((.product 85 84),99762703),((.product 91 39),4506569),((.product 91 41),5619531),((.product 91 45),3664857),((.product 84 34),35302178),((.product 84 48),2466467)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1870 (.cut 10929 (.normal d0) (.cut 10417 (.normal d1) (.cut 15009 (.normal d2) (.cut 14497 (.normal d3) (.cut 10913 (.normal d4) (.cut 10401 (.normal d5) (.normal d6))))))) (.normal d7))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1870)).push (cutRow 10929))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (cutRow 15009))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 15009))).push (cutRow 14497))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 15009))).push (flip (cutRow 14497))).push (cutRow 10913))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 15009))).push (flip (cutRow 14497))).push (flip (cutRow 10913))).push (cutRow 10401))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 15009))).push (flip (cutRow 14497))).push (flip (cutRow 10913))).push (flip (cutRow 10401)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 53 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 53 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=(base.push (flip (cutRow 1870)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 53 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 53 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩)⟩)⟩)⟩)⟩)⟩),p7⟩)
end H14Root10400.C075

namespace H14Root10400.C076
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(1,16383,-2,2101),(-1,16383,2,14387),(-1,16383,2,15154),(-1,16383,2,14898)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,6,99760826,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,385259315,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10417,12,402567976,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14385,1,112411883,⟨2,[(82,2),(93,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 89 25),11039778),((.product 92 17),314703),((.product 86 61),27977090),((.product 86 51),7301108),((.product 89 61),72932402),((.product 84 68),81209089),((.product 86 66),125881),((.product 92 61),224996853),((.product 93 84),32618958),((.product 93 86),12068857),((.product 92 91),1353223),((.product 84 63),169971047),((.product 85 72),49754532),((.product 85 75),21053625),((.product 92 75),7909533),((.product 70 43),9281638),((.product 70 47),24643337),((.product 84 70),72539023),((.product 94 70),50132175),((.product 82 45),2752602),((.product 82 47),8220040),((.product 85 82),36117405),((.product 87 4),33505371),((.product 86 82),70682276),((.product 82 0),73514602),((.product 94 82),90046996),((.product 82 3),115286170),((.product 87 78),14602216),((.product 93 79),3839376),((.product 79 70),127517623),((.product 61 6),4940836),((.product 87 80),19238839),((.product 82 80),65395267),((.product 77 0),115873615),((.product 77 6),18063948),((.product 61 13),112411883),((.product 86 13),63381168),((.product 77 77),63507049),((.product 77 63),127014099),((.product 87 77),43292632),((.product 89 81),7301108),((.product 86 79),35404079),((.product 82 63),40177073),((.product 89 4),78172205),((.product 82 50),115286170),((.product 93 70),3209970),((.product 70 61),91358258),((.product 75 75),7301108),((.product 75 68),20801863),((.product 72 68),50509819),((.product 72 61),29204431),((.product 63 61),141616314),((.product 93 93),6655967),((.product 93 69),72539023),((.product 91 68),24751385),((.product 94 89),11077543),((.product 93 51),14602216),((.product 93 61),52366566),((.product 92 89),10872986),((.product 92 86),21179507),((.product 92 84),95716893),((.product 69 69),63507049),((.product 68 54),49502769),((.product 86 0),14979859),((.product 68 51),77511329),((.product 86 84),32618958),((.product 87 61),20675982),((.product 85 84),47661757),((.product 92 19),226586),((.product 92 39),11969201),((.product 92 47),16725411),((.product 89 45),11241188),((.product 43 34),4556898)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,6,291795540,⟨2,[(85,1)]⟩,⟨2,[(61,2),(94,1)]⟩⟩,⟨5663,8,92652884,⟨2,[(61,2),(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,278338488,⟨2,[(84,1)]⟩,⟨2,[(61,2),(94,1)]⟩⟩,⟨14513,1,237641760,⟨2,[(94,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1996,1,99571328,⟨2,[(89,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 84 32),1359271),((.product 61 31),28852322),((.product 61 39),8814761),((.product 61 19),1955252),((.product 61 36),16353453),((.product 85 51),14908568),((.product 89 61),85171469),((.product 85 69),48117098),((.product 93 84),4496988),((.product 84 63),247947076),((.product 86 63),17024798),((.product 85 72),128859406),((.product 85 55),48356757),((.product 86 75),12276846),((.product 92 75),8817624),((.product 84 70),73661078),((.product 86 70),61716588),((.product 92 70),11930924),((.product 14 4),1383689),((.product 15 4),2648000),((.product 30 4),667426),((.product 82 42),12287699),((.product 82 40),12287699),((.product 82 31),20410766),((.product 82 19),8049813),((.product 82 27),19914266),((.product 85 82),14237072),((.product 84 82),42636605),((.product 86 83),8980411),((.product 82 0),243624179),((.product 64 61),14060720),((.product 79 69),33995333),((.product 94 79),15844593),((.product 78 70),12439633),((.product 80 61),18782294),((.product 94 7),35012752),((.product 77 0),104075099),((.product 92 77),3459222),((.product 67 10),6918444),((.product 69 12),5670411),((.product 94 12),28765804),((.product 70 12),9143198),((.product 77 12),19968528),((.product 77 77),54506484),((.product 77 70),14637256),((.product 77 55),2857815),((.product 56 55),9776258),((.product 77 63),68044929),((.product 89 79),1153074),((.product 82 75),66050790),((.product 83 72),20266971),((.product 89 4),28135005),((.product 83 61),51182918),((.product 36 4),9989690),((.product 47 4),11834608),((.product 43 4),48168647),((.product 82 17),7382386),((.product 82 14),6242878),((.product 70 58),6918444),((.product 70 67),57558739),((.product 72 70),99571328),((.product 94 67),39007814),((.product 87 70),40106625),((.product 70 61),41892006),((.product 75 55),9776258),((.product 75 63),40968040),((.product 94 63),34818312),((.product 88 55),1428907),((.product 91 55),16093295),((.product 63 53),2857815),((.product 87 55),43468627),((.product 74 61),35059478),((.product 63 61),197669283),((.product 91 91),5602583),((.product 92 92),88176),((.product 92 86),4585165),((.product 69 69),13538445),((.product 65 61),33955390),((.product 89 85),73613598),((.product 86 86),6226599),((.product 85 84),85096858),((.product 84 34),29686907),((.product 84 48),5960714),((.product 61 26),4199752),((.product 61 15),7516686),((.product 43 43),1367410)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1996,0,25552542,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨2101,1,57357053,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10656,6,167441062,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,257802580,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10416,0,185930426,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14512,0,305916337,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 94 25),7285071),((.product 94 17),2555254),((.product 87 43),2410457),((.product 87 47),3323291),((.product 85 50),5256988),((.product 94 61),48203775),((.product 86 50),3766073),((.product 85 51),115316693),((.product 86 51),308276),((.product 84 68),81629627),((.product 86 68),3078143),((.product 85 54),38227588),((.product 89 68),18419135),((.product 91 85),10097165),((.product 92 87),6388135),((.product 92 51),10297190),((.product 93 68),22125097),((.product 93 69),40495165),((.product 84 63),162319264),((.product 86 63),6844216),((.product 92 72),630120),((.product 93 63),27785450),((.product 93 75),4074349),((.product 70 44),7746510),((.product 85 58),5256988),((.product 84 70),18684702),((.product 50 4),19263145),((.product 69 4),28792305),((.product 70 4),38732549),((.product 78 50),3876525),((.product 64 61),4157887),((.product 61 60),78225250),((.product 79 51),16968567),((.product 79 54),44250193),((.product 79 58),44250193),((.product 50 7),6289397),((.product 86 77),429599),((.product 89 77),6423361),((.product 93 77),22038492),((.product 77 60),3876525),((.product 91 12),9631573),((.product 82 12),116744242),((.product 84 12),7249177),((.product 77 77),54170227),((.product 77 56),3876525),((.product 77 63),62654139),((.product 77 69),3428187),((.product 87 77),33293694),((.product 61 56),103777792),((.product 77 49),1318619),((.product 94 80),134120826),((.product 89 79),947140),((.product 86 79),54063),((.product 84 79),47049733),((.product 82 82),7607224),((.product 82 67),11829131),((.product 82 63),57357053),((.product 82 62),31804511),((.product 89 4),11557429),((.product 94 4),98368336),((.product 82 61),6970661),((.product 83 50),40373668),((.product 82 50),10693988),((.product 82 49),10497525),((.product 86 3),3766073),((.product 70 61),55482959),((.product 70 25),4082621),((.product 91 63),4713213),((.product 63 54),9426427),((.product 63 61),103342886),((.product 93 93),4815786),((.product 91 69),23969147),((.product 93 85),21450809),((.product 92 89),3426480),((.product 69 69),11912100),((.product 69 53),47938295),((.product 69 51),1876791),((.product 69 61),43549634),((.product 66 61),4934760),((.product 68 51),35560541),((.product 89 85),34614446),((.product 61 51),38081020),((.product 87 61),61416201),((.product 94 84),13367083),((.product 61 50),82383136),((.product 94 48),16544848)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1996,0,78053849787,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14386,0,94067076051,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨2101,1,32300425130,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5663,6,5380255078,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,116121870572,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5663,8,72673594709,⟨2,[(82,2),(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,282376003779,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14384,7,319026924894,⟨5,[(47,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 92 18),5353802551),((.product 92 33),283656117),((.product 69 37),7805384979),((.product 69 27),1464808692),((.five 5602888828),1940246),((.five 2026489426),121634),((.product 84 68),109186348607),((.product 85 54),41613131790),((.product 85 69),25684931507),((.product 84 69),6085262163),((.product 89 69),16337978271),((.product 91 85),6555266887),((.product 93 50),19513462447),((.product 92 91),13384506377),((.product 84 63),79513462447),((.product 85 72),36107699575),((.product 86 72),18096362778),((.product 86 75),9681152574),((.product 92 72),74135569202),((.product 70 31),1946150213),((.product 86 70),17012281530),((.product 70 0),4029286726),((.product 82 20),12477090222),((.product 82 47),30125649504),((.product 83 48),1398205007),((.product 86 82),57113840340),((.product 86 83),8672649976),((.product 94 79),2919225319),((.product 79 67),4874822863),((.product 79 70),222012282),((.product 82 64),44463863958),((.product 83 79),27255550307),((.product 85 77),4192253188),((.product 86 77),8859234766),((.product 68 8),37725555031),((.product 70 8),63457723193),((.product 77 64),80000000000),((.product 56 6),25914029287),((.product 87 10),24446150213),((.product 77 69),7324043458),((.product 87 77),16322626358),((.product 77 50),80000000000),((.product 93 64),19513462447),((.product 84 79),35356636750),((.product 79 31),2494095418),((.product 82 72),5432215399),((.product 82 68),60564478035),((.product 82 62),41728861597),((.product 87 82),3445914029),((.product 82 50),30614076523),((.product 82 14),26726499764),((.product 70 70),13077468115),((.product 70 67),11216343883),((.product 70 66),5377893245),((.product 94 70),10566839868),((.product 70 61),21785545583),((.product 91 63),21459612659),((.product 63 54),42919225319),((.product 72 68),39111950874),((.product 94 63),40000000000),((.product 93 92),9590222012),((.product 88 69),1981577704),((.product 93 86),4916154936),((.product 93 85),20729806330),((.product 92 86),9794520548),((.product 69 62),39026924894),((.product 69 65),12564950402),((.product 87 54),6692253188),((.product 68 51),46726499764),((.product 87 62),36576523382),((.product 89 85),20956542277),((.product 87 53),54322154),((.product 87 51),4206424185),((.product 86 84),17831837506),((.product 94 87),22047709022),((.product 87 50),12130373170),((.product 85 84),43820264525),((.product 92 47),9107699575),((.product 92 43),2489135569)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,6,212728913,⟨2,[(85,1)]⟩,⟨2,[(61,2),(93,1)]⟩⟩,⟨5663,8,59637758,⟨2,[(61,2),(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,367654715,⟨2,[(84,1)]⟩,⟨2,[(61,2),(93,1)]⟩⟩,⟨14513,1,213161691,⟨2,[(94,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1996,1,60151384,⟨2,[(89,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1868,1,86665539,⟨2,[(89,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 84 33),4554591),((.product 61 20),16197423),((.product 61 22),13206851),((.product 61 36),8169259),((.product 61 35),5146028),((.product 84 61),21179180),((.product 85 51),21171702),((.product 84 68),15454701),((.product 92 85),79663397),((.product 84 63),81619067),((.product 85 72),149721005),((.product 86 75),11522644),((.product 84 70),149286111),((.product 86 70),6756945),((.product 69 3),114139),((.product 55 3),171209),((.product 82 42),8504417),((.product 82 43),13155572),((.product 82 48),14062456),((.product 82 37),10389409),((.product 82 34),7046026),((.product 82 19),13109273),((.product 86 82),20081768),((.product 82 3),8969102),((.product 82 4),39311069),((.product 79 50),28535),((.product 60 50),85604),((.product 92 79),11172467),((.product 55 6),138554893),((.product 69 7),627766),((.product 77 0),98270625),((.product 70 8),145432986),((.product 51 9),11543419),((.product 55 9),192610),((.product 83 9),627766),((.product 70 10),85604),((.product 50 12),970183),((.product 51 12),4704658),((.product 92 12),32896547),((.product 94 12),63638051),((.product 55 12),6664082),((.product 75 12),34965827),((.product 84 10),99872),((.product 77 58),114139),((.product 77 75),36977689),((.product 77 55),7298981),((.product 92 77),23707596),((.product 77 61),69578116),((.product 80 0),108017603),((.product 79 79),11242678),((.product 86 79),23898954),((.product 82 59),59067761),((.product 83 70),46941865),((.product 82 52),16945161),((.product 82 72),25929824),((.product 83 51),53877152),((.product 43 4),22623273),((.product 82 25),11287606),((.product 89 3),242546),((.product 73 61),40304113),((.product 70 70),7135032),((.product 72 70),59937373),((.product 94 70),3686411),((.product 92 70),23407981),((.product 67 61),77093611),((.product 75 63),37205968),((.product 63 55),798974),((.product 94 75),20484409),((.product 94 55),324583),((.product 94 63),3194185),((.product 92 63),24064281),((.product 69 55),6557077),((.product 65 55),670568),((.product 55 51),4850802),((.product 87 75),1129582),((.product 87 55),3431913),((.product 75 50),513626),((.product 63 61),75966486),((.product 75 49),2247935),((.product 94 92),13463969),((.product 92 91),1860414),((.product 92 92),1005510),((.product 92 87),1791182),((.product 91 61),15444658),((.product 92 50),171209),((.product 86 86),1589365),((.product 85 84),100013506),((.product 84 27),22489680),((.product 84 47),493163),((.product 84 44),5812041),((.product 61 17),3144488),((.product 61 15),3056649),((.product 61 25),9867850),((.product 47 43),11086717),((.square #[-4,-8,6,9,-6,-2,-8,0,-5,12,3,2,7,5]),2378)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1997,1,2636026,⟨2,[(92,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨2101,1,3341886,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10656,6,91233742,⟨2,[(85,1)]⟩,⟨2,[(61,2),(93,1)]⟩⟩,⟨10464,8,415137535,⟨2,[(84,1)]⟩,⟨2,[(61,2),(93,1)]⟩⟩,⟨14512,0,487650810,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 93 17),490676),((.product 84 50),595166),((.product 93 61),149474630),((.product 86 50),2447991),((.product 85 51),20929540),((.product 84 68),120577851),((.product 84 69),51833557),((.product 86 69),1781662),((.product 92 85),97354256),((.product 94 68),14510012),((.product 94 69),634758),((.product 84 63),184041011),((.product 86 63),1506405),((.product 85 72),134061560),((.product 85 55),2070424),((.product 85 75),32030284),((.product 94 63),19304511),((.product 84 70),40949456),((.product 86 70),3145898),((.product 51 3),2120599),((.product 92 3),7437494),((.product 72 3),10080507),((.product 55 3),782408),((.product 93 82),130522388),((.product 93 83),28767830),((.product 86 83),200854),((.product 69 4),14080359),((.product 70 4),33295849),((.product 82 3),11300331),((.product 61 60),34227282),((.product 79 51),29282391),((.product 79 69),13678671),((.product 79 72),11987258),((.product 75 64),1552542),((.product 79 70),39774014),((.product 78 70),4098217),((.product 82 60),8092792),((.product 83 79),23640044),((.product 69 9),393704),((.product 55 9),2880284),((.product 50 10),235993),((.product 70 10),1345466),((.product 55 12),966761),((.product 70 12),23570958),((.product 93 10),2823853),((.product 77 77),22290952),((.product 77 56),4235748),((.product 82 77),10279749),((.product 77 75),14623952),((.product 77 63),26664412),((.product 92 77),7036813),((.product 77 69),11089981),((.product 77 68),1395756),((.product 61 56),46660273),((.product 77 50),6139035),((.product 93 80),89555868),((.product 86 60),1626995),((.product 86 79),17137770),((.product 84 79),29520738),((.product 82 75),8685847),((.product 82 72),20204707),((.product 87 82),23389275),((.product 93 4),137084725),((.product 82 50),15226828),((.product 82 49),14931039),((.product 94 3),535830),((.product 63 58),1156113),((.product 70 61),19026151),((.product 70 50),605002),((.product 58 50),1450693),((.product 75 63),26482443),((.product 91 75),184353),((.product 92 75),452133),((.product 92 63),23791812),((.product 75 68),4375626),((.product 72 68),33824657),((.product 63 51),39890992),((.product 75 61),128031906),((.product 72 61),100367169),((.product 72 50),13185590),((.product 63 61),112592895),((.product 92 68),23594104),((.product 94 85),6829383),((.product 92 61),125464932),((.product 92 50),5008094),((.product 69 61),35436588),((.product 68 51),29051159),((.product 62 61),46571892),((.product 87 51),3784865),((.product 53 50),1025348),((.product 51 50),995350),((.product 93 86),12585288),((.product 87 61),6755447),((.product 93 84),44688001),((.product 61 50),86303840),((.product 93 39),705225),((.product 93 41),15083553),((.product 92 49),1578796),((.square #[-4,3,1,-5,2,-2,-2,11,-6,-2,0,-12,7,0]),48588),((.square #[9,2,10,3,-5,-4,-6,5,-5,-4,3,-1,-12,-4]),54815)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨1997,1,16134453784,⟨2,[(92,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,1,70252100842,⟨5,[(47,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5663,6,16134453787,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,112268907557,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,468907563027,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14384,7,266554621849,⟨5,[(47,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1871,7,49747899157,⟨2,[(93,1)]⟩,⟨5,[(47,1)]⟩⟩],[((.product 43 33),8864750110),((.product 48 33),2554621849),((.product 47 33),493233083),((.product 85 15),3025210084),((.product 69 39),1613445378),((.product 69 27),806722689),((.five 5602888828),1579832),((.product 93 85),52773109242),((.product 85 51),2016806723),((.product 85 53),6386554620),((.product 84 68),166890756302),((.product 86 69),4033613445),((.product 92 85),53109243699),((.product 84 63),164201680673),((.product 86 71),2016806723),((.product 75 0),8067226893),((.product 70 44),14386554621),((.product 70 43),31762936754),((.product 70 47),10724458204),((.product 86 70),4033613446),((.product 70 0),5378151265),((.product 82 41),11442724458),((.product 83 44),12504201681),((.product 82 22),1970809376),((.product 82 36),4840336135),((.product 83 36),3226890756),((.product 82 38),20670499779),((.product 82 27),3223352499),((.product 82 35),3425033171),((.product 86 83),8067226892),((.product 82 2),15745245463),((.product 93 64),9243697481),((.product 64 51),4033613445),((.product 92 64),19327731091),((.product 72 64),38655462184),((.product 82 64),49146395407),((.product 92 6),25546218484),((.product 72 6),100840336123),((.product 85 77),30588235294),((.product 77 64),5378151261),((.product 56 6),53109243701),((.product 68 12),13445378151),((.product 64 10),1),((.product 77 71),5378151261),((.product 87 77),63865546219),((.product 87 56),14453781514),((.product 86 64),2016806723),((.product 84 79),35126050421),((.product 82 50),95285272005),((.product 82 18),7752321982),((.product 82 26),28125608137),((.product 70 69),10756302523),((.product 72 63),18487394958),((.product 72 71),38655462185),((.product 92 63),9243697479),((.product 92 71),19327731091),((.product 72 68),111596638654),((.product 71 51),4033613445),((.product 87 75),12100840337),((.product 93 63),27394957983),((.product 93 71),34117647058),((.product 92 68),57142857143),((.product 87 69),31596638654),((.product 68 51),10756302524),((.product 93 68),21848739496),((.product 68 61),65210084034),((.product 86 85),14621848739),((.product 87 87),29915966387),((.product 93 87),40840336133),((.product 85 36),23193277311),((.product 43 27),1344537815),((.product 34 34),161344538),((.product 47 47),2950199027),((.product 48 43),685714286),((.product 43 43),14824590889),((.product 33 33),53781513)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14386 (.cut 10417 (.cut 1870 (.normal d0) (.normal d1)) (.cut 14512 (.normal d2) (.normal d3))) (.cut 14512 (.cut 14513 (.normal d4) (.normal d5)) (.normal d6)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(((base.push (cutRow 14386)).push (cutRow 10417)).push (cutRow 1870))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 14386)).push (cutRow 10417)).push (flip (cutRow 1870)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (cutRow 14386)).push (flip (cutRow 10417))).push (cutRow 14512))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (cutRow 14386)).push (flip (cutRow 10417))).push (flip (cutRow 14512)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (flip (cutRow 14386))).push (cutRow 14512)).push (cutRow 14513))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 14386))).push (cutRow 14512)).push (flip (cutRow 14513)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((base.push (flip (cutRow 14386))).push (flip (cutRow 14512)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 62 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 62 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩),p6⟩)⟩)
end H14Root10400.C076

namespace H14Root10400.C077
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(1,16383,-2,2655)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨2143,5,49713193,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨2655,5,89228808,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10656,6,435309114,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14642,7,44614404,⟨2,[(90,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨1613,7,214786488,⟨2,[(61,2),(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1677,6,166347992,⟨2,[(87,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 47 30),1565867),((.product 86 25),26292868),((.product 85 18),19676236),((.product 90 25),27503830),((.product 88 14),9180057),((.product 90 18),8178397),((.product 90 33),7774840),((.product 88 33),6795083),((.product 89 45),8030593),((.product 61 43),3182909),((.product 61 41),42574888),((.product 61 20),8922881),((.product 89 34),1402167),((.product 89 22),13006386),((.product 61 21),38495857),((.product 62 20),4971319),((.product 62 47),16883522),((.product 69 28),1147111),((.product 69 37),1964219),((.product 62 22),23836839),((.product 66 22),8922881),((.product 69 36),8795527),((.product 69 38),6064863),((.product 85 61),105948026),((.product 87 84),89069471),((.product 85 54),36316381),((.product 88 62),119024857),((.product 54 1),83696018),((.product 88 71),35850860),((.product 90 72),77437859),((.product 88 75),23252041),((.product 57 41),4461440),((.product 88 70),1285881),((.product 57 1),79668579),((.product 82 28),16368182),((.product 82 48),31321763),((.product 82 1),25136054),((.product 69 60),12079993),((.product 80 69),13354110),((.product 89 8),65283498),((.product 56 1),29318037),((.product 89 11),12131992),((.product 84 13),159839425),((.product 41 12),13766730),((.product 88 10),659717),((.product 84 9),168260038),((.product 77 56),44614404),((.product 77 70),24219248),((.product 77 57),2549395),((.product 87 56),34735500),((.product 43 7),24856597),((.product 88 6),11086496),((.product 82 82),102244199),((.product 82 63),172550667),((.product 82 54),108235393),((.product 82 68),204309453),((.product 87 82),84633159),((.product 82 25),63973651),((.product 88 3),34746684),((.product 58 58),24219248),((.product 57 57),24856597),((.product 69 52),74938720),((.product 89 52),16889739),((.product 71 69),36954020),((.product 84 1),63779599),((.product 89 72),5417463),((.product 41 1),12746973),((.product 84 0),147362614),((.product 89 69),23589452),((.product 87 62),165710644),((.product 86 84),76937479),((.product 87 61),155831740),((.product 89 61),28613584),((.product 85 84),2390057),((.product 89 89),20247003),((.product 88 27),9500968),((.product 85 36),11790950),((.product 90 22),33078394),((.product 88 47),9040851),((.product 90 47),4043242),((.product 90 41),12555768),((.product 86 43),238672),((.product 66 33),14095456),((.product 61 30),8922881),((.product 69 25),5218590),((.product 61 25),4079031),((.product 89 25),23982203),((.product 89 14),1083493),((.product 33 26),10619471),((.product 33 25),11524030)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,6,49800,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩],[((.product 43 25),1414),((.product 47 25),1166),((.product 47 33),582),((.product 33 22),170),((.product 25 19),42),((.product 88 15),210),((.product 88 33),575),((.product 61 46),520),((.product 61 42),1160),((.product 61 23),1890),((.product 89 34),210),((.product 89 22),210),((.product 51 22),420),((.product 90 22),105),((.product 61 35),730),((.product 90 85),11400),((.product 89 88),525),((.product 85 72),7075),((.product 58 36),420),((.product 88 70),1050),((.product 25 3),420),((.product 58 3),2100),((.product 82 28),820),((.product 82 48),1700),((.product 82 47),8010),((.product 82 16),630),((.product 82 35),1870),((.product 84 82),18025),((.product 90 60),1050),((.product 82 78),4000),((.product 25 6),420),((.product 33 8),7970),((.product 89 8),22800),((.product 58 8),39300),((.product 43 12),1360),((.product 22 9),420),((.product 88 8),22800),((.product 77 33),310),((.product 82 58),4250),((.product 87 82),15500),((.product 82 17),1680),((.product 70 58),2100),((.product 90 70),1050),((.product 90 58),525),((.product 69 58),1500),((.product 70 61),9450),((.product 88 88),525),((.product 89 69),1825),((.product 87 61),5000),((.product 85 84),12450),((.product 85 36),3565),((.product 88 22),420),((.product 86 47),315),((.product 61 30),520),((.product 61 26),730),((.product 69 17),420),((.product 69 14),420),((.product 61 17),1260),((.product 89 15),210),((.product 43 21),42),((.product 47 22),334),((.product 47 34),164),((.product 43 34),192),((.product 43 43),672),((.product 33 33),146)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14642 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 14642))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 14642)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 39 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 39 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C077

namespace H14Root10400.C078
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(1,16383,-2,3423)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨3421,7,161927187,⟨2,[(90,1)]⟩,⟨10,[(17,2),(34,2),(41,2),(47,4),(61,10),(88,5)]⟩⟩,⟨12704,9,838072813,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 25),54623881),((.product 40 25),11457906),((.product 47 26),4818293),((.product 37 18),8019264),((.product 86 18),84972517),((.product 88 14),32428803),((.product 88 26),76018025),((.product 90 24),28852318),((.product 61 41),5883198),((.product 90 16),54951633),((.product 54 48),121109117),((.product 65 34),41336998),((.product 69 34),59781011),((.product 54 16),51948349),((.product 87 19),33144157),((.product 90 38),41944568),((.product 54 39),78926063),((.product 54 27),40700628),((.product 87 84),179095567),((.product 87 86),75153445),((.product 89 62),91252846),((.product 86 62),42807482),((.product 89 54),61514932),((.product 84 69),182090601),((.product 90 88),226611422),((.product 63 47),30474955),((.product 72 43),130585951),((.product 57 41),37544466),((.product 70 48),112990196),((.product 70 47),127381413),((.product 70 21),86724739),((.product 25 3),166368201),((.product 76 41),41880957),((.product 88 76),372629460),((.product 82 45),76709620),((.product 82 34),53707023),((.product 82 19),228058990),((.product 90 5),95654845),((.product 82 64),214954111),((.product 80 50),52501292),((.product 56 43),83455344),((.product 77 40),48606461),((.product 77 3),69281058),((.product 25 10),15064294),((.product 50 10),171315733),((.product 87 10),333994721),((.product 69 10),144075200),((.product 74 10),38569958),((.product 25 12),18051645),((.product 25 13),172597493),((.product 47 11),160617792),((.product 20 11),31431891),((.product 39 10),34587436),((.product 21 10),10834141),((.product 90 56),483257067),((.product 41 8),58896285),((.product 77 26),88096079),((.product 56 26),38996159),((.product 80 43),19873407),((.product 80 45),63823784),((.product 78 43),37259253),((.product 79 41),77917888),((.product 87 83),11866300),((.product 82 30),59867180),((.product 90 59),177225286),((.product 61 57),287966572),((.product 63 61),340040514),((.product 34 1),102805988),((.product 55 18),204524104),((.product 88 88),15801400),((.product 88 0),457412277),((.product 87 62),70411582),((.product 87 61),37688071),((.product 88 19),72311014),((.product 88 22),23278146),((.product 88 46),67970244),((.product 41 0),14333047),((.product 86 47),18758810),((.product 85 43),66524418),((.product 69 26),103853199),((.product 90 32),16504680),((.product 68 25),17026555),((.product 62 14),100569481),((.product 90 17),59557468),((.product 90 15),17739097),((.product 90 25),4054377),((.product 34 19),43750401),((.product 47 38),27077432),((.product 41 19),25661210),((.product 16 16),3019523),((.product 34 34),76906),((.product 20 16),2992112),((.product 34 24),11252303),((.product 47 23),31410259),((.product 43 23),15275620),((.product 48 47),8812392),((.product 47 44),20872565),((.product 43 42),32343643),((.product 32 26),1491037),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),560334),((.square #[-7,10,-5,-6,7,0,-1,12,-7,-2,4,-6,5,-6]),60956),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),966705)]⟩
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
end H14Root10400.C078

namespace H14Root10400.C079
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(1,16383,-2,3679)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,12,611026148,⟨2,[(85,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨12704,6,388973852,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 48 25),4220691),((.product 47 25),1900861),((.product 34 14),2936641),((.product 41 29),25819195),((.product 47 29),33849981),((.product 40 33),3407382),((.product 85 14),27956810),((.product 89 25),780624),((.product 86 25),18114425),((.product 89 29),29230795),((.product 90 32),7660178),((.product 85 18),42111744),((.product 88 29),28943803),((.product 88 32),1244181),((.product 91 24),32511524),((.product 50 45),34175691),((.product 87 47),6573490),((.product 68 41),57686575),((.product 69 23),5104030),((.product 69 22),44975019),((.product 91 36),8225740),((.product 91 27),5896794),((.product 87 38),19046669),((.product 91 90),114230199),((.product 75 47),39969296),((.product 88 55),35926370),((.product 57 47),8321831),((.product 58 41),21954517),((.product 70 37),9804022),((.product 70 31),24519263),((.product 70 19),28726818),((.product 89 57),40639637),((.product 89 70),34717655),((.product 82 40),22598081),((.product 82 38),29244388),((.product 90 82),188890635),((.product 58 4),17195433),((.product 79 69),93671151),((.product 80 61),45581933),((.product 80 53),35815982),((.product 77 23),12442102),((.product 89 56),69722605),((.product 84 56),10983649),((.product 32 9),17098026),((.product 15 10),6070154),((.product 18 10),16212268),((.product 76 10),24463342),((.product 33 12),11777612),((.product 70 12),95688363),((.product 34 11),9448939),((.product 20 11),14967265),((.product 60 10),24463342),((.product 77 69),20431850),((.product 56 14),8786920),((.product 80 43),1018562),((.product 88 4),15835775),((.product 83 50),41555533),((.product 34 4),38853096),((.product 47 4),27061749),((.product 82 30),35528014),((.product 70 59),71990521),((.product 45 3),21019447),((.product 70 18),6209874),((.product 70 29),103525176),((.product 58 25),20238528),((.product 63 33),15048789),((.product 68 54),62568498),((.product 69 65),37257218),((.product 61 51),54200393),((.product 61 61),8618460),((.product 89 84),9387975),((.product 91 50),198175543),((.product 88 39),237906),((.product 88 31),26894006),((.product 88 40),5160835),((.product 88 24),25931959),((.product 88 44),3457480),((.product 85 22),5073843),((.product 86 41),34206148),((.product 84 47),27506157),((.product 69 29),40613254),((.product 87 29),21991648),((.product 50 29),11211843),((.product 91 29),94041604),((.product 69 17),26665630),((.product 87 17),14091322),((.product 53 25),1730820),((.product 41 36),17980756),((.product 22 20),1694666),((.product 47 24),11804989),((.product 41 41),12186074),((.product 43 28),5177098)]⟩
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
end H14Root10400.C079

namespace H14Root10400.C080
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(1,16383,-2,2911)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨2639,4,727797291,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨13472,8,272202709,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 44 25),26422482),((.product 47 14),33282022),((.product 25 21),27376734),((.product 44 33),43053614),((.product 45 33),46533981),((.product 23 18),23297005),((.product 32 22),102566500),((.product 25 19),33684839),((.product 33 27),55198678),((.product 90 25),146406148),((.product 89 25),33208757),((.product 86 14),16484034),((.product 86 25),360802812),((.product 90 15),59065148),((.product 90 26),46322506),((.product 85 26),34016288),((.product 89 26),1056825),((.product 88 18),157546688),((.product 92 42),61611091),((.product 92 21),290589566),((.product 51 21),119167085),((.product 62 41),42234856),((.product 65 47),88384609),((.product 62 16),52891001),((.product 54 31),355104223),((.product 92 38),162388043),((.product 54 35),725023),((.product 26 1),7021289),((.product 89 55),1176382344),((.product 25 2),91039371),((.product 52 43),181075998),((.product 58 40),8661134),((.product 57 22),251380412),((.product 84 70),582057763),((.product 18 3),99007840),((.product 76 47),547829172),((.product 14 4),113807516),((.product 82 42),365236906),((.product 82 31),354036513),((.product 82 39),107703194),((.product 62 4),262033932),((.product 92 5),1943694176),((.product 60 58),204444591),((.product 25 6),498411112),((.product 33 6),170205368),((.product 77 38),64525727),((.product 84 77),451423017),((.product 52 8),605740388),((.product 56 9),1126756719),((.product 54 11),579133031),((.product 22 13),93494433),((.product 20 11),389315613),((.product 81 9),373349530),((.product 91 9),340787964),((.product 92 56),1273979863),((.product 47 8),447196946),((.product 88 80),1167092689),((.product 88 5),44482967),((.product 89 5),1014414797),((.product 41 5),45633813),((.product 43 5),193901045),((.product 83 61),561793368),((.product 82 32),243415881),((.product 82 14),79336250),((.product 73 14),36562593),((.product 70 51),792941093),((.product 70 25),4219378),((.product 92 55),623430339),((.product 75 25),383554999),((.product 87 51),672266610),((.product 61 51),233748784),((.product 92 87),325797144),((.product 90 84),91164002),((.product 88 38),1861039),((.product 88 36),52430258),((.product 84 27),52665674),((.product 88 34),231223489),((.product 88 37),175700531),((.product 88 24),39142934),((.product 88 28),182030543),((.product 91 22),13196657),((.product 89 37),174345571),((.product 84 40),39426851),((.product 89 41),64504912),((.product 61 33),112602006),((.product 87 32),53025089),((.product 62 17),20347342),((.product 92 17),138165240),((.product 27 22),95629885),((.product 47 19),109142288),((.product 34 22),11545249),((.product 47 21),20957442),((.product 43 21),7337054),((.product 43 34),122068253),((.product 45 22),48182808),((.product 47 28),84899845),((.product 46 43),36881301),((.product 33 15),57377316),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),7344333),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),14758)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 56 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 56 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C080

namespace H14Root10400.C081
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(-1,16383,2,2911),(1,16383,-2,3919)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,6,346051252,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,53948748,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14384,7,600000000,⟨5,[(47,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 43 14),3056080),((.product 47 14),3842992),((.product 31 14),3940981),((.product 22 18),522442),((.product 88 14),19973892),((.product 88 18),9672099),((.product 50 44),5338689),((.product 87 28),4534222),((.product 93 41),6810037),((.product 87 43),20412716),((.product 87 47),37964589),((.product 87 31),10613409),((.product 87 21),5848563),((.product 50 16),8693718),((.product 93 16),1868425),((.product 66 47),112924408),((.product 69 31),17892066),((.product 69 16),3719311),((.product 69 38),10019733),((.product 84 66),82960634),((.product 85 54),5759144),((.product 84 69),39653226),((.product 88 61),85793836),((.product 93 88),8473153),((.product 88 62),4915436),((.product 72 28),8405461),((.product 72 47),6308261),((.product 72 0),37266551),((.product 58 44),16321554),((.product 58 24),43760),((.product 58 16),3071877),((.product 58 27),7058186),((.product 85 52),40183433),((.product 85 58),35001960),((.product 82 31),39261755),((.product 82 36),1977956),((.product 88 82),78811942),((.product 87 5),12923874),((.product 93 60),5022668),((.product 64 54),60455658),((.product 69 60),2270977),((.product 64 52),6547781),((.product 64 58),24945932),((.product 18 6),12472846),((.product 54 6),14709892),((.product 52 6),59749516),((.product 58 6),3390329),((.product 56 16),4024028),((.product 77 16),11976724),((.product 62 8),8949759),((.product 70 8),231075210),((.product 93 12),106805883),((.product 84 12),61335570),((.product 77 72),126081911),((.product 88 8),63553534),((.product 56 18),2568448),((.product 36 6),6378157),((.product 88 2),90710910),((.product 65 58),47568638),((.product 65 52),20120138),((.product 93 70),81600722),((.product 70 14),12033054),((.product 93 72),10029983),((.product 72 32),8405461),((.product 88 84),17349136),((.product 69 51),33955942),((.product 69 61),136893360),((.product 87 66),40480138),((.product 93 53),17051901),((.product 87 87),642132),((.product 93 87),37512892),((.product 88 31),8299526),((.product 88 34),12096616),((.product 88 47),35742963),((.product 84 34),11797286),((.product 84 20),11235674),((.product 69 33),6258061),((.product 54 29),23249845),((.product 93 33),813058),((.product 93 18),2634568),((.product 50 18),8674483),((.product 50 30),11406440),((.product 62 14),9345231),((.product 87 15),4431706),((.product 50 25),21547573),((.product 36 20),190430),((.product 34 16),261911),((.product 31 22),803711),((.product 47 31),6019071),((.product 47 34),10923647),((.product 43 22),66250),((.product 47 47),18389655),((.product 43 20),3032785),((.product 33 30),554870),((.product 15 14),2543549)]⟩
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
end H14Root10400.C081

namespace H14Root10400.C082
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(-1,16383,2,2911),(-1,16383,2,3919),(1,16383,-2,15155)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5663,6,42037022,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,356006992,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5663,8,41296312,⟨2,[(82,2),(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,60659675,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1100,7,24670136,⟨5,[(21,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1224,2,308663197,⟨2,[(86,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14899,2,166666667,⟨2,[(94,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 88 49),12153670),((.product 16 14),2834541),((.product 32 21),3124503),((.product 34 30),6382117),((.product 33 21),16362885),((.product 85 18),21490340),((.product 88 14),4065081),((.product 88 17),5252800),((.product 18 0),14038639),((.product 88 32),2929816),((.product 50 20),7019320),((.product 61 47),17663314),((.product 87 48),17838324),((.product 94 43),8792216),((.product 94 20),2777153),((.product 87 34),2605851),((.product 87 22),9993054),((.product 94 16),30129545),((.product 69 24),14561291),((.product 69 45),12044630),((.product 69 37),27331232),((.product 68 22),2940441),((.product 54 34),873657),((.product 69 22),5042566),((.product 69 36),3917828),((.product 89 50),4930582),((.product 90 69),7017463),((.product 86 54),17548299),((.product 63 21),9165306),((.product 61 1),78200692),((.product 57 16),71192023),((.product 70 34),18937927),((.product 52 19),7397148),((.product 86 57),44933318),((.product 93 70),32431649),((.product 52 0),19802707),((.product 59 21),15564831),((.product 82 44),25225683),((.product 82 42),6849315),((.product 82 38),15436072),((.product 94 4),47133853),((.product 79 33),3917828),((.product 60 52),32226646),((.product 52 6),106612921),((.product 70 8),45918525),((.product 69 12),81439049),((.product 25 13),1324875),((.product 93 13),18592627),((.product 84 13),26484446),((.product 89 12),41666667),((.product 16 12),12596358),((.product 21 12),8603197),((.product 41 9),823443),((.product 88 8),16974285),((.product 87 56),39658334),((.product 88 6),3839365),((.product 89 6),29577305),((.product 16 6),2223403),((.product 88 4),39267077),((.product 70 54),6988016),((.product 62 52),28775708),((.product 94 57),118836831),((.product 87 52),41323954),((.product 52 32),5315462),((.product 70 15),3694007),((.product 84 1),106016725),((.product 91 1),2777107),((.product 92 1),1434976),((.product 88 88),21906150),((.product 94 54),65741176),((.product 87 53),9537468),((.product 89 85),2550086),((.product 88 31),16615876),((.product 88 43),61295125),((.product 21 0),18375773),((.product 22 0),4204306),((.product 41 0),23943899),((.product 86 21),7637846),((.product 86 34),155952),((.product 85 22),2039439),((.product 84 43),7248640),((.product 69 29),6291179),((.product 94 33),42125316),((.product 87 33),32563291),((.product 87 18),1386528),((.product 94 17),59563),((.product 47 27),851821),((.product 34 21),3845702),((.product 47 16),2380627),((.product 43 16),10625561),((.product 44 16),2802736),((.product 43 40),3164780),((.product 47 47),8888350),((.product 47 43),1222727),((.product 25 25),8387306)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C082

namespace H14Root10400.C083
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(-1,16383,2,2911),(-1,16383,2,3919),(-1,16383,2,15155),(1,16383,-2,16288)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5663,8,113537118,⟨2,[(50,2),(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,294032023,⟨2,[(84,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨1055,6,97525473,⟨2,[(50,2),(95,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14752,6,231519361,⟨2,[(95,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨15264,6,263386025,⟨2,[(95,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩],[((.product 95 29),15910255),((.product 84 30),19952083),((.product 50 45),1346301),((.product 61 48),31683674),((.product 50 23),32792046),((.product 61 37),10032151),((.product 69 34),8237028),((.product 69 21),4982411),((.product 50 38),1560362),((.product 90 61),13836237),((.product 89 61),50532237),((.product 85 51),46230290),((.product 84 68),249191700),((.product 89 69),56513436),((.product 95 69),143757193),((.product 88 51),34206696),((.product 88 66),46737985),((.product 75 43),24668112),((.product 75 41),4120163),((.product 92 75),4477992),((.product 95 55),136604862),((.product 70 41),2194930),((.product 85 52),44639979),((.product 95 52),261074417),((.product 84 52),54609416),((.product 69 2),23966695),((.product 88 67),13095829),((.product 88 58),64774381),((.product 82 44),25518472),((.product 82 48),4386420),((.product 82 23),7649693),((.product 82 21),24892423),((.product 51 4),4428884),((.product 94 82),47264292),((.product 88 82),47754966),((.product 88 77),3639010),((.product 72 9),23402899),((.product 75 9),343808),((.product 58 9),177400366),((.product 82 9),299426627),((.product 51 10),363081424),((.product 72 10),103347889),((.product 52 10),542452210),((.product 87 12),155062901),((.product 62 12),96819306),((.product 66 12),93864828),((.product 69 12),199057977),((.product 52 12),90508779),((.product 88 13),26928675),((.product 88 12),96551928),((.product 93 12),23137306),((.product 22 12),42286890),((.product 88 9),58520599),((.product 77 77),62590975),((.product 77 57),13100437),((.product 77 51),40756914),((.product 88 60),7278020),((.product 82 70),238048884),((.product 82 51),209212316),((.product 82 30),50424845),((.product 67 58),94605049),((.product 70 52),53857351),((.product 70 54),10859413),((.product 66 58),52561877),((.product 67 51),102728300),((.product 87 70),66631911),((.product 70 61),93250323),((.product 61 58),23793772),((.product 70 33),12810219),((.product 70 15),3908489),((.product 71 69),17745183),((.product 84 1),47512658),((.product 74 61),18748016),((.product 71 61),29221686),((.product 55 18),2240023),((.product 75 25),22829053),((.product 88 88),15283843),((.product 87 66),46146212),((.product 84 0),99881266),((.product 62 50),227507490),((.product 95 90),70670656),((.product 84 27),27605210),((.product 84 38),8518871),((.product 84 40),6167044),((.product 95 45),10816274),((.product 84 42),9772490),((.product 84 44),27449920),((.product 95 42),5515734),((.product 69 33),12257179),((.product 51 30),14556041),((.product 50 30),10366441),((.product 66 15),1869025),((.product 69 25),24872772),((.product 61 25),9592827),((.product 50 14),39880461),((.product 50 49),6994455)]⟩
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
end H14Root10400.C083

namespace H14Root10400.C084
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(-1,16383,2,2911),(-1,16383,2,3919),(-1,16383,2,15155),(-1,16383,2,16288),(1,16383,-2,2143)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5663,6,97035040,⟨2,[(61,2),(97,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,451482480,⟨2,[(85,1)]⟩,⟨2,[(61,2),(97,1)]⟩⟩,⟨5663,8,66711590,⟨2,[(61,2),(97,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,2,384770889,⟨2,[(97,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 31 25),564659),((.product 84 25),7082366),((.product 84 30),29245283),((.product 61 20),6596879),((.product 61 48),35168308),((.product 97 21),2695418),((.product 61 19),24656178),((.product 61 27),24676862),((.product 96 0),4716981),((.product 61 0),32345013),((.product 85 72),57277628),((.product 85 75),14487871),((.product 55 0),35040431),((.product 88 55),65481611),((.product 67 43),17632481),((.product 85 57),30003760),((.product 85 58),81873315),((.product 84 70),97052277),((.product 70 0),121328274),((.product 88 70),49001121),((.product 33 4),13622007),((.product 82 20),34806013),((.product 82 47),11743150),((.product 82 22),15668547),((.product 82 35),6399796),((.product 96 4),2358491),((.product 93 82),42651214),((.product 97 4),89285714),((.product 82 3),95687332),((.product 64 61),163746631),((.product 85 56),177897574),((.product 70 8),226601770),((.product 25 12),16336677),((.product 61 12),74616371),((.product 75 12),86927224),((.product 70 12),76819407),((.product 88 13),13257891),((.product 20 12),7681941),((.product 88 9),25758672),((.product 77 57),61994609),((.product 56 55),61994609),((.product 88 8),61893141),((.product 88 81),13257891),((.product 79 0),116576819),((.product 84 64),79514825),((.product 96 82),68657052),((.product 36 4),9703504),((.product 47 4),11041066),((.product 82 33),17060486),((.product 82 32),8591254),((.product 82 49),17571860),((.product 43 3),4716981),((.product 70 58),24822040),((.product 70 55),12768761),((.product 58 55),61994609),((.product 97 57),16189743),((.product 70 54),24822040),((.product 66 57),61994609),((.product 70 65),12768761),((.product 68 57),36353667),((.product 62 57),4716981),((.product 65 57),33692722),((.product 70 61),134055407),((.product 96 70),10052529),((.product 70 49),7082366),((.product 97 55),115566038),((.product 84 1),24258760),((.product 96 55),28638814),((.product 43 1),4716981),((.product 88 88),16282106),((.product 88 84),27282975),((.product 61 54),15533126),((.product 85 0),67385445),((.product 85 84),83894879),((.product 88 21),13096322),((.product 88 22),471698),((.product 88 47),19663151),((.product 88 48),6007451),((.product 88 20),5623432),((.product 84 47),1745127),((.product 61 33),19527990),((.product 61 25),10505235),((.product 47 47),10890867)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨2143,5,41009464,⟨2,[(96,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14210,5,21451104,⟨2,[(88,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10656,6,223343849,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨2143,9,191798107,⟨2,[(96,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨13728,9,6940063,⟨2,[(89,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14385,7,434069401,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14387,2,17665615,⟨2,[(98,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1992,2,63722397,⟨2,[(86,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 43 26),7343849),((.product 88 14),1822292),((.product 88 25),2852787),((.product 88 17),15592008),((.product 88 26),14629863),((.product 61 41),17581493),((.product 61 20),12744479),((.product 61 16),462671),((.product 62 43),13880126),((.product 62 22),4290221),((.product 62 31),21198738),((.product 96 84),37539432),((.product 85 61),4100946),((.product 87 84),5205047),((.product 86 61),19978970),((.product 87 86),52576),((.product 98 89),20031546),((.product 85 54),77287066),((.product 84 69),55205047),((.product 86 69),30636172),((.product 98 0),40694006),((.product 98 88),4419033),((.product 97 61),50368034),((.product 87 1),1787592),((.product 85 58),32807571),((.product 84 70),5993691),((.product 86 58),31230284),((.product 82 47),20063091),((.product 82 16),18801262),((.product 84 82),16088328),((.product 87 4),17034700),((.product 86 82),97160883),((.product 88 82),58785489),((.product 98 64),1892744),((.product 98 6),33753943),((.product 56 43),7570978),((.product 89 77),29337539),((.product 77 0),82649842),((.product 56 1),48580442),((.product 96 12),14826498),((.product 69 12),56782334),((.product 98 13),133123028),((.product 62 13),140063091),((.product 88 12),56582545),((.product 47 10),17413249),((.product 43 10),9085174),((.product 77 56),94006309),((.product 77 69),3785489),((.product 69 56),14511041),((.product 98 56),22397476),((.product 87 77),47949527),((.product 88 6),72008412),((.product 88 81),20578339),((.product 82 70),60567823),((.product 82 58),9463722),((.product 97 4),7570978),((.product 82 69),5678233),((.product 98 82),184858044),((.product 89 4),24921136),((.product 22 4),6056782),((.product 20 4),10347003),((.product 43 4),19558360),((.product 82 32),6561514),((.product 82 26),40378549),((.product 70 70),28391167),((.product 68 58),10725552),((.product 70 61),52576236),((.product 74 61),23133544),((.product 94 88),21629863),((.product 88 86),27131966),((.product 69 69),32176656),((.product 69 54),14511041),((.product 68 54),39116719),((.product 98 62),20504732),((.product 84 0),72870662),((.product 96 66),25552050),((.product 96 62),16719243),((.product 98 87),37223975),((.product 87 61),2839117),((.product 61 50),4206099),((.product 85 84),44164038),((.product 96 96),12460568),((.product 89 85),20504732),((.product 88 34),10607781),((.product 54 33),1261830),((.product 62 33),3154574),((.product 62 30),15772871),((.product 62 32),3028391),((.product 61 33),13585699),((.product 62 25),39747634),((.product 26 26),984227)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨2143,5,104811385,⟨2,[(96,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10656,6,393946239,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨2143,9,100293653,⟨2,[(96,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14386,0,250056472,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨14642,0,60311724,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨1679,6,90580529,⟨2,[(87,1)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 84 32),14550965),((.product 84 33),7516140),((.product 99 14),5574443),((.product 99 18),14094889),((.product 88 18),13176561),((.product 61 20),4125431),((.product 61 47),33412764),((.product 62 47),24495402),((.product 69 28),6357658),((.product 69 42),2193606),((.product 54 41),11070462),((.product 69 47),12495484),((.product 68 22),13598374),((.product 69 22),10518577),((.product 61 38),5830145),((.product 62 19),1693113),((.product 85 61),153029880),((.product 86 54),1047813),((.product 98 62),38228717),((.product 98 66),18635645),((.product 98 69),15360289),((.product 62 0),60646887),((.product 88 53),17283227),((.product 88 62),139755628),((.product 69 1),51803642),((.product 88 71),24038199),((.product 88 55),6858682),((.product 88 52),6324825),((.product 33 3),6381768),((.product 87 3),10660944),((.product 70 3),58631605),((.product 17 4),1292568),((.product 33 4),8663529),((.product 82 44),34730843),((.product 82 47),4385227),((.product 86 82),12157446),((.product 58 4),26880506),((.product 69 6),104334551),((.product 80 61),78441715),((.product 98 56),33995934),((.product 98 77),49807996),((.product 17 10),994910),((.product 33 12),2305871),((.product 84 12),49813774),((.product 88 11),7310455),((.product 99 11),29175315),((.product 43 10),21121336),((.product 77 77),68895415),((.product 77 69),89715676),((.product 77 25),903546),((.product 99 80),36103501),((.product 98 80),18635645),((.product 84 6),44361995),((.product 84 64),22969862),((.product 82 70),120382424),((.product 82 55),8372940),((.product 88 4),47436187),((.product 47 4),29680300),((.product 43 4),8072682),((.product 82 30),15807835),((.product 82 29),24635184),((.product 59 54),4974551),((.product 47 3),16478355),((.product 62 58),27233367),((.product 96 70),58730517),((.product 61 57),50758814),((.product 84 1),61705797),((.product 63 61),24157455),((.product 71 61),68117471),((.product 43 1),41140367),((.product 99 89),62898289),((.product 99 90),42023050),((.product 54 51),12639559),((.product 96 51),9035464),((.product 96 61),51948092),((.product 89 85),9091936),((.product 88 36),6915875),((.product 84 27),7001138),((.product 88 21),11415318),((.product 88 44),14168708),((.product 84 21),20459808),((.product 85 22),8357804),((.product 86 47),15209341),((.product 84 20),19745253),((.product 54 33),21589039),((.product 68 18),13754546),((.product 62 30),11726321),((.product 54 32),6455273),((.product 69 26),6036683),((.product 54 26),4748470),((.product 54 29),6986928),((.product 62 26),15515603),((.product 61 33),7188932),((.product 61 18),22713328),((.product 62 25),58895961),((.product 33 26),180709)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨6193,2,14814815,⟨5,[(47,1),(69,5)]⟩,⟨2,[(88,1)]⟩⟩,⟨14208,5,11111111,⟨2,[(86,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10656,6,496296296,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,37037037,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨929,1,217102781,⟨2,[(54,2),(85,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨899,5,106426381,⟨2,[(54,2),(85,1),(88,1),(96,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨803,7,117211579,⟨2,[(53,2),(85,1)]⟩,⟨2,[(100,1)]⟩⟩],[((.product 43 25),12506638),((.product 43 32),604473),((.product 100 17),22800818),((.product 100 32),20645012),((.product 88 25),26324184),((.product 88 18),10062549),((.product 61 43),5029574),((.product 96 47),14422429),((.product 61 47),14502665),((.product 69 47),21206184),((.product 62 34),12535811),((.product 68 34),971801),((.product 69 34),5925926),((.product 61 27),10527165),((.product 69 36),29035783),((.product 96 84),43948632),((.product 85 51),1303812),((.product 98 51),18082822),((.product 84 69),24074074),((.product 61 0),11857165),((.product 100 62),52742240),((.product 100 66),95582964),((.product 99 85),54640175),((.product 96 88),39327100),((.product 88 69),48515382),((.product 85 72),76381515),((.product 97 72),5846020),((.product 70 41),7407407),((.product 70 47),4837939),((.product 70 31),9686411),((.product 88 58),100999373),((.product 88 70),7407407),((.product 17 3),49998024),((.product 18 3),18120745),((.product 33 3),26072820),((.product 61 3),109416032),((.product 87 3),4050317),((.product 51 3),45287888),((.product 82 20),4633628),((.product 82 36),33650419),((.product 93 82),42307476),((.product 88 82),12358650),((.product 88 83),88349156),((.product 61 6),61680455),((.product 99 6),3142880),((.product 87 7),12190576),((.product 98 56),2635824),((.product 69 8),101500299),((.product 61 9),91227691),((.product 61 13),48098645),((.product 99 13),18947659),((.product 100 13),15598787),((.product 77 77),24074074),((.product 77 58),25925926),((.product 88 8),51692644),((.product 84 6),30303009),((.product 82 67),68744518),((.product 99 82),31707686),((.product 95 82),26945511),((.product 82 26),25607270),((.product 82 17),30303318),((.product 100 3),70951726),((.product 36 3),15241967),((.product 34 3),1824449),((.product 70 70),6252106),((.product 100 2),7642096),((.product 75 61),89672861),((.product 96 72),64913822),((.product 97 97),70977),((.product 98 88),925926),((.product 99 96),23515382),((.product 87 54),126057610),((.product 87 66),3703704),((.product 84 0),10827203),((.product 95 69),9259259),((.product 96 66),31848716),((.product 62 51),68990384),((.product 65 51),13362492),((.product 96 65),13620662),((.product 100 100),57002046),((.product 87 53),18901434),((.product 96 53),52158513),((.product 96 51),26503577),((.product 85 84),29832672),((.product 88 36),2469957),((.product 88 19),341324),((.product 100 36),7620717),((.product 85 36),38427401),((.product 88 47),24151142),((.product 85 22),10887634),((.product 69 18),42344353),((.product 62 26),17093819),((.product 96 32),9644984),((.product 96 26),7435798),((.product 96 25),22150989),((.product 33 33),222222)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨2097,2,83365984,⟨5,[(30,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,6,499147691,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,28253403,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨13728,9,19727770,⟨2,[(89,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14386,0,265172370,⟨2,[(101,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨1741,8,104332782,⟨2,[(99,1)]⟩,⟨2,[(101,1)]⟩⟩],[((.product 47 25),14475258),((.product 34 25),981084),((.product 43 26),2139779),((.product 43 30),4759089),((.product 47 33),4718484),((.product 86 25),2985625),((.product 84 32),5159903),((.product 88 25),13190434),((.product 88 26),564050),((.product 97 33),1599796),((.product 96 43),8670144),((.product 61 41),5050884),((.product 96 22),4228979),((.product 61 34),2709770),((.product 61 16),12056990),((.product 69 43),16581097),((.product 99 34),8080142),((.product 96 39),280626),((.product 96 36),14382394),((.product 96 84),39475894),((.product 84 61),45727007),((.product 84 65),18763516),((.product 84 66),24036382),((.product 99 85),31553238),((.product 88 51),14126701),((.product 101 100),10572446),((.product 97 96),2724844),((.product 97 51),861214),((.product 88 69),20694568),((.product 99 97),44968833),((.product 85 72),120943900),((.product 88 70),101135988),((.product 33 3),202010),((.product 99 3),111406946),((.product 25 4),20867574),((.product 82 44),22095408),((.product 82 48),37428063),((.product 82 37),13242399),((.product 82 36),5938621),((.product 90 82),863599),((.product 85 82),5488169),((.product 93 82),29172815),((.product 87 4),11336980),((.product 82 0),12955095),((.product 101 82),37443868),((.product 58 4),4653352),((.product 61 5),134112072),((.product 100 6),1403129),((.product 85 77),42466607),((.product 97 56),2629436),((.product 70 9),5258873),((.product 61 10),14468897),((.product 68 10),27820888),((.product 88 13),3718992),((.product 85 10),26988933),((.product 88 8),200894288),((.product 88 4),3729805),((.product 101 4),45092227),((.product 89 4),7537209),((.product 82 17),3043951),((.product 82 14),1422402),((.product 36 3),30454141),((.product 22 3),8457957),((.product 34 3),11720646),((.product 69 58),2834245),((.product 96 70),77361659),((.product 67 33),7018445),((.product 70 26),21403893),((.product 70 15),7269304),((.product 70 25),7920875),((.product 75 75),28253403),((.product 72 69),40557181),((.product 101 88),15493576),((.product 98 97),14449179),((.product 88 84),22318407),((.product 99 96),43720901),((.product 100 87),9877242),((.product 98 84),8430225),((.product 85 84),149393843),((.product 97 36),566849),((.product 97 39),5529322),((.product 88 24),1972777),((.product 88 42),5743926),((.product 84 47),18229487),((.product 99 33),21404147),((.product 66 18),566849),((.product 96 33),384429),((.product 61 30),37744943),((.product 61 29),13159776),((.product 69 15),2326930),((.product 65 25),9500064),((.product 61 25),7656151),((.product 61 14),5992113),((.product 47 34),12021486),((.product 47 43),5484493),((.product 33 33),789111)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨10656,6,21782100,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩],[((.product 47 25),401284),((.product 47 26),433016),((.product 43 33),356132),((.product 47 30),457784),((.product 35 25),31036),((.product 91 25),109470),((.product 85 25),192740),((.product 88 17),137650),((.product 97 15),159740),((.product 88 18),351920),((.product 61 28),547340),((.product 87 43),241330),((.product 87 31),498650),((.product 101 28),730600),((.product 101 42),308880),((.product 101 47),247930),((.product 61 27),1013080),((.product 68 36),319480),((.product 66 36),227000),((.product 101 39),148740),((.product 84 68),2164900),((.product 96 88),1351250),((.product 88 87),2572200),((.product 88 66),260850),((.product 88 69),3314400),((.product 99 97),1664550),((.product 63 36),319480),((.product 85 72),7475600),((.product 70 34),1388520),((.product 88 58),2447850),((.product 88 70),955600),((.product 99 3),726900),((.product 82 48),1043240),((.product 82 35),1072260),((.product 84 82),1185050),((.product 96 8),2581100),((.product 69 8),8912300),((.product 88 8),2558550),((.product 101 77),1167700),((.product 36 6),625360),((.product 82 58),1189900),((.product 82 72),706700),((.product 82 53),1189900),((.product 83 61),1604000),((.product 88 3),1235050),((.product 36 3),392160),((.product 70 66),3211000),((.product 66 58),443100),((.product 47 2),1168660),((.product 70 30),152800),((.product 70 15),1069040),((.product 70 25),686000),((.product 72 65),509300),((.product 88 88),1623275),((.product 97 84),326925),((.product 99 96),1209550),((.product 69 62),2732400),((.product 62 62),1489700),((.product 66 53),443100),((.product 87 87),383100),((.product 85 84),3044025),((.product 96 96),127325),((.product 84 27),527620),((.product 88 31),662880),((.product 97 43),106290),((.product 88 47),1302400),((.product 98 47),498650),((.product 84 47),454380),((.product 101 33),526870),((.product 101 32),447570),((.product 87 30),298690),((.product 96 30),317550),((.product 61 32),1341480),((.product 96 26),297940),((.product 69 15),319480),((.product 47 34),619304),((.product 43 34),40604),((.product 43 28),157944),((.product 30 15),95104)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14513 (.normal d0) (.cut 14387 (.normal d1) (.cut 14642 (.normal d2) (.cut 15452 (.normal d3) (.cut 14386 (.normal d4) (.normal d5))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 14513))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 14513))).push (cutRow 14387))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 14513))).push (flip (cutRow 14387))).push (cutRow 14642))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 14513))).push (flip (cutRow 14387))).push (flip (cutRow 14642))).push (cutRow 15452))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 14513))).push (flip (cutRow 14387))).push (flip (cutRow 14642))).push (flip (cutRow 15452))).push (cutRow 14386))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((base.push (flip (cutRow 14513))).push (flip (cutRow 14387))).push (flip (cutRow 14642))).push (flip (cutRow 15452))).push (flip (cutRow 14386)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 48 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 48 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C084

namespace H14Root10400.C085
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(-1,16383,2,2103),(-1,16383,2,14704),(-1,16383,2,2101),(-1,16383,2,2655),(-1,16383,2,3423),(-1,16383,2,3679),(-1,16383,2,2911),(-1,16383,2,3919),(-1,16383,2,15155),(-1,16383,2,16288),(-1,16383,2,2143)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,6,294117647,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,117647059,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10417,12,382352941,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨10929,12,205882353,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 97 25),16176471),((.product 88 32),4411765),((.product 88 33),173662),((.product 98 47),7352941),((.product 84 69),117647059),((.product 61 0),439328998),((.product 88 53),30280077),((.product 85 72),57899793),((.product 70 20),5882353),((.product 85 52),102941176),((.product 85 58),44117647),((.product 84 70),167732043),((.product 86 70),7814809),((.product 88 52),30280077),((.product 88 58),22058824),((.product 97 70),57899793),((.product 82 48),37156370),((.product 82 37),19657109),((.product 82 31),1064144),((.product 82 36),30527638),((.product 96 82),49142773),((.product 84 82),91893290),((.product 87 4),191176471),((.product 94 82),59322347),((.product 88 83),23795448),((.product 77 0),117647059),((.product 88 56),7352941),((.product 97 77),73529412),((.product 56 4),29411765),((.product 80 56),88235294),((.product 61 9),102941176),((.product 87 9),58823529),((.product 69 9),147058824),((.product 72 9),58823529),((.product 52 9),58823529),((.product 98 10),7352941),((.product 70 10),43193911),((.product 58 12),58823529),((.product 61 13),147058824),((.product 77 13),29411765),((.product 84 12),161764706),((.product 88 8),158291457),((.product 84 6),44117647),((.product 98 82),37263523),((.product 82 15),12858410),((.product 82 25),37666273),((.product 70 52),74453148),((.product 98 70),29873633),((.product 68 58),117647059),((.product 87 70),11934673),((.product 67 61),163612179),((.product 61 52),117647059),((.product 70 33),5882353),((.product 70 25),18201301),((.product 72 68),90082767),((.product 97 88),37198862),((.product 98 69),117647059),((.product 98 54),95588235),((.product 98 87),88235294),((.product 97 96),14705882),((.product 98 95),11029412),((.product 88 84),21190511),((.product 89 88),4110627),((.product 88 85),27675140),((.product 69 69),29411765),((.product 69 68),29411765),((.product 84 0),176470588),((.product 61 51),27564292),((.product 85 84),29411765),((.product 97 36),9008277),((.product 88 34),4504138),((.product 97 47),37603458),((.product 97 43),10741206),((.product 34 34),1250369),((.product 47 34),15404966),((.product 47 47),4631983),((.product 47 41),4705882),((.product 43 41),7058824),((.product 43 43),2242093)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,6,230721777,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,164713140,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10417,9,82202344,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10417,12,522362739,⟨2,[(99,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 88 14),5433154),((.product 84 50),48504010),((.product 84 61),50354719),((.product 87 84),6863048),((.product 85 54),41872301),((.product 61 0),498611968),((.product 88 61),94044681),((.product 97 61),46576188),((.product 85 72),68707588),((.product 70 31),19093152),((.product 84 67),93306601),((.product 85 58),41872301),((.product 84 70),22748304),((.product 82 31),86196792),((.product 82 36),123381),((.product 82 35),15129550),((.product 96 82),37823874),((.product 93 82),13957434),((.product 87 4),102328809),((.product 94 82),308452),((.product 82 0),158852560),((.product 88 82),125572839),((.product 98 82),93460827),((.product 97 82),160896052),((.product 58 4),97008020),((.product 80 69),36088834),((.product 77 43),2313387),((.product 96 77),6400370),((.product 77 0),278069093),((.product 99 8),36320173),((.product 97 77),60610734),((.product 56 4),97008020),((.product 82 8),151603948),((.product 99 12),34700802),((.product 61 13),170265268),((.product 84 13),189157927),((.product 84 12),17890191),((.product 77 52),12800740),((.product 77 72),12800740),((.product 88 8),19498546),((.product 88 80),15874240),((.product 80 0),55058606),((.product 82 54),187538556),((.product 99 70),28300432),((.product 99 58),48504010),((.product 68 58),38864898),((.product 68 52),82202344),((.product 61 52),53670574),((.product 70 26),8667489),((.product 70 25),3917335),((.product 67 25),33312770),((.product 72 68),82202344),((.product 72 61),53670574),((.product 99 99),17350401),((.product 97 97),23750771),((.product 99 69),63463911),((.product 99 54),48504010),((.product 99 61),68399136),((.product 97 96),13417643),((.product 88 84),93279061),((.product 69 69),23288094),((.product 69 68),79888957),((.product 68 54),38864898),((.product 84 0),128238742),((.product 87 61),41872301),((.product 85 84),26603948),((.product 88 27),4016480),((.product 88 36),3401780),((.product 97 34),16887724),((.product 88 16),3401780),((.product 88 34),21783291),((.product 97 43),31847625),((.product 88 43),10033489),((.product 88 42),1072971),((.product 88 28),8834934),((.product 85 16),13741518),((.product 85 43),8158544),((.product 43 34),17877853),((.product 47 43),14395435),((.product 43 43),9552745)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨10656,6,249914995,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,8,103638218,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨95,11,101870112,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10289,7,331360082,⟨2,[(100,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨14385,7,123383203,⟨2,[(100,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14387,2,89833390,⟨2,[(100,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 34 25),1305678),((.product 99 25),19928596),((.product 99 32),2393744),((.product 68 43),23049983),((.product 68 47),2206732),((.product 68 22),29595376),((.product 68 16),476029),((.product 87 84),17970078),((.product 87 86),34614077),((.product 85 51),25467528),((.product 84 66),86589595),((.product 85 54),41652499),((.product 61 0),80958858),((.product 86 66),10029539),((.product 100 0),162427746),((.product 95 88),24105640),((.product 88 62),97850434),((.product 88 75),7281962),((.product 70 47),28881333),((.product 70 34),8928936),((.product 85 52),41652499),((.product 85 58),41652499),((.product 67 1),53927236),((.product 88 76),52198657),((.product 86 82),76803171),((.product 82 78),99149949),((.product 77 39),3651819),((.product 77 0),84699082),((.product 97 77),36924515),((.product 26 12),55617137),((.product 95 12),41620197),((.product 54 12),8367902),((.product 69 12),41567494),((.product 58 12),8367902),((.product 61 13),257803468),((.product 100 13),69738184),((.product 88 13),12439009),((.product 84 13),94131248),((.product 16 12),11523291),((.product 100 77),11237674),((.product 100 56),2380143),((.product 77 33),21890513),((.product 77 15),7915675),((.product 84 6),29377763),((.product 82 67),2057123),((.product 82 62),145596736),((.product 100 82),114714383),((.product 82 61),67279837),((.product 65 52),43726624),((.product 100 58),2380143),((.product 70 61),50244815),((.product 67 61),58629718),((.product 72 68),5440326),((.product 97 88),48985889),((.product 88 88),1525629),((.product 88 84),58298304),((.product 69 69),58517511),((.product 68 54),147976879),((.product 84 0),41570894),((.product 100 87),46599796),((.product 100 50),2380143),((.product 87 61),32522951),((.product 50 50),50935056),((.product 96 96),12733764),((.product 99 34),22645359),((.product 88 34),10742052),((.product 99 41),21595036),((.product 99 43),557293),((.product 88 20),511901),((.product 88 41),388856),((.product 88 43),16395954),((.product 88 24),511901),((.product 84 31),11152669),((.product 84 47),9973818),((.product 84 43),4341040),((.product 68 33),19544373),((.product 43 34),2978579),((.product 43 41),3359402)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10656,6,333333333,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10289,7,416901408,⟨2,[(101,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨14385,1,249765258,⟨2,[(101,1)]⟩,⟨2,[(100,1)]⟩⟩],[((.product 88 49),1527627),((.product 47 25),23849765),((.product 34 25),4544601),((.product 47 32),1502347),((.product 88 17),15016251),((.product 99 25),20093897),((.product 99 32),15352113),((.product 95 85),22065728),((.product 85 62),22065728),((.product 93 68),100234742),((.product 85 54),22065728),((.product 85 69),22065728),((.product 95 88),4712893),((.product 88 87),75911882),((.product 101 100),10446009),((.product 88 62),9425785),((.product 101 0),35211268),((.product 88 75),1661250),((.product 70 34),35962441),((.product 84 67),38497653),((.product 85 58),22065728),((.product 84 70),60798122),((.product 88 57),76742506),((.product 88 70),83062477),((.product 82 31),85446009),((.product 87 4),56338028),((.product 61 6),54460094),((.product 77 34),3192488),((.product 100 77),20892019),((.product 68 8),9859155),((.product 77 0),247417840),((.product 99 77),82629108),((.product 14 12),31361502),((.product 26 12),69107981),((.product 95 12),94366197),((.product 61 12),46009390),((.product 87 12),85915493),((.product 66 12),12206573),((.product 101 12),160563380),((.product 61 13),249765258),((.product 101 13),54694836),((.product 84 13),132863850),((.product 77 75),39436620),((.product 77 72),2347418),((.product 101 82),201643192),((.product 82 29),14647887),((.product 101 67),33802817),((.product 68 58),5164319),((.product 70 25),73615023),((.product 101 72),20892019),((.product 97 88),24070061),((.product 101 87),42370892),((.product 90 88),830625),((.product 69 68),179812207),((.product 68 54),5164319),((.product 84 0),11267606),((.product 87 68),30281690),((.product 68 50),5164319),((.product 85 84),67370892),((.product 99 41),8685446),((.product 88 47),55110148),((.product 88 48),15348501),((.product 88 41),1960997),((.product 47 34),9032864),((.product 47 41),7718310),((.product 47 43),18065728),((.product 25 25),1953052)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,6,304542531,⟨2,[(85,1)]⟩,⟨20,[(25,2),(26,2),(47,6),(50,10),(69,10),(88,5),(101,5)]⟩⟩,⟨10464,8,498225388,⟨2,[(84,1)]⟩,⟨20,[(25,2),(26,2),(47,6),(50,10),(69,10),(88,5),(101,5)]⟩⟩,⟨95,11,146828327,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14240,11,50403754,⟨2,[(96,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 47 30),8700258),((.product 85 15),11328935),((.product 84 29),13644010),((.product 84 33),14281421),((.product 88 14),2645250),((.product 98 25),5061155),((.product 99 25),4002802),((.product 101 32),5369892),((.product 101 30),14394391),((.product 61 46),25469517),((.product 61 20),14549260),((.product 61 48),25753875),((.product 61 23),6614478),((.product 53 43),15802751),((.product 51 47),817949),((.product 69 44),4772571),((.product 69 22),32588733),((.product 61 35),11854013),((.product 69 38),8583779),((.product 69 27),29881560),((.product 95 85),65265518),((.product 96 65),750339),((.product 96 62),17100649),((.product 84 68),192088198),((.product 85 69),51139387),((.product 88 51),36537200),((.product 97 61),17409389),((.product 88 62),10160649),((.product 88 54),17305184),((.product 85 58),2517657),((.product 26 3),13158334),((.product 33 3),8985953),((.product 61 3),112584549),((.product 18 4),733512),((.product 82 28),47182836),((.product 82 46),20337328),((.product 82 42),17580375),((.product 82 48),45022013),((.product 82 22),2357494),((.product 82 19),8629927),((.product 91 82),51863188),((.product 81 69),32793472),((.product 61 6),125177479),((.product 77 31),176270),((.product 85 77),41609796),((.product 61 8),79890597),((.product 29 9),8125640),((.product 69 10),82732503),((.product 15 12),5793097),((.product 101 12),12861273),((.product 89 12),24191345),((.product 101 11),76479453),((.product 79 9),23172026),((.product 98 9),1240942),((.product 89 9),5902596),((.product 39 9),1219599),((.product 43 9),3967332),((.product 101 8),11101847),((.product 77 33),7167018),((.product 88 79),6852892),((.product 87 82),41488754),((.product 82 33),3372535),((.product 82 29),15913251),((.product 96 3),24346672),((.product 68 58),9313737),((.product 52 51),6097997),((.product 75 50),30671268),((.product 55 14),144772),((.product 101 97),59464401),((.product 88 88),5893731),((.product 101 96),18435742),((.product 88 84),16456110),((.product 100 96),8494269),((.product 51 50),37445538),((.product 86 84),6097997),((.product 85 84),81924151),((.product 50 50),47688240),((.product 96 85),113183692),((.product 101 39),6274267),((.product 88 39),33976),((.product 84 27),37805039),((.product 88 22),8074106),((.product 101 47),18883842),((.product 98 47),7868217),((.product 99 41),11874737),((.product 101 44),31307414),((.product 88 48),2411565),((.product 88 46),3130081),((.product 96 23),99577),((.product 84 47),34663461),((.product 84 48),48707984),((.product 84 43),17492475),((.product 66 18),5955760),((.product 69 32),3207915),((.product 66 26),13007948),((.product 53 33),8136079),((.product 61 30),22821469),((.product 47 39),6798164),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),95281)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5663,6,80991736,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,459504132,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5663,8,84297521,⟨2,[(82,2),(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,2,375206612,⟨2,[(97,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 88 49),3696583),((.product 43 25),8925620),((.product 84 33),3871713),((.product 88 14),2331076),((.product 61 43),19035199),((.product 61 48),20387325),((.product 61 27),36694215),((.product 84 61),65325116),((.product 86 61),43917929),((.product 84 66),210393500),((.product 97 84),40472318),((.product 88 54),17386515),((.product 85 72),92561983),((.product 70 45),657330),((.product 70 16),5479714),((.product 70 36),2457997),((.product 85 57),69537764),((.product 92 70),7554293),((.product 85 58),34710744),((.product 96 70),6144992),((.product 67 0),190390262),((.product 88 58),11655381),((.product 88 59),11655381),((.product 33 4),3868917),((.product 82 47),24695363),((.product 82 35),20397842),((.product 90 82),32231405),((.product 87 4),10979298),((.product 86 82),7554293),((.product 83 0),117166975),((.product 97 4),85551541),((.product 72 4),3305785),((.product 58 4),46513545),((.product 61 60),69421488),((.product 78 57),6379017),((.product 82 81),50542010),((.product 85 56),136479913),((.product 70 8),160153956),((.product 82 8),118429826),((.product 82 9),23844042),((.product 61 12),194617830),((.product 75 12),64462810),((.product 57 12),97753214),((.product 70 12),73427875),((.product 56 12),46048439),((.product 55 13),16528926),((.product 84 12),92085839),((.product 96 12),24802955),((.product 77 57),58083793),((.product 56 55),21487603),((.product 88 8),36456430),((.product 96 7),23130929),((.product 82 58),55727354),((.product 88 4),67143559),((.product 82 69),115004820),((.product 96 4),1546183),((.product 20 4),6280992),((.product 58 55),21487603),((.product 55 52),21487603),((.product 97 57),61320401),((.product 69 57),64462810),((.product 70 61),204221680),((.product 67 61),115182513),((.product 70 30),6137044),((.product 70 49),11313557),((.product 97 55),94261975),((.product 69 55),4958678),((.product 55 51),21487603),((.product 84 1),9207186),((.product 88 0),99282939),((.product 88 84),110253039),((.product 85 0),5552571),((.product 61 53),150413223),((.product 96 84),17355372),((.product 85 84),131346820),((.product 88 36),1146227),((.product 88 19),1822751),((.product 84 34),43794146),((.product 84 47),17507120),((.product 97 25),47099),((.product 61 33),24462810),((.product 61 29),6625914)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1870 (.cut 10929 (.normal d0) (.cut 10417 (.normal d1) (.cut 14387 (.normal d2) (.cut 14385 (.normal d3) (.normal d4))))) (.normal d5))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1870)).push (cutRow 10929))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 54 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 54 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 54 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 54 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (cutRow 14387))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 14387))).push (cutRow 14385))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (cutRow 1870)).push (flip (cutRow 10929))).push (flip (cutRow 10417))).push (flip (cutRow 14387))).push (flip (cutRow 14385)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(base.push (flip (cutRow 1870)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩),p5⟩)
end H14Root10400.C085

namespace H14ResourceBA447
open H14Moment H14Packet H14Detailed
private def base:Rows:=((((#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416)]).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Packet.flip (H14Detailed.cutRow 2103))).push (H14Packet.flip (H14Detailed.cutRow 14704))
set_option maxRecDepth 16384 in
private def tree:Chart:=(Chart.cut 2101 (Chart.cut 14387 H14Root10400.C073.tree (Chart.cut 15154 H14Root10400.C074.tree (Chart.cut 14898 H14Root10400.C075.tree H14Root10400.C076.tree))) (Chart.cut 2655 H14Root10400.C077.tree (Chart.cut 3423 H14Root10400.C078.tree (Chart.cut 3679 H14Root10400.C079.tree (Chart.cut 2911 H14Root10400.C080.tree (Chart.cut 3919 H14Root10400.C081.tree (Chart.cut 15155 H14Root10400.C082.tree (Chart.cut 16288 H14Root10400.C083.tree (Chart.cut 2143 H14Root10400.C084.tree H14Root10400.C085.tree)))))))))
set_option maxRecDepth 16384 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C073.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C074.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C075.checked,H14Root10400.C076.checked⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C077.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C078.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C079.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C080.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C081.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C082.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C083.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C084.checked,H14Root10400.C085.checked⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end H14ResourceBA447

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:H14ResourceBA447.base=((((baseOf 10400).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Packet.flip (H14Detailed.cutRow 2103))).push (H14Packet.flip (H14Detailed.cutRow 14704)):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:∀w:Wt 14,Region 10400 w→side 5919 false w→side 10656 true w→side 2103 false w→side 14704 false w→ErdosPhysicalShrink25.Sol (mat false) w:=by
 intro w h h0 h1 h2 h3
 apply convert
 apply H14Detailed.chartSound H14ResourceBA447.tree H14ResourceBA447.base H14ResourceBA447.checked w h.1.1
 · rw[baseEq];exact pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ false w h0)) _ (massSide ⟨10656,by decide⟩ true w h1)) _ (massSide ⟨2103,by decide⟩ false w h2)) _ (massSide ⟨14704,by decide⟩ false w h3)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1.H4:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4.Actual.closed
