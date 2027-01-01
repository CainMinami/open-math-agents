import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib
/-
Exact terminal BB of the original 357-cell mask-10400 numerical chart.
All coefficient identities, row/capacity inequalities, and physical half
conclusions are replayed in the Lean kernel on explicit integer data. This
uses only the immediate reduction and Mathlib; other spectral cases are
not assumed or claimed. Credits @damred for the independently certified
chart and Javier Nunez Gallego-Albertos for prior spectral class results.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1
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


namespace H14Lane4Cert
open H14Packet H14Detailed
private def base:Rows:=((((H14ProfileBridge42.baseOf 10400).push (H14Detailed.cutRow 5919)).push (H14Packet.flip (H14Detailed.cutRow 11169))).push (H14Detailed.cutRow 15264))
private def d0:H14Detailed.Data:=⟨[⟨1230,0,6916712216600,⟨2,[(88,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨1486,0,1097240759528400,⟨2,[(88,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨4915,10,174486225570500,⟨2,[(51,2),(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5663,6,1345881377480200,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10400,6,7389065334415850,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,4243611582051600,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10460,10,1828734599214000,⟨2,[(87,1)]⟩,⟨2,[(53,2),(86,1)]⟩⟩,⟨10656,6,4684062806503350,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10912,0,12058112667056000,⟨2,[(86,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨11168,0,3303460224401600,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14496,6,2845725837357200,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14784,5,1013649082678450,⟨2,[(79,2),(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15152,0,707235371577800,⟨2,[(82,2),(86,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨15264,0,3616128459245550,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 2 46),112462264372650),((.product 11 86),4954027898341800),((.product 12 87),793505346739400),((.product 16 61),37017172120580),((.product 16 83),306118390509720),((.product 17 88),22189528744270),((.product 18 53),159149454587670),((.product 18 61),36234787311940),((.product 20 53),78300466614080),((.product 20 57),379757607944990),((.product 21 30),9221442779510),((.product 21 33),41435488314520),((.product 21 88),92310736134285),((.product 22 83),330521609521200),((.product 23 41),35559130191134),((.product 25 25),27044134122520),((.product 25 43),7774037448276),((.product 25 45),51861988890858),((.product 25 47),94684358329506),((.product 25 86),43695254195525),((.product 26 53),361582575653620),((.product 26 57),239761625890440),((.product 28 53),193879702370350),((.product 28 57),71084112005350),((.product 28 61),369476500543430),((.product 28 83),191316505591150),((.product 29 82),123842991615310),((.product 30 47),16247171564770),((.product 31 82),44920758597410),((.product 32 53),74623104504240),((.product 32 61),259309944454290),((.product 33 47),20517016423192),((.product 35 53),509355064126420),((.product 35 57),266803795961450),((.product 35 61),253923718635660),((.product 37 57),46107213897550),((.product 37 83),215719724602630),((.product 38 82),570116439034690),((.product 40 61),78535609787190),((.product 40 82),16461975157110),((.product 41 86),541217651804235),((.product 42 53),74623104504240),((.product 42 59),75489004514480),((.product 43 47),98637810394492),((.product 44 44),1943770778344),((.product 44 48),64413456056966),((.product 45 82),425677771610720),((.product 45 86),127532552905695),((.product 46 82),68353992857370),((.product 47 47),62691904041270),((.product 49 53),113513113202420),((.product 49 83),64605775134530),((.product 53 87),115268034743875),((.product 54 83),208105065652850),((.product 56 79),31202794445200),((.product 57 60),10326359816050),((.product 57 84),404400008744900),((.product 77 86),1544689439249025)]⟩
private def z0:Rows:=((base.push (cutRow 10460)).push (cutRow 1486))
private def d1:H14Detailed.Data:=⟨[⟨1358,7,303099038112500,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1823,5,82666577940700,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨1823,6,148469484467800,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨2977,13,378373964016100,⟨2,[(69,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨4899,10,106473407137000,⟨2,[(51,2),(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨4915,10,261940771209000,⟨2,[(51,2),(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5903,5,58807632218500,⟨2,[(84,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5919,6,16310294091800,⟨2,[(84,1)]⟩,⟨6,[(43,1)]⟩⟩,⟨10400,6,897801896541500,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,611919006829600,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10460,10,279568560986900,⟨2,[(87,1)]⟩,⟨2,[(51,2),(86,1)]⟩⟩,⟨11168,0,1274620233179000,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14496,6,339108902129100,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,448123322381100,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14897,7,254593407405300,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨15264,0,208510686612600,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 4 43),60041202144800),((.product 6 61),316583554105000),((.product 8 67),409982805855700),((.product 8 69),888942723574400),((.product 8 89),4747964359100),((.product 11 55),234476598866600),((.product 11 59),80198340011300),((.product 11 86),94238572731750),((.product 11 89),49083372175200),((.product 12 61),68541391529300),((.product 12 77),516377197352400),((.product 12 78),616148223065100),((.product 12 87),225948495588450),((.product 13 53),65084180193500),((.product 14 82),19348288794960),((.product 16 82),1814499634160),((.product 17 69),49083372175200),((.product 18 57),13904712649420),((.product 21 86),35160904295450),((.product 22 83),29071594617340),((.product 22 88),15409785052730),((.product 23 61),1824613441660),((.product 24 53),21446097902500),((.product 25 25),1374597054028),((.product 25 43),1789173668300),((.product 25 89),31540172022900),((.product 26 57),21446097902500),((.product 26 88),317961490820),((.product 28 61),14408096393520),((.product 28 88),9016889106480),((.product 29 61),9816674435040),((.product 30 88),2402424387670),((.product 31 88),14582157267700),((.product 33 57),62448180379280),((.product 33 88),10353714162300),((.product 34 79),10959266487140),((.product 35 61),7992060993380),((.product 35 82),47378939192100),((.product 36 82),35166035549100),((.product 37 57),21446097902500),((.product 37 82),12564260833240),((.product 37 83),24453811952340),((.product 42 79),1142592052100),((.product 44 61),10991340994720),((.product 44 79),4222024867000),((.product 45 82),54676591635340),((.product 46 86),859336688350),((.product 47 47),6159189673052),((.product 48 83),13795754241400),((.product 49 79),15787417443260),((.product 53 54),204336443433500),((.product 53 84),213969029210550),((.product 53 86),134186985334200),((.product 53 87),53615244756250),((.product 55 77),26941070027700),((.product 57 69),16411031265700),((.product 57 84),209656443731950),((.product 58 79),121484975214900),((.product 59 78),199370220975600),((.product 61 87),16040088500350),((.product 77 86),761773906647800),((.product 80 86),59849276883600),((.product 81 86),7181871454450),((.product 83 87),72286944269950),((.product 85 89),137683000430175),((.product 86 88),9348123608725),((.product 87 89),13913170403050)]⟩
private def z1:Rows:=(((base.push (cutRow 10460)).push (flip (cutRow 1486))).push (cutRow 1358))
private def d2:H14Detailed.Data:=⟨[⟨1102,8,56885926517200,⟨2,[(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1356,1,310029096875650,⟨2,[(57,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4915,10,339990847602150,⟨2,[(51,2),(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5214,0,42054648337900,⟨2,[(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5214,11,7425745216900,⟨2,[(85,1)]⟩,⟨2,[(77,2),(89,1)]⟩⟩,⟨5452,1,119389472073250,⟨2,[(57,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,9741228864200,⟨2,[(84,1)]⟩,⟨6,[(44,1)]⟩⟩,⟨5964,1,21637206155650,⟨2,[(57,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,431783412233450,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,60138352305250,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10417,1,48759396387250,⟨2,[(89,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨10432,5,301568753345800,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10444,10,87235380957850,⟨2,[(87,1)]⟩,⟨2,[(51,2),(86,1)]⟩⟩,⟨10460,10,141026678228900,⟨2,[(87,1)]⟩,⟨2,[(51,2),(86,1)]⟩⟩,⟨10656,6,131328829721350,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,8,220198210248450,⟨2,[(89,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10929,1,77578534279250,⟨2,[(89,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨11168,0,214175799705200,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14513,1,120472879670600,⟨2,[(89,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨14544,5,244315047224650,⟨30,[(24,2),(39,2),(44,4),(48,2),(84,5),(85,5),(87,5),(89,10)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,1,335368155763200,⟨2,[(86,1)]⟩,⟨2,[(57,2),(89,1)]⟩⟩],[((.product 3 85),7469899728800),((.product 7 37),2614791816250),((.product 15 82),34357399485450),((.product 17 34),5955103018912),((.product 17 69),30471439553220),((.product 17 84),21139492943620),((.product 17 87),746989972880),((.product 18 57),6270907388100),((.product 19 41),5599591496078),((.product 19 57),1418582539870),((.product 19 77),17330009431790),((.product 19 85),18395447891610),((.product 20 53),38723834002800),((.product 21 34),959068200514),((.product 21 67),36200642004860),((.product 21 69),3455580579010),((.product 21 86),990743530740),((.product 22 48),285887625400),((.product 23 53),15694101970730),((.product 23 57),12452840896700),((.product 23 88),2037586009785),((.product 23 89),3715006671915),((.product 24 79),4176248175140),((.product 24 83),305691662140),((.product 24 88),1493979945760),((.product 25 33),721103620294),((.product 25 61),19510028925530),((.product 26 61),15258536554840),((.product 27 77),16119835986510),((.product 28 61),11857912551050),((.product 30 89),1312252198100),((.product 31 61),15038350556620),((.product 31 83),4723089680660),((.product 31 89),13601807089785),((.product 34 44),5547741048200),((.product 34 61),12394955064020),((.product 34 79),9722755926010),((.product 35 61),28610429051650),((.product 35 82),45922072854540),((.product 39 85),2879373645200),((.product 39 89),2136799123510),((.product 40 57),14461728986900),((.product 40 82),1838636847220),((.product 41 86),14879116644360),((.product 42 59),29532575850840),((.product 42 79),10222524881790),((.product 42 86),4126197224790),((.product 44 79),11278366725410),((.product 44 87),3702678955020),((.product 45 86),5402219100715),((.product 46 83),17043038230280),((.product 53 84),15327591650850),((.product 55 57),41539527136200),((.product 55 89),55744376320750),((.product 57 60),64838745205700),((.product 61 84),9494987202400),((.product 66 89),43119444353800),((.product 67 85),63120597693200),((.product 69 88),24185536642625),((.product 70 88),6614334731425),((.product 77 86),64935238049325),((.product 80 85),104615093696200)]⟩
private def z2:Rows:=(((base.push (cutRow 10460)).push (flip (cutRow 1486))).push (flip (cutRow 1358)))
private def d3:H14Detailed.Data:=⟨[⟨1823,5,189547860,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨1823,6,251847700,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨4915,3,439756800,⟨2,[(51,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5214,0,5035840,⟨2,[(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5903,5,8324250,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,189331800,⟨2,[(84,1)]⟩,⟨6,[(44,1)]⟩⟩,⟨10400,6,700918670,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,276543460,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,234137370,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,56041660,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,853494800,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11460,3,311614760,⟨2,[(89,1)]⟩,⟨2,[(51,2),(86,1)]⟩⟩,⟨11476,3,82338160,⟨2,[(89,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14752,6,318993450,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,0,746335720,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 4 47),61043530),((.product 4 89),162074220),((.product 6 61),232718050),((.product 8 67),480271140),((.product 8 69),1078808410),((.product 8 82),175261910),((.product 9 47),62566060),((.product 11 59),174957210),((.product 12 18),60586670),((.product 12 54),273690210),((.product 12 77),33222630),((.product 12 78),191641220),((.product 13 57),94718800),((.product 14 82),33422322),((.product 15 82),76602300),((.product 16 83),18542098),((.product 17 59),6021524),((.product 17 69),10916580),((.product 17 75),10916580),((.product 21 82),30867312),((.product 21 86),9318930),((.product 22 82),16325318),((.product 23 61),5754378),((.product 24 57),18637860),((.product 25 25),7455144),((.product 27 57),15387972),((.product 27 61),2183316),((.product 32 61),1916170),((.product 33 61),267146),((.product 33 82),41506150),((.product 34 57),28004308),((.product 34 79),2183316),((.product 35 82),31712486),((.product 37 82),11438996),((.product 38 57),11190504),((.product 41 86),27422390),((.product 42 59),991676),((.product 44 79),42578506),((.product 44 83),7425590),((.product 45 82),37139518),((.product 46 59),23094420),((.product 48 57),18128116),((.product 48 83),20691950),((.product 53 56),30107620),((.product 53 69),124122790),((.product 53 75),124122790),((.product 53 77),167789110),((.product 53 88),74299035),((.product 57 69),170129160),((.product 57 74),37236780),((.product 57 84),240857960),((.product 59 77),85261020),((.product 59 81),13304210),((.product 61 84),5382105),((.product 77 86),127561230),((.product 79 89),46355245),((.product 80 86),535242080),((.product 82 85),24484160)]⟩
private def z3:Rows:=(((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (cutRow 11476))
private def d4:H14Detailed.Data:=⟨[⟨1823,5,218629931730,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1823,6,56992203790,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1827,7,248772749700,⟨2,[(87,1)]⟩,⟨2,[(82,2),(91,1)]⟩⟩,⟨4915,10,58975874140,⟨2,[(51,2),(86,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5903,5,78905092250,⟨2,[(84,1)]⟩,⟨20,[(15,2),(43,2),(44,4),(48,2),(84,5),(90,5)]⟩⟩,⟨5903,6,156917422110,⟨2,[(84,1)]⟩,⟨20,[(15,2),(43,4),(44,2),(47,2),(84,5),(90,5)]⟩⟩,⟨10400,6,653188112630,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,385153730630,⟨20,[(15,2),(43,4),(44,2),(47,2),(84,5),(90,5)]⟩,⟨2,[(84,1)]⟩⟩,⟨10444,4,152511745360,⟨2,[(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10444,10,177948839900,⟨2,[(91,1)]⟩,⟨2,[(51,2),(86,1)]⟩⟩,⟨10656,6,205494363250,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,863548897660,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14428,7,82941817460,⟨2,[(82,2),(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14528,5,102221936660,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,112739220810,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,0,451452653920,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 2 61),32967062000),((.product 2 91),59222218550),((.product 3 79),131868248000),((.product 7 43),45459400360),((.product 7 90),19608185920),((.product 8 59),6010350640),((.product 8 66),313247130810),((.product 8 67),400639459200),((.product 8 69),505946142910),((.product 9 17),6593412400),((.product 11 59),104794840040),((.product 11 89),62928948680),((.product 12 90),117380769870),((.product 18 91),4605719822),((.product 21 82),14378371708),((.product 21 91),7115150883),((.product 22 82),7069327758),((.product 24 83),17346616820),((.product 25 61),9540879654),((.product 25 87),34449448602),((.product 25 91),16905957624),((.product 26 61),3675545986),((.product 27 57),19717428904),((.product 27 87),11791125718),((.product 28 61),4816777288),((.product 29 82),25682070164),((.product 30 82),8021725756),((.product 33 57),28986617970),((.product 33 91),536336136),((.product 34 57),30586753370),((.product 35 57),14504329294),((.product 35 61),3675545986),((.product 35 82),354540960),((.product 37 82),52405041730),((.product 37 91),8240863754),((.product 38 57),2958407572),((.product 38 82),33349254960),((.product 42 59),32967062000),((.product 42 79),11672068132),((.product 42 83),17082382404),((.product 42 86),2408388644),((.product 42 87),13840889132),((.product 43 91),3518167397),((.product 44 61),66918534116),((.product 44 83),1059762484),((.product 44 87),37714048263),((.product 44 91),33377883519),((.product 45 82),30462302648),((.product 45 86),12930260776),((.product 47 82),1796916298),((.product 47 87),27017676070),((.product 47 91),16184456800),((.product 53 69),143772252680),((.product 53 75),143772252680),((.product 53 84),52994520000),((.product 53 89),16483531000),((.product 53 90),100411600560),((.product 57 66),40967739000),((.product 57 84),208549472870),((.product 57 90),55698785385),((.product 61 84),150297552910),((.product 77 86),546205305860),((.product 77 89),8957177660),((.product 77 90),34602222830),((.product 85 87),32715373130),((.product 85 91),12855139895),((.product 90 91),30818654635),((.product 91 91),133294980)]⟩
private def z4:Rows:=(((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (cutRow 2012)).push (cutRow 14540))
private def d5:H14Detailed.Data:=⟨[⟨1294,6,68023977974690,⟨2,[(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1356,1,337019569176570,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1372,1,48664322795390,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1500,1,94625396595290,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1807,5,276076058054080,⟨2,[(84,1)]⟩,⟨30,[(39,2),(44,6),(48,2),(84,5),(85,5),(90,5),(92,10)]⟩⟩,⟨1823,5,114762158248490,⟨2,[(84,1)]⟩,⟨160,[(22,6),(38,6),(44,26),(48,6),(49,2),(85,25),(86,25),(92,40)]⟩⟩,⟨5964,1,207884408454080,⟨2,[(57,2),(86,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10400,6,566813588815230,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,69640014137510,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10417,1,155869368558300,⟨2,[(92,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨10432,5,254263619916350,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,1,292901669111250,⟨2,[(86,1)]⟩,⟨2,[(57,2),(92,1)]⟩⟩,⟨10656,6,375285854243080,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,8,161627805626680,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10929,1,153364681890190,⟨2,[(92,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨11168,0,699798681573400,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14385,1,155178501240500,⟨2,[(92,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14512,6,284131113606480,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,169911438589470,⟨160,[(22,6),(38,6),(44,26),(48,6),(49,2),(85,25),(86,25),(92,40)]⟩,⟨2,[(84,1)]⟩⟩,⟨14544,5,94148579488760,⟨30,[(39,2),(44,6),(48,2),(84,5),(85,5),(90,5),(92,10)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,1,152035044799640,⟨2,[(86,1)]⟩,⟨2,[(57,2),(92,1)]⟩⟩,⟨15025,6,11802306179750,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,1,344172223083620,⟨2,[(86,1)]⟩,⟨2,[(57,2),(92,1)]⟩⟩],[((.product 7 85),55350288915075),((.product 8 67),761619037402870),((.product 8 70),21933522147790),((.product 13 53),467635630064860),((.product 17 66),4011189718316),((.product 17 70),31673694676468),((.product 17 84),48141196882396),((.product 17 86),79382767922),((.product 17 87),5400551562276),((.product 19 78),6243625455700),((.product 19 80),9744167718108),((.product 19 92),10283947520699),((.product 20 61),7368835051032),((.product 21 55),2063158222646),((.product 21 66),10767442203012),((.product 21 70),64237294432362),((.product 21 91),15027758568209),((.product 24 79),17023894308816),((.product 26 61),4990240308308),((.product 27 53),19461021253654),((.product 27 82),28034768078388),((.product 28 61),7929491801698),((.product 29 53),3963883621014),((.product 29 61),12232201748680),((.product 29 83),28034768078388),((.product 30 92),20011572758312),((.product 31 53),5635419850296),((.product 31 85),20172683962893),((.product 31 92),25339459405221),((.product 34 61),6708163822590),((.product 35 61),4748408057812),((.product 35 82),10072509062436),((.product 36 61),27460619246074),((.product 38 83),2736644104108),((.product 40 53),2629779072358),((.product 40 57),10133667828668),((.product 40 83),6115926152514),((.product 41 55),44532355227032),((.product 42 55),59350799906956),((.product 46 79),59661411262450),((.product 46 83),24791730198810),((.product 47 82),25169049368348),((.product 48 75),51839396000302),((.product 53 88),16551439860155),((.product 55 85),32175776625275),((.product 57 59),41588973935100),((.product 57 63),74265543696760),((.product 57 89),29376313138890),((.product 57 90),30291161588110),((.product 61 84),212629337395600),((.product 61 90),37997910725450),((.product 67 85),25833877211640),((.product 69 79),376793694770710),((.product 75 85),39913142077220),((.product 77 86),228982374104660),((.product 78 90),140160927660260),((.product 84 85),19243960978220),((.product 85 89),20428310130485),((.product 89 92),20428310130485)]⟩
private def z5:Rows:=((((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (cutRow 2012)).push (flip (cutRow 14540))).push (cutRow 15025))
private def d6:H14Detailed.Data:=⟨[⟨1358,9,813124261633400,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,5,1812280388420750,⟨2,[(84,1)]⟩,⟨40,[(44,8),(48,2),(72,10),(84,5),(85,5),(86,5),(90,5),(93,10)]⟩⟩,⟨1823,5,2097063307833650,⟨2,[(84,1)]⟩,⟨230,[(22,6),(38,6),(44,40),(48,6),(49,4),(85,35),(86,50),(93,50)]⟩⟩,⟨1823,6,730156313237100,⟨2,[(84,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1884,1,120786760805050,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1996,1,2793451042952500,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5964,1,2793451042952500,⟨2,[(82,2),(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10400,6,6220619986772400,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,2083291233994100,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10417,1,6323217120058850,⟨2,[(93,1)]⟩,⟨2,[(82,2),(90,1)]⟩⟩,⟨10432,5,4914830166424150,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,1886786195994400,⟨30,[(14,2),(44,6),(48,2),(90,5),(91,5),(93,5)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,3687162488723150,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,7696082801648850,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14385,1,1171298016712050,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14496,6,3745475552475350,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,1,3389382098200750,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14528,5,128430708116900,⟨230,[(22,6),(38,6),(44,40),(48,6),(49,4),(85,35),(86,50),(93,50)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,1,8699728346911500,⟨2,[(86,1)]⟩,⟨2,[(57,2),(93,1)]⟩⟩],[((.product 4 58),154555338923300),((.product 4 85),1059948894987850),((.product 7 85),2540684187287800),((.product 8 70),9664563076271050),((.product 11 55),309520388343450),((.product 11 86),176769909381150),((.product 11 92),2717454096668950),((.product 12 93),214708957513800),((.product 14 61),57845366048360),((.product 14 82),143672967777620),((.product 17 33),6411744347448),((.product 17 34),49540631932324),((.product 19 77),530259518893130),((.product 20 53),373943566452210),((.product 20 57),234208727560780),((.product 20 61),707708705993830),((.product 21 69),174212294342850),((.product 21 70),534933533691570),((.product 21 86),52486583160095),((.product 21 87),9587260174290),((.product 21 89),17380836285620),((.product 21 90),76683895676965),((.product 24 79),227314098227240),((.product 25 84),613772018017590),((.product 26 61),57845366048360),((.product 26 82),31564995102650),((.product 27 57),350596856963940),((.product 27 82),272654539236790),((.product 28 53),502259508776220),((.product 28 57),15587152222660),((.product 29 61),91729638108030),((.product 29 82),51242477388320),((.product 29 83),392476254606290),((.product 32 53),286010651653750),((.product 33 57),126387698241210),((.product 35 53),223336541970830),((.product 35 82),196726263902920),((.product 36 61),199571868536270),((.product 36 82),305811960262620),((.product 38 53),144729695800040),((.product 38 82),265443124235270),((.product 40 53),134193271005350),((.product 40 79),242901250449900),((.product 41 86),834863959140475),((.product 42 79),655174653047190),((.product 42 86),319796320280635),((.product 42 90),235328441268195),((.product 42 92),47680664891515),((.product 45 82),503406378162380),((.product 45 85),138278305503950),((.product 46 82),321108428873180),((.product 46 92),62858135487000),((.product 48 91),7793576111330),((.product 48 93),20689436892720),((.product 49 57),139829125953830),((.product 49 83),103356185448370),((.product 53 70),590603508086200),((.product 69 79),1957038492498500),((.product 75 79),3270910452571400),((.product 78 90),682867514078025),((.product 79 80),184898309753850)]⟩
private def z6:Rows:=(((((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (cutRow 2012)).push (flip (cutRow 14540))).push (flip (cutRow 15025))).push (cutRow 14513))
private def d7:H14Detailed.Data:=⟨[⟨1823,5,4098575400,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨5903,5,6170156700,⟨2,[(84,1)]⟩,⟨20,[(15,2),(44,6),(47,2),(84,5),(90,5)]⟩⟩,⟨5903,6,1683473400,⟨2,[(84,1)]⟩,⟨20,[(15,2),(43,4),(44,2),(47,2),(84,5),(90,5)]⟩⟩,⟨10400,6,13455829800,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,10936496450,⟨20,[(15,2),(44,6),(47,2),(84,5),(90,5)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,25603794750,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14496,6,911270350,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,5831653250,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,0,24448255150,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 4 48),73370550),((.product 4 87),684148475),((.product 7 42),373823720),((.product 7 86),911270350),((.product 7 87),552258675),((.product 8 33),4033299570),((.product 8 34),2390441100),((.product 8 66),14173554400),((.product 8 69),9150936500),((.product 8 82),3218440200),((.product 8 93),15769391625),((.product 9 57),2132610700),((.product 12 54),7853630100),((.product 12 56),3099384050),((.product 12 58),6227869000),((.product 12 77),14585371350),((.product 12 78),7912563300),((.product 12 90),3414426925),((.product 15 53),397408490),((.product 15 82),555948510),((.product 17 69),44050890),((.product 18 82),104897770),((.product 18 83),636087360),((.product 21 69),176203560),((.product 21 82),499628840),((.product 22 83),1091723150),((.product 24 57),119047780),((.product 25 25),133382188),((.product 25 43),110882738),((.product 25 47),589414596),((.product 26 61),896508110),((.product 28 61),44050890),((.product 29 82),220903470),((.product 32 61),44050890),((.product 33 57),72709430),((.product 33 83),487721310),((.product 34 57),239457340),((.product 35 61),87170320),((.product 35 82),546055690),((.product 36 83),340735600),((.product 37 83),1091723150),((.product 38 57),222659400),((.product 38 61),853388680),((.product 39 53),44050890),((.product 39 57),26253590),((.product 39 83),562818620),((.product 43 47),42207354),((.product 44 93),110127225),((.product 46 83),443670420),((.product 47 47),132292768),((.product 47 48),23422626),((.product 48 48),219636440),((.product 49 53),157740970),((.product 50 53),3329897400),((.product 53 60),3329897400),((.product 53 84),98084475),((.product 53 90),2768597150),((.product 57 60),602047800),((.product 57 76),83989700),((.product 57 84),6170441500),((.product 57 90),1688587825),((.product 77 86),15789674175),((.product 77 90),442131450),((.product 78 88),668667150),((.product 80 86),8125552175)]⟩
private def z7:Rows:=(((((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (cutRow 2012)).push (flip (cutRow 14540))).push (flip (cutRow 15025))).push (flip (cutRow 14513)))
private def d8:H14Detailed.Data:=⟨[⟨1055,6,96384800377700,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1823,5,1104474981960300,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨1996,1,641363411670600,⟨2,[(88,1)]⟩,⟨4,[(82,2),(90,1),(91,1)]⟩⟩,⟨1996,4,483051594109600,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5919,5,225115352969200,⟨2,[(84,1)]⟩,⟨6,[(44,1)]⟩⟩,⟨5964,1,899299652811000,⟨2,[(57,2),(86,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10400,6,2236017356812700,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,450472332072100,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10417,1,1277411678797000,⟨2,[(91,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨10432,5,210938303528500,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,649867293177600,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,1699587845501400,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14385,1,884866076697600,⟨4,[(82,2),(90,1),(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14512,6,152906259298300,⟨2,[(85,1),(86,1),(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,342114415391100,⟨2,[(79,2),(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,0,276537020605800,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨15264,1,1708628894133300,⟨2,[(86,1)]⟩,⟨2,[(57,2),(91,1)]⟩⟩],[((.product 0 77),839921421917500),((.product 2 90),70098335526150),((.product 7 85),31700301742700),((.product 8 34),18398361595560),((.product 8 67),2488740183110000),((.product 8 70),772573002432900),((.product 11 19),145731554984060),((.product 11 86),261135069084850),((.product 14 61),53442370024340),((.product 14 83),46139079046800),((.product 16 82),72230675244240),((.product 17 69),36574558915480),((.product 17 84),72275102075820),((.product 17 85),10528834775830),((.product 19 88),46426283235620),((.product 20 61),69857425284600),((.product 21 69),44432010831860),((.product 21 85),26992321043160),((.product 22 90),14019667105230),((.product 24 53),53458065724120),((.product 24 79),154750759639500),((.product 24 88),34029266852230),((.product 25 25),24861448614480),((.product 25 61),14583445051980),((.product 25 86),13048917275070),((.product 26 61),25767841415400),((.product 27 53),20785332893840),((.product 27 82),167445268879820),((.product 28 61),53442370024340),((.product 32 79),27263474308980),((.product 33 53),95755598613620),((.product 34 53),74243398617960),((.product 35 61),25767841415400),((.product 36 61),10402964564480),((.product 36 90),29648079784770),((.product 38 53),53458065724120),((.product 38 82),110549451958780),((.product 39 53),47432053923960),((.product 39 57),12591931815500),((.product 40 79),80375193991540),((.product 40 83),28236486601160),((.product 41 55),71152345330580),((.product 41 86),24184986062240),((.product 41 88),27371177499720),((.product 42 79),5236255410080),((.product 42 86),117622992432180),((.product 44 90),33157233649360),((.product 45 61),10310344167580),((.product 47 47),15407848977284),((.product 47 82),1010477353300),((.product 47 90),127790145689010),((.product 48 66),13173264398820),((.product 49 57),34465082920900),((.product 57 60),161363458474700),((.product 61 84),98518710613300),((.product 65 83),406741031418600),((.product 69 79),112023959664800),((.product 75 79),772963507444800),((.product 77 83),746319128409900),((.product 80 85),118968416001950),((.product 83 83),25861454788000),((.product 85 86),14676998131850),((.product 85 88),72591445062975),((.product 85 90),129213951821950),((.product 86 87),40340864618675),((.product 87 88),30398034541225),((.product 90 90),28793390532775)]⟩
private def z8:Rows:=(((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (flip (cutRow 2012))).push (cutRow 10417))
private def d9:H14Detailed.Data:=⟨[⟨1823,5,1306153300,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨1996,4,4124898800,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨2977,13,1082801000,⟨2,[(69,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5214,0,103152600,⟨2,[(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5919,5,3798393900,⟨2,[(84,1)]⟩,⟨6,[(44,1)]⟩⟩,⟨10400,6,14849756200,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,16253436700,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨15264,0,11074168500,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 1 86),485606350),((.product 2 88),228062450),((.product 2 91),201584550),((.product 4 59),1082801000),((.product 6 61),2417713900),((.product 8 31),1054591020),((.product 8 34),61183380),((.product 8 67),3650574000),((.product 8 69),15442733000),((.product 8 85),786312600),((.product 8 91),3673997350),((.product 11 91),278970750),((.product 12 59),223352300),((.product 12 60),3534224600),((.product 12 88),438005350),((.product 15 53),59061360),((.product 18 83),127724920),((.product 21 90),71333120),((.product 21 91),54140050),((.product 22 82),470722980),((.product 22 83),75493020),((.product 23 90),85929400),((.product 24 79),31392580),((.product 24 90),108280100),((.product 25 43),105414812),((.product 25 47),62810384),((.product 25 86),265542620),((.product 26 61),198523560),((.product 28 61),110280500),((.product 28 83),416759620),((.product 32 61),24318060),((.product 32 82),49241240),((.product 32 83),448152200),((.product 33 53),216560200),((.product 33 83),69489420),((.product 34 61),85962440),((.product 35 61),4000800),((.product 35 82),792583200),((.product 36 53),85962440),((.product 37 83),183663280),((.product 38 61),304803260),((.product 38 82),96267120),((.product 40 82),375459840),((.product 40 83),339981940),((.product 41 61),101359740),((.product 41 83),301081420),((.product 41 86),190873690),((.product 41 91),19177660),((.product 42 61),8920760),((.product 42 91),141588390),((.product 43 90),30538940),((.product 44 90),54062970),((.product 45 82),265801440),((.product 45 86),230824030),((.product 46 86),203983510),((.product 47 47),91145984),((.product 47 90),633446770),((.product 51 53),2501713700),((.product 53 84),1368504250),((.product 57 66),1082801000),((.product 57 84),2062449400),((.product 61 88),642368850),((.product 66 78),1082801000),((.product 75 79),3323562000),((.product 77 86),10535396450),((.product 78 78),1082801000),((.product 85 91),270700250),((.product 86 86),270700250),((.product 86 90),99951550),((.product 87 88),1301924950),((.product 90 90),888373075),((.product 90 91),27897075)]⟩
private def z9:Rows:=(((((base.push (flip (cutRow 10460))).push (cutRow 1996)).push (flip (cutRow 11476))).push (flip (cutRow 2012))).push (flip (cutRow 10417)))
private def d10:H14Detailed.Data:=⟨[⟨1118,0,68208850,⟨2,[(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1823,5,897475750,⟨2,[(84,1)]⟩,⟨2,[(79,2),(86,1)]⟩⟩,⟨1868,7,970421500,⟨2,[(57,2),(86,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1988,3,946199650,⟨2,[(58,2),(86,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5407,6,1138699800,⟨2,[(84,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10291,7,719973800,⟨2,[(88,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨10400,6,1927424650,⟨6,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,1328047050,⟨6,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,814630150,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,3126326000,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14387,7,918097000,⟨2,[(88,1)]⟩,⟨2,[(57,2),(86,1)]⟩⟩,⟨14496,6,54732000,⟨2,[(86,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,0,2707412800,⟨2,[(86,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 0 77),336222900),((.product 2 53),337363950),((.product 4 87),93881625),((.product 6 61),752227850),((.product 8 67),2197305950),((.product 8 69),689617750),((.product 8 70),2430218650),((.product 9 79),782142850),((.product 10 82),153751150),((.product 11 55),291513000),((.product 11 86),1067072425),((.product 12 54),1336823000),((.product 12 77),403695000),((.product 12 88),408142650),((.product 16 83),65136040),((.product 18 61),451710),((.product 18 86),8605020),((.product 19 88),942030),((.product 20 61),36086930),((.product 21 23),52311418),((.product 21 25),45065372),((.product 23 86),88437130),((.product 24 79),195448480),((.product 25 47),25409494),((.product 25 86),55547205),((.product 26 61),17034050),((.product 28 61),67472790),((.product 29 83),304860),((.product 32 79),19809790),((.product 32 83),118531860),((.product 33 53),214549300),((.product 35 82),118836720),((.product 37 61),67021080),((.product 37 82),4900810),((.product 38 61),17485760),((.product 40 82),33387990),((.product 40 83),130312440),((.product 41 83),25924715),((.product 44 59),75806860),((.product 44 82),122542685),((.product 44 88),76081210),((.product 45 86),220874395),((.product 47 47),13313923),((.product 47 48),423763),((.product 47 88),62021380),((.product 48 88),27992730),((.product 53 69),229101400),((.product 53 72),25589350),((.product 53 84),747774350),((.product 53 85),638129275),((.product 55 78),1010334900),((.product 61 84),204311875),((.product 61 86),15726650),((.product 63 86),43025100),((.product 69 79),317102350),((.product 77 79),416151300),((.product 77 83),464560025),((.product 77 86),112768225),((.product 78 86),632656775),((.product 82 86),322316600),((.product 85 88),407162625),((.product 86 86),191698550),((.product 87 88),242605375),((.product 88 88),73818925)]⟩
private def z10:Rows:=((base.push (flip (cutRow 10460))).push (flip (cutRow 1996)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 75 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 74 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 71 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 54 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 73 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 76 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 59 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t8:H14Rich.valid 75 z8 d8=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t9:H14Rich.valid 57 z9 d9=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t10:H14Rich.valid 56 z10 d10=true:=by decide +kernel
private def tree:Chart:=(.cut 10460 (.cut 1486 (.normal d0) (.cut 1358 (.normal d1) (.normal d2))) (.cut 1996 (.cut 11476 (.normal d3) (.cut 2012 (.cut 14540 (.normal d4) (.cut 15025 (.normal d5) (.cut 14513 (.normal d6) (.normal d7)))) (.cut 10417 (.normal d8) (.normal d9)))) (.normal d10)))
set_option maxRecDepth 8192 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 75 z0 d0 t0)),(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 74 z1 d1 t1)),(decide_eq_true (H14Rich.validSound 71 z2 d2 t2))⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 54 z3 d3 t3)),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 63 z4 d4 t4)),(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 73 z5 d5 t5)),(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 76 z6 d6 t6)),(decide_eq_true (H14Rich.validSound 59 z7 d7 t7))⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(decide_eq_true (H14Rich.validSound 75 z8 d8 t8)),(decide_eq_true (H14Rich.validSound 57 z9 d9 t9))⟩)⟩)⟩),(decide_eq_true (H14Rich.validSound 56 z10 d10 t10))⟩)⟩)
end H14Lane4Cert

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1:=by
 intro w h p0 p1 p2
 apply convert
 apply H14Detailed.chartSound H14Lane4Cert.tree H14Lane4Cert.base H14Lane4Cert.checked w h.1.1
 · exact pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ true w p0)) _ (massSide ⟨11169,by decide⟩ false w p1)) _ (massSide ⟨15264,by decide⟩ true w p2)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1.Actual.closed
