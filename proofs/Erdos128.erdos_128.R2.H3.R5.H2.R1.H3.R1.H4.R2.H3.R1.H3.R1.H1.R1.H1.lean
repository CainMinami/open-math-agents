import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1
import Mathlib
/-
Exact terminal AA of the original 357-cell mask-10400 numerical chart.
All coefficient identities, row/capacity inequalities, and physical half
conclusions are replayed in the Lean kernel on explicit integer data. This
uses only the immediate reduction and Mathlib; other spectral cases are
not assumed or claimed. Credits @damred for the independently certified
chart and Javier Nunez Gallego-Albertos for prior spectral class results.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H1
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

namespace H14Root10400.C000
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(1,16383,-2,3788),(1,16383,-2,10291)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨3788,1,33978495,⟨2,[(87,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩,⟨5468,1,118279570,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10913,1,65820789,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨11169,1,129878136,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨14544,5,39913978,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14784,5,40860215,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,311913979,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4403,13,40860215,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨4915,3,44731183,⟨2,[(72,2),(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11460,3,84301075,⟨2,[(90,1)]⟩,⟨2,[(72,2),(85,1)]⟩⟩,⟨4915,13,89462366,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 84 44),4688172),((.product 61 42),13324731),((.product 61 45),266667),((.product 61 43),11294624),((.product 61 22),2313978),((.product 61 39),4559140),((.product 61 38),3346237),((.five 6085884200),344),((.five 6084711075),677),((.product 90 61),2580645),((.product 87 84),11935484),((.product 86 61),16989247),((.product 72 43),5505376),((.product 72 21),1376344),((.product 87 57),23010753),((.product 58 0),6881720),((.product 76 0),6881720),((.product 82 41),13212903),((.product 82 36),2838710),((.product 72 4),13763441),((.product 79 58),37849462),((.product 83 79),23268817),((.product 61 6),11827957),((.product 77 43),4954839),((.product 77 41),9548387),((.product 77 47),3131183),((.product 77 36),6795699),((.product 77 27),9548387),((.product 84 8),170444444),((.product 88 8),173903226),((.product 85 8),80534050),((.product 75 8),38071685),((.product 82 8),101462366),((.product 88 9),13548387),((.product 85 9),6881720),((.product 57 9),93763441),((.product 82 9),46451613),((.product 87 11),6881720),((.product 79 9),6881720),((.product 87 9),10107527),((.product 77 59),32258065),((.product 87 8),189838710),((.product 89 8),91774194),((.product 31 8),16810036),((.product 23 8),7691756),((.product 80 2),19784946),((.product 80 0),113978495),((.product 79 79),18881720),((.product 83 73),37849462),((.product 82 57),61548387),((.product 82 74),60645161),((.product 82 50),19784946),((.product 82 17),180645),((.product 82 25),3165591),((.product 84 57),7268817),((.product 88 72),6881720),((.product 72 53),43440860),((.product 69 53),33978495),((.product 54 53),9462366),((.product 86 86),8494624),((.product 88 84),20430108),((.product 84 53),53075269),((.product 84 61),51225806),((.product 61 18),6529032)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10913,1,79091638209,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨11169,1,156464583495,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14544,5,187476079741,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,167655451209,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,191130429180,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,12,39599290275,⟨2,[(86,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4403,13,178582527912,⟨2,[(90,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 61 47),10370393171),((.product 90 44),3708565923),((.product 53 22),9103320881),((.product 61 39),5480146803),((.product 61 27),1293581029),((.product 53 36),5697369390),((.five 6084321700),454545),((.product 89 53),59999999967),((.product 61 0),36357154971),((.product 72 44),2264876731),((.product 58 44),12565789793),((.product 57 21),4037073349),((.product 89 57),48887556631),((.product 87 57),9637692317),((.product 57 0),28486846918),((.product 82 44),2828948983),((.product 90 4),27485558731),((.product 82 0),73010021793),((.product 72 4),29892328506),((.product 61 5),16401714324),((.product 79 72),17162463256),((.product 82 78),12871644889),((.product 83 79),2475229072),((.product 77 21),12083739092),((.product 88 8),114462493270),((.product 77 0),13062520760),((.product 85 8),118327243592),((.product 75 8),62008085488),((.product 57 8),116211810667),((.product 76 8),46115481556),((.product 77 4),12871644889),((.product 82 8),132240036943),((.product 83 8),21066830856),((.product 80 77),12871644940),((.product 53 9),109090909096),((.product 88 9),74345099688),((.product 57 9),88905542358),((.product 82 9),68860983066),((.product 87 9),10),((.product 87 8),144906952105),((.product 31 8),11556221692),((.product 77 25),1293581037),((.product 80 0),148690199394),((.product 79 79),77524770932),((.product 83 82),25743289730),((.product 82 57),40937365914),((.product 82 71),13856000509),((.product 86 4),2074519365),((.product 90 83),5185731317),((.product 59 57),1),((.product 88 58),14946164254),((.product 58 53),6196498447),((.product 67 61),6467905142),((.product 84 57),72517924988),((.product 43 2),1),((.product 58 17),10223169222),((.product 90 55),7685913587),((.product 55 25),11461269856),((.product 90 85),3842956795),((.product 62 61),15371827187),((.product 86 86),14154993490),((.product 87 87),3217911223),((.product 90 88),21215861495),((.product 88 51),1),((.product 90 53),36042647297),((.product 84 53),25254190619),((.product 84 61),15351329893),((.product 41 0),14760700318),((.product 87 21),4114331083),((.product 87 45),2574328978),((.product 61 18),16734693869),((.product 61 15),4186565774),((.product 61 25),12280318552)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5468,1,111164955,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,186596753,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨12593,1,22850432,⟨2,[(77,2),(82,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10432,5,191828552,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,322002286,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,42088756,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4403,13,123468266,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 89 46),1432493),((.product 89 43),260549),((.product 89 47),14820711),((.product 89 34),4221624),((.product 89 22),6079867),((.product 89 39),5704914),((.product 89 27),4625774),((.product 89 86),19853619),((.product 58 46),2752358),((.product 58 42),18277851),((.product 58 40),1442457),((.product 87 58),49339561),((.product 54 2),10204058),((.product 58 0),42812318),((.product 73 3),14542031),((.product 82 46),7452619),((.product 82 41),11755240),((.product 83 43),16599134),((.product 82 48),16964086),((.product 82 47),760549),((.product 83 23),3090972),((.product 82 22),21765151),((.product 83 35),11674053),((.product 87 82),43591547),((.product 79 49),9330854),((.product 79 33),11260118),((.product 85 78),8590085),((.product 89 7),14978138),((.product 88 80),1891095),((.product 50 8),12904900),((.product 84 8),101387455),((.product 88 8),136706592),((.product 86 77),7302231),((.product 69 8),106870961),((.product 85 8),60507283),((.product 75 8),73473194),((.product 70 8),106785884),((.product 77 4),3476263),((.product 89 9),113837916),((.product 88 9),30663312),((.product 72 9),22554425),((.product 75 9),45511975),((.product 58 9),10502551),((.product 70 9),4129358),((.product 82 9),38626973),((.product 84 11),3145405),((.product 55 11),18559086),((.product 83 11),13047698),((.product 89 12),35997946),((.product 78 10),1079042),((.product 87 10),2304642),((.product 79 9),35766214),((.product 87 8),153646391),((.product 80 0),122452012),((.product 78 78),2565678),((.product 60 4),51271035),((.product 78 3),5955984),((.product 81 3),3410701),((.product 78 0),28721798),((.product 79 36),10518059),((.product 79 21),21989420),((.product 78 22),939787),((.product 81 22),300048),((.product 79 37),851971),((.product 78 47),1293375),((.product 79 45),6541920),((.product 82 73),38640982),((.product 88 83),14154788),((.product 82 18),212545),((.product 82 25),17920437),((.product 82 14),2098071),((.product 70 59),3106295),((.product 73 70),7572067),((.product 63 58),1275957),((.product 88 58),36923850),((.product 84 58),6649593),((.product 75 72),24271115),((.product 72 72),23448841),((.square #[0,12,-3,2,-5,-10,-5,1,-3,-5,8,9,6,2]),4558),((.product 85 72),37637588),((.product 88 72),10156232),((.product 84 72),49782289),((.product 89 85),25604608),((.product 69 69),1965612),((.product 69 54),10363602),((.product 54 54),1272478),((.product 84 54),27396333),((.product 86 86),7101769),((.product 89 84),26735863),((.product 84 61),37446963),((.square #[3,2,-1,-1,2,-1,-1,1,1,12,-1,1,-1,-1]),29764),((.square #[8,3,2,-6,-10,2,-6,-6,-2,1,12,1,5,4]),6575),((.square #[9,-11,-4,4,-1,0,2,3,-4,-12,-1,4,4,-6]),44352),((.square #[-12,-2,-2,7,-1,3,-2,-1,-2,-7,0,-3,0,3]),374510)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14800 (.cut 11460 (.normal d0) (.normal d1)) (.normal d2))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 14800)).push (cutRow 11460))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (cutRow 14800)).push (flip (cutRow 11460)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(base.push (flip (cutRow 14800)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),p2⟩)
end H14Root10400.C000

namespace H14Root10400.C001
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(1,16383,-2,3788),(-1,16383,2,10291),(1,16383,-2,2615)]
private def d0:H14Detailed.Data:=⟨[⟨11169,1,392043010752,⟨2,[(85,1)]⟩,⟨30,[(15,2),(21,4),(22,2),(47,2),(82,10),(84,5),(88,5),(90,5)]⟩⟩,⟨5919,6,87258064517,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,150430107526,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,32849462366,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨2611,13,12473118280,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5580,13,39784946236,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14800,5,285161290322,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩],[((.product 43 25),4408602151),((.product 88 25),2494623656),((.product 61 43),80634408602),((.product 61 47),2806451613),((.product 61 21),9817204301),((.product 61 36),8172043011),((.five 5596976700),205645),((.product 90 53),49865591398),((.product 88 53),12069892473),((.product 61 0),23064516129),((.product 90 57),52392473118),((.product 57 3),4247311828),((.product 82 22),2419354838),((.product 82 21),11612903226),((.product 90 82),14274193548),((.product 90 83),15779569893),((.product 72 4),33924731183),((.product 57 4),29193548387),((.product 59 4),23064516129),((.product 79 72),51451612905),((.product 79 58),31559139785),((.product 72 7),147258064516),((.product 89 8),203938172042),((.product 77 0),392043010755),((.product 85 8),148077956990),((.product 75 8),85295698925),((.product 59 8),83225806449),((.product 82 8),295349462372),((.product 83 8),51962365590),((.product 61 9),35537634408),((.product 57 9),51451612912),((.product 82 9),258763440858),((.product 72 12),21451612903),((.product 58 12),79032258065),((.product 43 9),76397849464),((.product 60 8),18091397849),((.product 87 8),151088709678),((.product 90 8),9045698925),((.product 47 8),8010752687),((.product 79 79),43870967742),((.product 60 4),64193548385),((.product 81 0),12473118280),((.product 83 83),161290322),((.product 82 82),31397849462),((.product 82 75),5483870968),((.product 90 4),12473118278),((.product 58 57),100537634409),((.product 58 53),99731182796),((.product 84 57),74408602150),((.product 72 53),63924731183),((.product 85 51),1),((.product 53 51),11666666666),((.product 84 53),122150537634),((.product 84 61),78521505376),((.product 21 0),12784946237),((.product 47 0),45365591398),((.product 43 0),5774193548),((.product 88 47),1946236559),((.product 88 43),8032258065),((.product 61 25),10505376344)]⟩
private def d1:H14Detailed.Data:=⟨[⟨5468,1,12392427,⟨2,[(82,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,217211704,⟨2,[(85,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨14804,3,59896730,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14528,5,35111876,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14544,5,73321859,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14800,5,41652324,⟨2,[(91,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10400,6,254044750,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,37865749,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,6,9294320,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,68502582,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15153,7,116695353,⟨2,[(82,2),(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14385,1,61617900,⟨2,[(82,2),(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨1996,1,8605852,⟨2,[(86,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩,⟨6092,1,3786575,⟨2,[(88,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩],[((.product 43 25),5989673),((.product 61 42),12530120),((.product 61 43),16179002),((.five 6084321700),1420),((.product 87 61),62650602),((.product 88 53),46471601),((.product 61 0),77796902),((.product 88 85),54819277),((.product 92 72),31841652),((.product 91 57),23580034),((.product 88 57),41308089),((.product 57 2),47160069),((.product 91 82),14285714),((.product 82 0),58864028),((.product 72 4),28571429),((.product 82 2),88468158),((.product 79 51),40963855),((.product 79 72),36833046),((.product 89 8),160929432),((.product 69 8),81583477),((.product 77 0),302581756),((.product 85 8),34595525),((.product 75 8),38898451),((.product 59 8),240275387),((.product 82 8),122203098),((.product 83 8),30636833),((.product 61 9),164199656),((.product 53 9),10327022),((.product 57 9),35111876),((.product 82 9),182099828),((.product 61 11),2753873),((.product 90 12),1893287),((.product 51 12),35111876),((.product 88 12),25129088),((.product 92 9),19449225),((.product 77 63),59896730),((.product 87 8),39242685),((.product 80 0),110843373),((.product 79 79),74010327),((.product 92 79),15318417),((.product 88 79),3270224),((.product 82 82),74010327),((.product 83 72),10327022),((.product 82 71),12392427),((.product 88 4),7573150),((.product 84 82),58347676),((.product 72 57),24784854),((.product 57 51),38898451),((.product 84 57),35628227),((.product 92 92),3528399),((.product 85 51),129087780),((.product 53 51),74010327),((.product 84 53),91222031),((.product 84 61),69363167),((.product 88 44),4302926),((.product 61 15),6058520)]⟩
private def d2:H14Detailed.Data:=⟨[⟨11169,1,211361176,⟨2,[(85,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨14800,3,47115236,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14544,5,50541377,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14800,5,154872390,⟨2,[(91,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨5919,6,195901005,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,172080433,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,25947409,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨2611,13,52668213,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5580,13,89512761,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 88 25),5313998),((.product 90 44),956690),((.product 90 43),17338747),((.product 51 44),10547564),((.product 51 43),33135344),((.product 90 21),2982212),((.five 6084321700),386),((.product 91 53),21624130),((.product 87 53),9010054),((.product 92 4),31740139),((.product 63 4),48445476),((.product 72 4),56357309),((.product 60 53),43248260),((.product 92 79),13600155),((.product 79 72),12157773),((.product 79 58),43627224),((.product 89 8),150518175),((.product 77 0),71747873),((.product 85 8),66496520),((.product 59 8),164075793),((.product 82 8),84996133),((.product 25 9),844548),((.product 53 9),70688322),((.product 57 9),152993039),((.product 82 9),174261408),((.product 90 12),26334107),((.product 51 12),10812065),((.product 72 12),45545244),((.product 58 12),36844548),((.product 88 12),58143852),((.product 43 9),51823666),((.product 77 55),18020108),((.product 87 8),60119876),((.product 91 8),30955143),((.product 38 8),880124),((.product 47 8),27424594),((.product 48 8),5446249),((.product 80 0),174261408),((.product 79 79),36372776),((.product 82 76),14269142),((.product 82 73),65730858),((.product 82 75),27587007),((.product 82 71),9512761),((.product 88 4),52737819),((.product 58 57),23372003),((.product 72 57),38685228),((.product 92 57),26863882),((.product 58 53),9945862),((.product 72 53),104601701),((.product 72 17),4756381),((.product 92 53),29737046),((.product 84 53),76105955),((.product 88 21),10025522),((.product 88 43),6474091),((.product 92 17),8395205),((.product 92 25),1504254),((.product 51 17),13921),((.product 61 15),20331013),((.product 90 25),5319412),((.product 61 25),25082753)]⟩
private def d3:H14Detailed.Data:=⟨[⟨5468,1,83390777829,⟨2,[(82,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,215752212389,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨12593,1,74271075907,⟨2,[(82,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5919,6,52054028879,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,173770377258,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,66499767134,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5580,13,35211923615,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14544,5,75109455053,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14800,2,71504424779,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14784,5,152435957153,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 88 17),524685608),((.product 61 24),614811365),((.product 61 43),7239869585),((.product 90 43),15116674429),((.product 90 41),2489287378),((.product 51 43),4946436889),((.product 61 22),145319050),((.product 61 36),3904983698),((.five 6084321700),725897),((.product 92 61),1881695389),((.product 92 53),7666511410),((.product 89 88),22495924546),((.product 90 87),8802980903),((.product 91 88),20005239868),((.product 61 0),10284117373),((.product 90 0),14904517933),((.product 72 46),2063809967),((.product 72 43),8663251048),((.product 72 47),13120167676),((.product 72 16),5961807173),((.product 57 43),6036329762),((.product 88 57),55258500233),((.product 61 3),66623195155),((.product 82 46),12385654401),((.product 82 36),8294364229),((.product 91 4),30230554258),((.product 82 0),72268281319),((.product 72 4),119722869124),((.product 82 4),2291569632),((.product 79 51),33013507219),((.product 60 53),65020959481),((.product 79 72),49299021894),((.product 79 58),35211923614),((.product 50 8),70423847228),((.product 92 77),25611318115),((.product 89 8),155635188621),((.product 91 8),27988472286),((.product 77 0),189303679575),((.product 85 8),122394038186),((.product 59 8),126024685586),((.product 82 8),141652305541),((.product 83 8),22099441080),((.product 77 60),10319049837),((.product 90 9),32510479740),((.product 91 9),32510479739),((.product 57 9),53982300884),((.product 82 9),40568234746),((.product 83 9),90237540768),((.product 84 11),31479389846),((.product 82 11),12342803912),((.product 90 12),17605961808),((.product 51 12),6036329762),((.product 88 12),3196320432),((.product 21 9),9250116442),((.product 77 77),74627387048),((.product 85 77),4981369352),((.product 87 8),55165929202),((.product 89 77),178155566),((.product 84 77),17365510012),((.product 48 8),10264322312),((.product 80 0),26092221691),((.product 88 79),55760363296),((.product 83 83),44788076387),((.product 82 82),4),((.product 92 4),45374941782),((.product 84 57),13982300885),((.product 84 52),17605961807),((.product 91 72),19885887284),((.product 91 69),4981369354),((.product 91 61),3444340941),((.product 91 84),30734746157),((.product 89 51),42473218442),((.product 84 53),27116907314),((.product 89 84),24422449930),((.product 84 61),45952491849),((.product 88 48),2705170005),((.product 88 43),8471122496),((.product 88 45),539357243)]⟩
private def d4:H14Detailed.Data:=⟨[⟨5468,1,49403908,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,145053541,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10432,5,127507903,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,198694596,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,241428713,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,6,6946911,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,23939229,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4403,13,161442018,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5576,13,11333899,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5580,13,34249283,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 92 24),5435767),((.product 92 43),1730093),((.product 92 41),5803645),((.product 89 43),2706959),((.product 51 43),10323247),((.product 92 31),9094291),((.product 92 38),5012414),((.product 92 27),10271734),((.product 88 84),32369332),((.product 88 61),13666722),((.product 92 86),6599415),((.product 87 85),2092477),((.product 88 85),19853610),((.product 75 42),2330712),((.product 75 43),2854416),((.product 92 1),28629967),((.product 59 44),18960856),((.product 59 43),11732686),((.product 59 22),421696),((.product 51 3),3086906),((.product 52 3),2675281),((.product 73 3),825618),((.product 82 28),10547544),((.product 82 46),6213882),((.product 83 41),5528015),((.product 82 47),3354650),((.product 82 21),9928861),((.product 82 35),9497904),((.product 83 35),7637279),((.product 92 4),8558626),((.product 87 82),59541245),((.product 88 83),4197979),((.product 82 0),69419780),((.product 79 51),27010252),((.product 79 66),96846307),((.product 79 54),34559603),((.product 79 74),64371174),((.product 79 72),28887427),((.product 84 8),37604832),((.product 89 8),75705717),((.product 87 77),1985911),((.product 69 8),91658874),((.product 77 0),57522253),((.product 85 8),5922051),((.product 63 8),9357817),((.product 77 4),1467868),((.product 77 60),1545229),((.product 92 9),64861477),((.product 51 9),83022310),((.product 72 9),50235266),((.product 52 9),560882),((.product 82 9),89144229),((.product 59 11),12069630),((.product 83 11),25766285),((.product 58 12),32569853),((.product 88 12),51754236),((.product 88 9),12952991),((.product 86 9),18673813),((.product 87 9),19398508),((.product 87 8),67863731),((.product 78 0),76864423),((.product 79 22),26383745),((.product 60 47),1083021),((.product 60 44),132908),((.product 83 83),61093015),((.product 92 82),32859613),((.product 83 25),10423472),((.product 83 14),4475191),((.product 85 58),3418574),((.product 75 72),67741158),((.square #[0,12,-3,2,-5,-10,-5,1,-3,-5,8,9,6,2]),33907),((.product 85 72),33539930),((.product 84 72),336096),((.product 85 51),28161651),((.product 92 85),3641232),((.product 88 0),51467056),((.product 91 69),4443609),((.product 88 88),9407253),((.product 88 87),8808297),((.product 91 51),16324554),((.product 91 84),2785796),((.product 84 51),88857476),((.product 92 84),6073063),((.product 84 61),29507975),((.product 61 50),2932913),((.product 88 23),3512143),((.product 88 43),2678875),((.product 51 15),115188),((.product 89 15),1847171),((.square #[3,2,-1,-1,2,-1,-1,1,1,12,-1,1,-1,-1]),380029),((.square #[-5,-2,8,-5,6,8,-5,-6,-2,2,2,-2,-12,0]),46535),((.square #[6,3,-2,-6,12,2,2,0,-6,2,-6,0,-7,-3]),67123)]⟩
private def tree:Chart:=(.cut 14808 (.normal d0) (.cut 14804 (.cut 1102 (.normal d1) (.normal d2)) (.cut 14800 (.normal d3) (.normal d4))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : pass base tree=true:=by decide +kernel
end H14Root10400.C001

namespace H14Root10400.C002
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(1,16383,-2,3788),(-1,16383,2,10291),(-1,16383,2,2615)]
private def d0:H14Detailed.Data:=⟨[⟨3788,1,67204301,⟨2,[(87,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩,⟨11169,1,360035842,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5919,6,163440860,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10656,6,176523297,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14804,5,67204301,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨14800,5,21146953,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨14544,5,144444444,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 89 25),3494624),((.product 61 43),117419355),((.product 61 36),286738),((.product 61 27),2508961),((.five 5596976700),542),((.product 89 61),19623656),((.product 90 61),6272401),((.product 90 53),44534050),((.product 87 53),43369176),((.product 89 85),16801075),((.product 55 41),9856631),((.product 89 55),55824373),((.product 53 2),51612903),((.product 90 57),30107527),((.product 87 57),30107527),((.product 82 44),8521505),((.product 82 48),7849462),((.product 82 22),143369),((.product 82 21),16227599),((.product 82 36),9265233),((.product 89 82),78405018),((.product 51 4),36559140),((.product 72 4),896057),((.product 79 51),7885305),((.product 79 69),30465950),((.product 72 7),191397849),((.product 69 8),184587814),((.product 77 0),126523297),((.product 85 8),98118280),((.product 75 8),167741935),((.product 83 8),224910394),((.product 82 9),94982079),((.product 61 12),58602151),((.product 57 12),17741935),((.product 82 12),8422939),((.product 89 12),26612903),((.product 22 12),14910394),((.product 47 12),949821),((.product 79 9),46774194),((.product 89 9),33602151),((.product 21 9),8888889),((.product 43 9),15035842),((.product 87 8),113082437),((.product 90 8),10125448),((.product 80 0),139784946),((.product 47 7),5734767),((.product 60 4),74551971),((.product 87 79),14874552),((.product 90 79),30107527),((.product 87 4),18279570),((.product 89 4),11290323),((.product 82 30),4480287),((.product 82 17),26882),((.product 82 25),17768817),((.product 82 14),17921147),((.product 72 57),13978495),((.product 57 51),26702509),((.product 84 57),7347670),((.product 72 53),58422939),((.product 90 0),22222222),((.product 53 51),53225806),((.product 84 53),150806452),((.product 89 89),16801075),((.product 61 61),121326165),((.product 84 61),25627240),((.product 61 15),4695341),((.product 47 39),197133),((.product 43 19),627240),((.product 47 43),4464158),((.product 43 43),14496416)]⟩
private def d1:H14Detailed.Data:=⟨[⟨3788,1,10881135423,⟨2,[(87,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩,⟨5212,1,10881135422,⟨50,[(14,2),(16,2),(21,2),(22,4),(47,2),(82,30),(87,5),(88,5),(89,5),(91,5)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,186398580721,⟨2,[(85,1)]⟩,⟨50,[(14,2),(16,2),(21,2),(22,4),(47,2),(82,30),(87,5),(88,5),(89,5),(91,5)]⟩⟩,⟨10400,6,372644391882,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,16474472695,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,2,194559432288,⟨5,[(44,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4915,13,186398580721,⟨2,[(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨3276,13,21762270846,⟨2,[(87,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 48 25),2894145476),((.product 25 16),684604770),((.product 89 25),2176227084),((.product 61 39),12967671989),((.product 61 19),7434949734),((.five 6085881700),252809),((.five 5938617950),19219),((.five 6085884200),95235),((.five 6084321700),1016534),((.product 86 61),20041149221),((.product 57 43),26442933175),((.product 57 47),34311058545),((.product 57 22),16298048492),((.product 57 16),4565345949),((.product 89 57),43110585452),((.product 87 57),26256652868),((.product 88 57),5795387345),((.product 53 3),4494382024),((.product 82 24),12631578949),((.product 83 41),8409225310),((.product 82 34),5736250738),((.product 82 38),7392075694),((.product 82 35),4872856299),((.product 84 4),5440567711),((.product 91 4),10881135426),((.product 61 5),43906465603),((.product 79 61),110284841317),((.product 83 81),8397397990),((.product 14 8),2424600827),((.product 77 44),7823772916),((.product 77 19),10585452395),((.product 50 8),87640449438),((.product 51 8),57007687759),((.product 91 8),37031835207),((.product 77 0),158934555487),((.product 85 8),61620342992),((.product 70 8),14961561205),((.product 82 9),55529272609),((.product 77 9),33530455352),((.product 17 10),929430317),((.product 53 10),5287798149),((.product 91 11),16706091071),((.product 85 11),52294007485),((.product 50 12),10881135422),((.product 89 12),5440567710),((.product 44 10),1088113542),((.product 84 77),55482456141),((.product 80 0),79124778238),((.product 81 79),18805440567),((.product 79 48),18119455943),((.product 79 41),6505026611),((.product 78 42),2176227085),((.product 83 82),94322885865),((.product 82 72),45949142518),((.product 41 4),8863591563),((.product 82 25),8363394440),((.product 82 14),6895328210),((.product 91 57),354819633),((.product 70 53),19988172679),((.product 57 25),10122215652),((.product 57 14),12820816085),((.product 85 61),6540754977),((.product 62 61),11674551547),((.product 91 53),14961561207),((.product 91 61),26978612261),((.product 53 53),30514488468),((.product 89 44),544056771),((.product 61 33),3730534201),((.product 61 29),11720875222),((.product 47 43),11981963335),((.product 43 43),289079440),((.product 44 41),3712596097)]⟩
private def d2:H14Detailed.Data:=⟨[⟨3788,1,56076175,⟨2,[(87,1)]⟩,⟨2,[(82,2),(85,1)]⟩⟩,⟨5468,1,84678174,⟨2,[(77,2),(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,182266411,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10436,5,16210087,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,183100838,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,158166280,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14800,2,48272265,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14544,5,88507116,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,10223075,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14784,5,7652502,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4915,13,164847078,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 61 47),336956),((.product 51 43),12773011),((.product 51 47),19915974),((.product 90 43),4206588),((.five 6084321700),1172),((.five 5596976700),435),((.product 92 61),23365634),((.product 89 61),7267925),((.product 87 53),835436),((.product 61 0),77214764),((.product 89 85),5735507),((.product 89 55),4386797),((.product 89 75),7084217),((.product 89 57),728441),((.product 87 57),28766529),((.product 88 57),11233471),((.product 82 44),12041452),((.product 82 47),16188643),((.product 82 16),2789049),((.product 84 4),44673800),((.product 89 82),55028431),((.product 91 82),13789801),((.product 82 0),34169779),((.product 72 4),3907675),((.product 79 51),150744591),((.product 61 8),166659264),((.product 66 8),11784260),((.product 85 8),123917769),((.product 75 8),30474748),((.product 67 8),91828000),((.product 82 8),92670502),((.product 57 9),131023855),((.product 82 9),77613360),((.product 61 12),48922311),((.product 88 12),55645167),((.product 91 12),1213284),((.product 22 12),2236533),((.product 43 12),2141516),((.product 89 9),1020827),((.product 77 77),38800175),((.product 77 63),34169779),((.product 87 8),86412638),((.product 84 77),3685273),((.product 80 0),148096632),((.product 89 80),1583729),((.product 79 79),65891457),((.product 88 79),46494398),((.product 82 73),22195978),((.product 83 70),1071969),((.product 82 58),23795072),((.product 88 4),21573635),((.product 89 4),18349315),((.product 92 4),26526362),((.product 82 50),61149356),((.product 82 25),6065296),((.product 84 57),13447731),((.product 72 53),93894553),((.product 85 53),23965883),((.product 85 61),38607382),((.product 69 53),45962787),((.product 91 87),1682985),((.product 90 90),525386),((.product 84 53),52485448),((.product 89 89),3527136),((.product 84 61),43824905),((.product 90 25),1260927),((.product 61 15),7312854),((.product 51 25),18334870)]⟩
private def d3:H14Detailed.Data:=⟨[⟨5468,1,49096653,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,163389132,⟨2,[(85,1)]⟩,⟨50,[(14,2),(15,2),(16,2),(22,4),(43,2),(82,50),(87,10),(88,5),(89,10),(92,5)]⟩⟩,⟨5919,5,16403091,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,182396395,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,189516615,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,199861312,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,366266,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,14048526,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4403,13,184922009,⟨2,[(72,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 92 47),3305834),((.product 92 23),3610401),((.product 51 47),12065736),((.product 92 22),4182413),((.product 92 21),1106858),((.product 87 50),13307252),((.product 88 84),20909356),((.product 88 61),12603824),((.product 92 87),12985199),((.product 87 51),6320665),((.product 92 0),110258827),((.product 87 62),1285736),((.product 89 85),580167),((.product 87 85),22870410),((.product 88 85),6402806),((.product 89 55),20265547),((.product 88 63),7900422),((.product 70 44),3651376),((.product 70 42),2357557),((.product 70 43),21752568),((.product 89 70),4763457),((.product 91 70),1136062),((.product 88 67),14887165),((.product 87 58),18376643),((.product 70 0),60968131),((.product 59 44),24318557),((.product 59 43),5662672),((.product 89 59),17292347),((.product 91 59),18732558),((.product 59 0),8240683),((.product 85 3),5115869),((.product 82 28),8234323),((.product 82 47),9307961),((.product 82 22),4903934),((.product 83 31),6015590),((.product 82 21),20412537),((.product 82 27),7074678),((.product 82 35),20888965),((.product 91 82),14292901),((.product 87 82),31011407),((.product 83 0),8173770),((.product 79 30),13775751),((.product 79 50),66345301),((.product 79 72),78040187),((.product 79 52),16096163),((.product 82 81),1369096),((.product 92 6),7550454),((.product 84 8),13395222),((.product 77 0),93256648),((.product 85 8),44023534),((.product 70 8),72904442),((.product 92 9),101715437),((.product 72 9),45054901),((.product 58 9),48553085),((.product 70 10),5233634),((.product 92 12),2159880),((.product 52 12),3240214),((.product 88 12),36897859),((.product 60 10),5233634),((.product 88 9),2152108),((.product 77 77),62364731),((.product 83 77),22937955),((.product 77 55),9574257),((.product 87 8),60207273),((.product 60 4),6479392),((.product 79 3),112427887),((.product 60 0),15655956),((.product 88 78),2625374),((.product 87 79),11242038),((.product 89 60),2242986),((.product 79 19),1050058),((.product 79 21),2378609),((.product 60 43),5233634),((.product 83 58),32024578),((.product 83 25),6885865),((.product 75 58),12710254),((.product 63 58),9719606),((.product 85 58),16170025),((.product 75 55),28379858),((.product 75 72),29879802),((.product 85 72),23093616),((.product 84 72),6632451),((.product 92 63),25261802),((.product 92 85),35505395),((.product 88 0),6789341),((.product 69 51),99767700),((.product 88 87),16911270),((.product 89 87),10623022),((.product 51 51),25018263),((.product 84 51),15173938),((.product 84 61),35714820),((.product 92 29),6862930),((.product 51 25),33759573),((.square #[-5,-2,8,-5,6,8,-5,-6,-2,2,2,-2,-12,0]),106809),((.square #[6,3,-2,-6,12,2,2,0,-6,2,-6,0,-7,-3]),112758)]⟩
private def tree:Chart:=(.cut 14804 (.normal d0) (.cut 5947 (.normal d1) (.cut 14800 (.normal d2) (.normal d3))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : pass base tree=true:=by decide +kernel
end H14Root10400.C002

namespace H14Root10400.C003
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(-1,16383,2,3788),(1,16383,-2,10531),(1,16383,-2,14548)]
private def d0:H14Detailed.Data:=⟨[⟨5212,1,61684211,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,64715789,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,196800000,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨14544,5,73600000,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,202421053,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,107978947,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,33768421,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,129431579,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨4915,3,67368421,⟨2,[(72,2),(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11460,3,62231579,⟨2,[(90,1)]⟩,⟨2,[(72,2),(85,1)]⟩⟩],[((.product 61 43),8522105),((.product 61 23),1280000),((.product 61 31),808421),((.five 6084321700),1080),((.product 89 61),44884211),((.product 86 61),31536842),((.product 86 53),2400000),((.product 87 0),70063158),((.product 86 85),2800000),((.product 86 63),32968421),((.product 61 2),87410526),((.product 87 2),8463158),((.product 82 44),11840000),((.product 82 43),640000),((.product 82 37),1831579),((.product 82 35),11288421),((.product 86 82),40000000),((.product 82 0),140357895),((.product 63 4),54252632),((.product 84 79),1600000),((.product 79 58),10863158),((.product 61 7),2926316),((.product 61 8),129768421),((.product 88 8),57936842),((.product 69 8),172778947),((.product 85 8),25600000),((.product 67 8),77831579),((.product 53 9),57600000),((.product 88 9),20800000),((.product 57 9),57600000),((.product 82 9),10926316),((.product 61 12),50210526),((.product 79 9),36968421),((.product 90 8),15200000),((.product 34 8),324211),((.product 42 8),538947),((.product 79 60),19536842),((.product 78 2),30063158),((.product 86 79),1600000),((.product 89 79),24800000),((.product 83 73),30400000),((.product 82 57),66042105),((.product 87 59),5600000),((.product 72 57),11200000),((.product 69 57),11200000),((.product 88 58),15200000),((.product 87 55),20000000),((.product 87 63),2021053),((.product 72 53),40000000),((.product 69 53),40000000),((.product 86 86),27600000),((.product 90 86),7600000),((.product 88 84),22800000),((.product 84 53),49600000),((.product 84 61),45305263)]⟩
private def d1:H14Detailed.Data:=⟨[⟨5468,1,32066906,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,250943847,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨14544,5,161959379,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,66140980,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,39641577,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,258614098,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,3488650,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,95913978,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,91230585,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 61 43),13600956),((.product 61 47),2150538),((.product 53 24),12606930),((.product 53 22),305854),((.product 61 27),4759857),((.product 53 36),253286),((.five 6084321700),191),((.product 89 61),11899642),((.product 89 53),38458781),((.product 61 0),40286738),((.product 87 0),12365591),((.product 86 63),15913978),((.product 86 57),8243728),((.product 86 58),1146953),((.product 86 59),32043011),((.product 82 21),6508961),((.product 82 35),6896057),((.product 89 82),286738),((.product 82 0),216463560),((.product 82 2),573477),((.product 60 53),13882915),((.product 90 79),32043011),((.product 87 79),7168459),((.product 79 69),14336918),((.product 79 72),17825568),((.product 79 58),64659498),((.product 83 79),77491039),((.product 17 8),1615293),((.product 61 8),209486260),((.product 88 8),99438471),((.product 66 8),47072879),((.product 69 8),255961768),((.product 70 8),150633214),((.product 53 9),77084827),((.product 88 9),46786141),((.product 57 9),80573477),((.product 82 9),57992832),((.product 83 9),67240143),((.product 31 8),10227001),((.product 47 8),11827957),((.product 48 8),25075269),((.product 79 79),2508961),((.product 82 73),60860215),((.product 58 55),3488650),((.product 88 58),1146953),((.product 84 57),27861410),((.product 58 17),458781),((.product 58 25),114695),((.product 87 55),4121864),((.product 88 72),48530466),((.product 90 55),2031063),((.product 90 85),143369),((.product 85 61),30298686),((.product 69 53),8243728),((.product 90 88),143369),((.product 90 53),39796894),((.product 84 53),99462366),((.product 84 61),27861410),((.product 61 25),5247312)]⟩
private def tree:Chart:=(.cut 11460 (.normal d0) (.normal d1))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : pass base tree=true:=by decide +kernel
end H14Root10400.C003

namespace H14Root10400.C004
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(-1,16383,2,3788),(1,16383,-2,10531),(-1,16383,2,14548),(1,16383,-2,11716)]
private def d0:H14Detailed.Data:=⟨[⟨5468,1,78235294104,⟨2,[(57,2),(91,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10913,1,48431372571,⟨2,[(85,1)]⟩,⟨2,[(57,2),(91,1)]⟩⟩,⟨11169,1,83921568618,⟨2,[(85,1)]⟩,⟨2,[(57,2),(91,1)]⟩⟩,⟨4635,5,75816993464,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4891,5,34444444444,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5919,5,9607843137,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,22156862737,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5406,6,74444444444,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,178169934631,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,10261437908,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,69738562102,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14512,6,167254901960,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14769,1,79346405226,⟨2,[(91,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14385,1,68169934638,⟨2,[(91,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 86 25),1176470588),((.product 61 44),21908496732),((.product 61 47),1882352942),((.product 61 40),6352941176),((.product 53 43),16967320261),((.product 61 16),6352941177),((.product 61 35),4875816993),((.five 5088225450),186275),((.five 6084321700),2313725),((.product 90 53),14738562098),((.product 89 86),42434640523),((.product 61 0),60326797385),((.product 87 0),96307189562),((.product 86 85),20588235293),((.product 90 72),15915032680),((.product 72 0),27581699347),((.product 90 58),55130718954),((.product 82 0),137254901965),((.product 79 50),10846255714),((.product 89 79),61360374217),((.product 79 62),2901020975),((.product 91 79),35421205522),((.product 79 72),38426673499),((.product 79 75),11493015506),((.product 14 8),13673202614),((.product 84 8),11764705882),((.product 89 8),47745098034),((.product 91 8),73006535937),((.product 85 8),24575163399),((.product 67 8),215163398694),((.product 82 8),41241830066),((.product 61 10),22352941176),((.product 91 10),56535947715),((.product 72 10),124379084975),((.product 79 10),60099961553),((.product 86 10),46274509803),((.product 34 8),27307189540),((.product 80 79),17042590456),((.product 86 7),7091503268),((.product 79 78),34731940706),((.product 86 79),42020803968),((.product 79 38),6817036183),((.product 79 31),10354906232),((.product 79 22),2490580546),((.product 83 83),10261437909),((.product 83 73),20583963432),((.product 82 73),38893160750),((.product 73 57),10261437909),((.product 72 57),69738562092),((.product 91 57),34869281045),((.product 58 53),70522875813),((.product 72 55),57124183005),((.product 89 72),65915032679),((.product 91 88),21176470588),((.product 91 89),25000000000),((.product 91 53),76045751636),((.product 86 0),52777777802),((.product 86 86),18022875818),((.product 89 61),16797385623),((.product 89 84),5130718954),((.product 53 25),30679738562),((.product 61 25),24248366013)]⟩
private def d1:H14Detailed.Data:=⟨[⟨5468,1,157085707,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,219247854,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨4635,5,13323189,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4891,5,18006504,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10432,5,131271655,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11716,5,32610966,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,162664908,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,18094730,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,60728719,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14420,7,23205240,⟨2,[(82,2),(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨12339,11,132213905,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,31546623,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 61 43),40604330),((.product 61 47),1506052),((.product 61 37),4555125),((.product 61 35),5798472),((.product 90 87),5907376),((.product 89 86),2055421),((.product 87 0),136149879),((.product 91 50),865475),((.product 91 84),28785081),((.product 86 85),4935237),((.product 61 2),16003157),((.product 90 57),39639840),((.product 90 58),4966320),((.product 90 70),1158384),((.product 91 58),12765961),((.product 82 44),11604902),((.product 82 41),3833059),((.product 82 22),2704345),((.product 82 35),14235285),((.product 90 82),4269992),((.product 89 4),8206528),((.product 86 82),20097531),((.product 86 83),38197138),((.product 88 4),266409),((.product 66 4),651222),((.product 82 0),57322585),((.product 63 4),23167940),((.product 82 4),7992276),((.product 87 79),22754),((.product 79 72),53063490),((.product 79 73),47587992),((.product 79 76),22628083),((.product 82 78),9042955),((.product 83 79),5575586),((.product 15 8),14201854),((.product 89 8),69902650),((.product 88 8),33922040),((.product 67 8),99600693),((.product 70 8),26053825),((.product 82 8),184529536),((.product 61 9),3237865),((.product 53 9),14694686),((.product 70 9),21521469),((.product 72 10),2634757),((.product 82 10),10628293),((.product 91 11),10191423),((.product 79 9),45049538),((.product 91 8),43077399),((.product 90 8),22010797),((.product 34 8),35933859),((.product 80 0),28604922),((.product 81 0),5408410),((.product 82 57),73476854),((.product 90 4),3759330),((.product 84 82),24552301),((.product 76 72),10308296),((.product 89 76),1657657),((.product 70 57),3343389),((.product 72 70),6086916),((.product 72 57),13444537),((.product 72 52),8117821),((.product 85 58),10551535),((.product 70 69),6019610),((.product 88 70),4419665),((.product 88 58),20426806),((.product 87 70),14106244),((.product 89 70),769627),((.product 89 58),7315397),((.product 58 53),26515327),((.product 70 51),3965350),((.product 58 51),4084941),((.product 57 51),3315314),((.product 87 72),15580254),((.product 87 63),24333226),((.product 91 0),14058140),((.product 91 86),30916267),((.product 91 90),15128707),((.product 69 69),2656203),((.product 69 61),73531311),((.product 88 87),12030353),((.product 86 86),23833134),((.product 89 87),6832440),((.product 90 90),9787076),((.product 89 61),6432247),((.product 84 53),46980649),((.product 84 61),31689128),((.square #[-1,-2,1,-1,3,-4,-4,12,-1,6,0,-5,4,0]),355212),((.product 61 15),1251820),((.product 61 14),4400043),((.square #[-12,-2,-2,7,-1,3,-2,-1,-2,-7,0,-3,0,3]),296010)]⟩
private def tree:Chart:=(.cut 14769 (.normal d0) (.normal d1))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : pass base tree=true:=by decide +kernel
end H14Root10400.C004

namespace H14Root10400.C005
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(-1,16383,2,3788),(1,16383,-2,10531),(-1,16383,2,14548),(-1,16383,2,11716)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5212,1,33068362480,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,27980922099,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,177424483308,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10400,6,299841017484,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,100158982518,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,61049284580,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,84578696341,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,46422893482,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10452,12,1,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10692,10,169475357708,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 25 0),10111287759),((.product 61 44),23571807101),((.product 61 47),18526762056),((.product 61 22),6740858505),((.product 61 35),3370429253),((.five 6084321700),190779),((.product 86 61),59936406994),((.product 89 86),44992050874),((.product 87 0),48966613673),((.product 87 2),56597774244),((.product 57 0),23211446741),((.product 82 44),5808161102),((.product 82 42),4557498675),((.product 82 43),10598834128),((.product 82 23),9454160042),((.product 82 34),9454160042),((.product 82 21),10450450451),((.product 82 35),12209856916),((.product 86 82),92580816110),((.product 82 0),102596714358),((.product 83 0),23211446749),((.product 82 1),9432962375),((.product 84 78),6200317965),((.product 83 78),24483306836),((.product 25 8),20540540543),((.product 61 8),1907790143),((.product 53 8),40381558027),((.product 89 8),187599364065),((.product 88 8),14308426073),((.product 77 0),163434022258),((.product 85 8),1907790143),((.product 82 8),323264440908),((.product 53 9),77901430843),((.product 57 9),77901430843),((.product 89 11),12241653420),((.product 85 11),6041335453),((.product 91 9),4),((.product 91 8),37201907796),((.product 34 8),84387917327),((.product 79 79),51192368838),((.product 83 57),1),((.product 83 61),34764175941),((.product 84 83),24324324323),((.product 84 82),1112877584),((.product 88 57),32909379968),((.product 87 55),7631160572),((.product 87 72),6041335453),((.product 87 63),15898251192),((.product 72 53),50556438792),((.product 69 53),27344992050),((.product 88 88),16375198728),((.product 86 86),28616852146),((.product 90 61),8426073131),((.product 84 53),69475357711),((.product 84 61),61049284579),((.product 86 27),2607313196),((.product 43 0),13100158985),((.product 86 44),15516693163),((.product 61 33),8839427663),((.product 48 47),1462639110),((.product 48 48),635930048)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5212,1,60000000,⟨2,[(82,2),(86,1),(91,1),(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,154805744,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1),(91,1),(92,1)]⟩⟩,⟨10400,6,235032840,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,148981409,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,15985751,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,60000000,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,135008349,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,12053880,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10452,12,118132027,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10436,5,60000000,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 92 15),878994),((.product 25 0),3871758),((.product 53 43),5782330),((.product 53 47),1386322),((.product 89 44),2493970),((.product 89 47),8311329),((.product 53 34),4802850),((.product 91 34),21721251),((.five 6084321700),1429),((.product 92 61),77962819),((.product 86 61),60003340),((.product 92 89),461427),((.product 92 87),7952800),((.product 89 86),7076700),((.product 92 88),7097851),((.product 88 86),6763887),((.product 91 0),84330402),((.product 87 0),103738172),((.product 86 85),26211177),((.product 61 2),110453078),((.product 92 70),136559056),((.product 87 2),64292553),((.product 57 0),3871758),((.product 82 44),13100449),((.product 82 48),11739360),((.product 82 37),12000000),((.product 84 4),5677391),((.product 92 82),94876619),((.product 86 82),89819659),((.product 82 0),150933986),((.product 72 4),130103529),((.product 84 80),7542024),((.product 88 8),31724368),((.product 53 9),64014249),((.product 57 9),80000000),((.product 82 9),66440313),((.product 87 12),7542024),((.product 61 13),27621062),((.product 21 12),2403651),((.product 79 79),67062229),((.product 81 0),3871758),((.product 86 79),92446102),((.product 79 23),802850),((.product 79 47),2340866),((.product 79 42),2028869),((.product 79 46),987940),((.product 82 59),3325541),((.product 88 83),1369624),((.product 91 83),91611192),((.product 91 82),17461130),((.product 84 83),27853724),((.product 84 82),22659097),((.product 82 25),5182530),((.product 91 70),4505176),((.product 88 57),1556273),((.product 89 57),21844595),((.product 87 55),28028498),((.product 87 63),17231437),((.product 91 63),3171546),((.product 72 53),35914505),((.product 72 61),6438829),((.product 91 85),29239675),((.product 86 0),127889347),((.product 69 53),32042747),((.product 69 61),21925860),((.product 86 86),36314706),((.product 91 89),31684849),((.product 84 53),57992875),((.product 84 61),40000000),((.product 92 19),4925526),((.product 92 39),878994),((.product 86 43),17545363),((.product 92 43),19601024),((.product 91 25),13951687)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5212,1,56865678,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,144920723,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10432,5,19043549,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,330903030,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,40283773,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,9769648,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,58993974,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,75584427,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,67208000,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,4,142108637,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10436,5,43352280,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10692,10,8837985,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4667,10,2128296,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 53 43),1427411),((.product 92 44),2069319),((.product 91 47),9459379),((.product 53 34),2702680),((.product 53 22),11150904),((.product 53 36),2822343),((.five 6084321700),2218),((.product 93 84),24327963),((.product 86 84),10434207),((.product 86 61),40971836),((.product 93 51),6756699),((.product 89 86),13218514),((.product 92 0),72460362),((.product 87 0),149198684),((.product 86 85),5970341),((.product 93 72),72460362),((.product 57 47),6205393),((.product 61 2),95961366),((.product 92 2),7440489),((.product 87 2),83336895),((.product 83 43),1645085),((.product 82 48),7077795),((.product 82 35),4222972),((.product 86 83),97719276),((.product 82 0),123805861),((.product 82 2),105240965),((.product 61 60),58216163),((.product 92 78),13812556),((.product 84 8),18321296),((.product 61 8),31779136),((.product 89 8),42057353),((.product 55 8),5709646),((.product 67 8),66609684),((.product 70 8),84584811),((.product 53 9),75823753),((.product 92 9),10645754),((.product 57 9),85593401),((.product 82 9),16402410),((.product 57 12),28471302),((.product 47 12),4381954),((.product 43 12),9131444),((.product 93 9),20992350),((.product 85 77),13812556),((.product 36 8),8381555),((.product 34 8),18440104),((.product 47 8),15583572),((.product 79 79),29824636),((.product 79 48),8297221),((.product 79 42),5525022),((.product 82 52),37879112),((.product 84 82),45774036),((.product 83 25),1020556),((.product 82 25),1675285),((.product 92 73),3589897),((.product 92 58),3589897),((.product 84 57),337621),((.product 86 0),89743151),((.product 69 53),14111714),((.product 86 86),40012394),((.product 91 89),5534425),((.product 92 92),1583401),((.product 87 51),13812556),((.product 90 53),27877260),((.product 90 61),29108082),((.product 84 53),58267447),((.product 84 61),39694004),((.product 86 43),33635910),((.product 86 44),3592176),((.product 91 15),633360),((.product 91 25),1351340),((.product 48 43),611992)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5212,1,35087719,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,66666667,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10400,6,131685337,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,6,113928698,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,154385965,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,98245614,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12595,11,200000000,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10452,0,18636961,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10453,1,114821537,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10452,9,66541502,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 25 0),14815696),((.product 61 44),36491228),((.product 53 43),9824561),((.product 93 43),20350877),((.product 92 41),18236018),((.product 93 47),3508772),((.product 92 23),12298225),((.product 93 34),3508772),((.product 94 24),8817823),((.product 94 37),8466946),((.product 85 42),3508772),((.product 85 45),701754),((.product 85 43),8771930),((.product 92 19),651689),((.product 92 35),14720988),((.product 94 38),5204331),((.five 6084319200),1579),((.five 6084321700),2544),((.product 86 61),145614035),((.product 89 86),1754386),((.product 65 0),43000188),((.product 86 85),30701754),((.product 55 39),11929825),((.product 57 43),13333333),((.product 61 2),3508772),((.product 87 2),15789474),((.product 57 0),11790475),((.product 94 2),61119803),((.product 73 0),8392265),((.product 33 4),34385965),((.product 82 44),24561404),((.product 82 47),39298246),((.product 84 4),31578947),((.product 86 83),19298246),((.product 85 4),26315789),((.product 79 61),31578947),((.product 92 64),80916620),((.product 87 60),15789474),((.product 82 78),14035088),((.product 83 79),98245614),((.product 93 7),50877193),((.product 33 8),7719298),((.product 77 44),14035088),((.product 84 8),115789474),((.product 88 8),52631579),((.product 82 8),17543860),((.product 55 9),66666667),((.product 57 9),66666667),((.product 93 10),31578947),((.product 88 10),31578947),((.product 82 10),28070175),((.product 79 41),16140351),((.product 82 71),59649123),((.product 84 82),17543860),((.product 83 25),2105263),((.product 82 25),35087719),((.product 82 14),2105263),((.product 91 70),54385965),((.product 93 57),31578947),((.product 70 53),42105263),((.product 94 55),45505559),((.product 87 72),12280702),((.product 84 55),82456140),((.product 94 94),24287085),((.product 93 85),21929825),((.product 91 69),3508772),((.product 88 87),30701754),((.product 86 86),7017544),((.product 90 87),7894737),((.product 92 91),5359117),((.product 93 91),3508772),((.product 87 84),20175439),((.product 93 61),47368421),((.product 84 61),64912281),((.product 27 0),11292738),((.product 40 0),8028454),((.product 20 0),4328181),((.product 42 0),56189582),((.product 46 0),28431483),((.product 86 16),6315789),((.product 86 47),27719298),((.product 86 42),10526316),((.product 94 33),8672216),((.product 85 25),350877),((.product 94 25),7035067),((.product 61 33),13333333),((.product 93 17),7368421)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5212,1,40000000000,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,142212765958,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10432,5,39999999999,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,222058510639,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,137941489362,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,95574468085,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,39505319149,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,102707446809,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,5,60324468085,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10436,4,119675531915,⟨2,[(95,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 95 15),6471457294),((.product 61 44),21521276596),((.product 61 43),32112765957),((.product 61 48),7251063830),((.product 93 28),52242187),((.product 93 44),2839775272),((.product 93 43),3467009824),((.product 92 44),1989361702),((.product 92 24),468085106),((.product 92 41),3187234043),((.product 90 48),25531915),((.product 93 47),24046727069),((.product 87 42),4002127660),((.product 87 20),1708077980),((.product 92 23),1419148936),((.product 61 34),13923404255),((.product 87 34),1477875903),((.product 87 31),2524251756),((.product 93 21),6369906088),((.product 93 16),520327293),((.product 92 27),468085106),((.product 87 27),6522124097),((.five 6085881700),208511),((.five 6084321700),3236170),((.product 95 84),6255319149),((.product 86 61),117404255319),((.product 95 93),23786330551),((.product 90 0),2340425532),((.product 92 0),25345744681),((.product 87 0),52336277106),((.product 86 85),26127659574),((.product 52 44),2076595745),((.product 52 43),3114893617),((.product 52 21),5191489362),((.product 82 44),12636170213),((.product 82 48),26961702128),((.product 82 36),595744681),((.product 82 38),10478723404),((.product 86 82),60340425532),((.product 86 83),73702127659),((.product 88 4),10053191489),((.product 92 79),5808510638),((.product 88 8),28840425532),((.product 85 8),68638297873),((.product 70 8),193496487835),((.product 61 9),40000000000),((.product 53 9),90382978723),((.product 92 9),1712765957),((.product 57 9),64425531915),((.product 82 9),51829787234),((.product 88 10),7659574469),((.product 55 10),10638297872),((.product 88 11),18127659575),((.product 93 12),19859780617),((.product 84 77),18893617022),((.product 80 0),86840425532),((.product 79 78),70946808510),((.product 78 44),5810638298),((.product 87 83),10704290950),((.product 84 82),44186170213),((.product 83 25),14189361702),((.product 82 14),5521276596),((.product 88 57),723404255),((.product 70 53),80000000000),((.product 87 55),17160567037),((.product 90 85),3829787234),((.product 93 85),9423527690),((.product 86 0),79941489363),((.product 86 86),37589343887),((.product 93 88),170028250),((.product 93 53),56491836761),((.product 90 61),4808510638),((.product 93 61),81518025298),((.product 84 53),82595744681),((.product 84 61),77404255319),((.product 95 31),837585259),((.product 95 34),12822159727),((.product 86 41),1917453935),((.product 86 43),28879354576),((.product 95 47),13570925379),((.product 93 30),703993179),((.product 87 26),662982286),((.product 87 17),2859808612),((.product 87 14),662982286),((.product 90 25),102127660)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨11169,1,74285714,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10432,2,252118584,⟨5,[(44,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10400,6,344159637,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,122126078,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,10285714,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1996,11,108571428,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12595,11,86857143,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨2244,13,1595701,⟨5,[(34,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 86 25),15818386),((.product 61 37),10688426),((.product 53 43),6547520),((.product 53 47),309623),((.product 92 44),5842330),((.product 91 44),4900527),((.product 92 43),10093397),((.product 87 44),13876011),((.product 87 24),732600),((.product 61 34),3025859),((.product 95 22),9221190),((.product 92 34),10772048),((.product 91 22),598758),((.product 92 19),1839170),((.product 87 39),11326293),((.product 87 19),6568427),((.product 95 38),301487),((.product 87 35),784565),((.five 6085881700),460),((.five 6085884200),2712),((.five 6084321700),1171),((.five 6085571450),32),((.five 5987915200),257),((.five 5986743325),25),((.product 86 84),12560230),((.product 96 95),47322230),((.product 96 87),10429774),((.product 95 94),19572127),((.product 94 87),4898425),((.product 58 43),3164648),((.product 70 43),12526974),((.product 70 22),11845811),((.product 84 3),12571428),((.product 86 76),21377647),((.product 82 42),10629145),((.product 82 37),2986013),((.product 82 34),7331812),((.product 82 21),15335482),((.product 82 16),5064804),((.product 82 35),20580467),((.product 82 1),16045191),((.product 95 80),8613687),((.product 14 8),2619852),((.product 25 8),6330273),((.product 88 8),29756320),((.product 61 9),145142857),((.product 87 9),42910555),((.product 88 10),3437407),((.product 88 11),20646248),((.product 85 11),16376172),((.product 47 11),8300096),((.product 43 11),8307224),((.product 96 10),2782324),((.product 19 10),1028571),((.product 31 8),21170250),((.product 47 8),11426079),((.product 86 80),33386969),((.product 80 47),12857430),((.product 80 43),2478683),((.product 79 78),93714285),((.product 84 82),47752179),((.product 73 61),40272154),((.product 84 58),6149638),((.product 70 17),10648523),((.product 90 85),1285714),((.product 93 85),21132211),((.product 86 0),59156999),((.product 96 96),2571429),((.product 95 92),19251650),((.product 90 61),25578209),((.product 84 53),107428571),((.product 86 21),515946),((.product 96 34),13209976),((.product 86 47),1154179),((.product 96 43),17761453),((.product 96 44),8685714),((.product 96 46),2057143),((.product 86 41),9065459),((.product 86 42),5682591),((.product 87 26),121541),((.product 95 26),538324),((.product 95 29),464013),((.product 93 25),351022)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨5212,1,59999999999,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,99999999980,⟨2,[(85,1)]⟩,⟨2,[(82,2),(86,1)]⟩⟩,⟨10432,2,199999999999,⟨5,[(44,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10400,6,229697253420,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,153636079897,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,16666666668,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,50841292137,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1996,11,89158707862,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,58064402669,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,41935597334,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 61 44),8236569672),((.product 61 42),15373569096),((.product 61 47),19333333333),((.product 61 37),6389861231),((.product 95 46),1194930616),((.product 95 45),735347642),((.product 95 41),154940939),((.product 92 43),2567336503),((.product 87 44),8704153462),((.product 61 34),4000000000),((.product 53 34),21333333333),((.product 87 34),3302352828),((.product 85 41),523523480),((.product 85 47),2809809854),((.product 91 19),1322097378),((.product 87 36),11893302842),((.product 87 38),157795544),((.five 6085881700),180578),((.five 6084319200),149947),((.five 6085101075),166274),((.five 6084321700),3169868),((.product 86 61),60430957696),((.product 95 86),17680918682),((.product 92 86),2858611231),((.product 96 86),10264456089),((.product 87 0),75610318834),((.product 86 85),11963105014),((.product 55 41),5333333334),((.product 82 42),7723194565),((.product 82 45),1075710651),((.product 82 43),9201757419),((.product 82 47),24647483914),((.product 82 34),5929040622),((.product 82 31),1559003169),((.product 82 35),24286286373),((.product 95 4),12804253097),((.product 92 4),7544355613),((.product 87 78),18089719582),((.product 96 78),8333333332),((.product 25 8),24646578793),((.product 86 77),18490102522),((.product 88 8),46593578938),((.product 70 8),35861399212),((.product 61 9),31384027174),((.product 53 9),56666666667),((.product 87 9),5657831557),((.product 82 9),5637436378),((.product 61 10),32217360511),((.product 85 11),49914860032),((.product 48 11),10646182656),((.product 48 10),4166666667),((.product 77 59),13749291751),((.product 31 8),18942497358),((.product 80 16),3017742245),((.product 79 79),10000000000),((.product 81 44),13333333332),((.product 96 82),27029740468),((.product 36 4),9355805244),((.product 21 4),5156791991),((.product 48 4),7333333333),((.product 43 4),14024126090),((.product 57 57),32460662153),((.product 57 52),40872671181),((.product 87 67),1577955440),((.product 95 57),24327655336),((.product 95 55),11742515365),((.product 90 85),9176501128),((.product 86 0),106827133151),((.product 88 87),20729343729),((.product 95 88),4848845794),((.product 90 53),2083333334),((.product 93 53),38871650821),((.product 96 61),30000000000),((.product 84 53),109999999999),((.product 84 61),36666666664),((.product 86 38),592977528),((.product 45 0),1333333335),((.product 86 21),587408768),((.product 86 47),14886461634),((.product 86 43),3164636752),((.product 86 42),7269886200)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10708 (.normal d0) (.cut 10452 (.normal d1) (.cut 10692 (.normal d2) (.cut 10453 (.normal d3) (.cut 10436 (.normal d4) (.cut 124 (.normal d5) (.normal d6)))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 10708))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 10708))).push (cutRow 10452))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 10708))).push (flip (cutRow 10452))).push (cutRow 10692))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 10708))).push (flip (cutRow 10452))).push (flip (cutRow 10692))).push (cutRow 10453))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 10708))).push (flip (cutRow 10452))).push (flip (cutRow 10692))).push (flip (cutRow 10453))).push (cutRow 10436))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((((base.push (flip (cutRow 10708))).push (flip (cutRow 10452))).push (flip (cutRow 10692))).push (flip (cutRow 10453))).push (flip (cutRow 10436))).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((((base.push (flip (cutRow 10708))).push (flip (cutRow 10452))).push (flip (cutRow 10692))).push (flip (cutRow 10453))).push (flip (cutRow 10436))).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 62 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 62 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩)⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C005

namespace H14Root10400.C006
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(-1,16383,2,3788),(-1,16383,2,10531),(1,16383,-2,14548)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5468,1,54341969,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,319170984,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14544,5,218113990,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,143792746,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,24393782,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,131005181,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,10,54590674,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4923,10,54590674,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 43 25),6263212),((.product 61 47),16634197),((.product 61 31),1475648),((.product 61 27),2996891),((.five 5596976700),432),((.product 88 53),3326425),((.product 87 0),135948187),((.product 85 0),10689119),((.product 88 55),53751295),((.product 55 0),24683938),((.product 89 57),18632124),((.product 88 57),19093264),((.product 87 2),19803109),((.product 57 0),28984456),((.product 57 2),18984456),((.product 88 59),21839378),((.product 59 0),3305699),((.product 82 44),21090155),((.product 82 21),28543005),((.product 82 19),4211399),((.product 82 36),20932642),((.product 88 82),18652850),((.product 63 4),34839378),((.product 83 2),6373057),((.product 60 53),22300518),((.product 83 79),17284974),((.product 72 7),91606218),((.product 69 8),176062176),((.product 85 8),57409326),((.product 70 8),181160622),((.product 59 8),14725389),((.product 82 8),141025907),((.product 53 9),81865285),((.product 57 9),81865285),((.product 82 9),148310881),((.product 61 12),2300518),((.product 63 12),17554404),((.product 58 12),235440415),((.product 79 9),44601036),((.product 34 8),9135751),((.product 44 8),5558549),((.product 60 4),235440414),((.product 88 79),22300518),((.product 83 83),37305699),((.product 90 82),8642487),((.product 84 57),27316062),((.product 21 2),7359586),((.product 44 2),246632),((.product 63 55),7606218),((.product 85 63),5455959),((.product 87 55),16145078),((.product 87 63),7492228),((.product 85 61),2036269),((.product 86 0),89689119),((.product 69 53),32290155),((.product 84 53),74155440),((.product 90 53),11150259),((.product 61 30),1521244),((.product 43 21),5454922),((.product 47 43),4675648),((.product 43 43),2778860),((.product 25 25),6236684)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨11169,1,241035071,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14544,5,156262345,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,5,61032191,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5918,6,60539516,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5919,6,33491545,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,167757271,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10401,6,5585866,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,67687690,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,11,75249407,⟨2,[(86,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨13107,11,131359099,⟨2,[(91,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 61 43),8698961),((.product 61 47),2216155),((.product 87 44),835879),((.product 85 43),5114869),((.product 61 27),5400438),((.five 6084321700),1895),((.product 88 61),5540388),((.product 91 0),101311575),((.product 75 43),10417651),((.product 75 27),8744742),((.product 86 63),25153676),((.product 89 55),16932079),((.product 55 0),4203952),((.product 75 0),18197722),((.product 57 43),18317116),((.product 57 27),1493546),((.product 61 2),18947496),((.product 89 57),44753777),((.product 88 57),23167062),((.product 57 0),124302184),((.product 85 2),12471027),((.product 84 4),10504877),((.product 82 0),11614077),((.product 63 4),111339544),((.product 79 51),21009755),((.product 91 79),26336701),((.product 79 70),61032191),((.product 69 8),151570873),((.product 85 8),57553000),((.product 67 8),7297644),((.product 70 8),105856457),((.product 82 8),326367171),((.product 17 9),10403159),((.product 57 9),66824221),((.product 82 9),172299273),((.product 25 12),25480509),((.product 72 12),21009755),((.product 88 12),121392373),((.product 90 12),9390827),((.product 43 12),46718562),((.product 79 9),22647253),((.product 23 9),6305140),((.product 47 9),3685689),((.product 79 79),11440959),((.product 82 57),21392070),((.product 82 52),24942054),((.product 82 71),50307353),((.product 88 4),110887496),((.product 90 4),9390827),((.product 47 4),786460),((.product 43 4),10223068),((.product 59 59),45949687),((.product 63 59),15082504),((.product 70 53),70891741),((.product 84 57),29567887),((.product 91 55),57162348),((.product 91 63),30516095),((.product 84 55),42354983),((.product 86 0),5807038),((.product 69 53),43432955),((.product 84 61),21546846),((.product 61 33),10534680),((.product 61 15),13936043),((.product 43 39),4203479),((.product 33 25),334352),((.product 25 25),2989020)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5468,1,177616310018,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,340737783456,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14544,5,219378792718,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,41762482700,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,51139146173,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,169365484936,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 43 25),10277440647),((.product 43 17),1230171404),((.product 25 19),1713403598),((.product 51 44),26537315022),((.five 6084321700),1607913),((.product 91 53),49487650378),((.product 87 0),120881241350),((.product 85 0),17839082295),((.product 55 44),8932183541),((.product 55 42),2736080060),((.product 55 41),12582242095),((.product 88 55),74483658043),((.product 55 0),35678164591),((.product 91 57),49487650378),((.product 88 57),31133556904),((.product 57 0),71356329181),((.product 82 0),79500692005),((.product 63 4),98975300756),((.product 72 4),107204833387),((.product 79 53),34531033749),((.product 85 79),11331576706),((.product 79 52),6459597573),((.product 79 59),6459597573),((.product 79 76),38299797722),((.product 82 79),55807516235),((.product 83 79),17507718514),((.product 72 7),176490471628),((.product 33 8),4877036091),((.product 50 8),65293303524),((.product 66 8),1045991696),((.product 85 8),132646651762),((.product 70 8),140796337698),((.product 82 8),276314808900),((.product 82 9),115178856595),((.product 25 12),22239433621),((.product 57 12),56086979666),((.product 88 12),29068189077),((.product 92 12),109689396359),((.product 91 8),118858458427),((.product 89 8),35211061429),((.product 92 8),32646651762),((.product 31 8),1436708187),((.product 88 79),36657617375),((.product 92 79),22379697647),((.product 82 57),62267113808),((.product 82 72),49068455233),((.product 88 4),29068189077),((.product 92 4),109689396359),((.product 87 57),49487650378),((.product 87 55),11191844991),((.product 85 61),3578462685),((.product 86 0),39750346002),((.product 84 53),116851644842),((.product 84 61),45909187693),((.product 51 17),7310231023),((.product 53 15),25348131587),((.product 61 15),8773022464),((.product 43 36),572128181),((.product 43 43),1328010220),((.product 25 25),2611732141)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨11169,1,230559469807,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14544,5,122209567931,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,28343467490,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,53742560242,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,210480326867,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,10,105818614677,⟨2,[(89,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10436,10,55115658077,⟨2,[(89,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨4923,10,8021104784,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4915,13,185709230126,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 44),14524998659),((.product 61 43),50643966155),((.product 61 48),19030115068),((.product 87 44),8034359618),((.product 84 21),6411221568),((.product 85 43),12387478686),((.product 61 36),1578328990),((.five 6084321700),3325612),((.five 5596976700),113631),((.product 90 61),1618633980),((.product 88 61),16881124731),((.product 87 0),64931698999),((.product 85 0),1970208796),((.product 75 43),13483897951),((.product 55 19),788083518),((.product 86 63),9796737767),((.product 91 57),90884406267),((.product 57 0),3940417592),((.product 86 59),34308786153),((.product 88 59),6158350224),((.product 82 44),7047882551),((.product 82 48),22325687139),((.product 84 4),7909789917),((.product 89 82),20107668715),((.product 88 82),55814217847),((.product 82 0),166983881864),((.product 63 4),69898872910),((.product 79 51),15819579835),((.product 87 79),2335681884),((.product 80 63),44760587245),((.product 77 27),934272754),((.product 69 8),41595727568),((.product 85 8),155083486150),((.product 70 8),17295627835),((.product 82 8),166980021233),((.product 83 8),101043013866),((.product 82 9),311493742560),((.product 88 12),112932471126),((.product 90 12),6158350224),((.product 22 12),3900524402),((.product 43 12),25402953383),((.product 43 9),96056879967),((.product 77 63),10974573454),((.product 91 8),90462310588),((.product 79 79),80000000000),((.product 60 4),31819322459),((.product 82 72),14874583105),((.product 88 4),90954541068),((.product 86 4),7909789917),((.product 82 50),4545249815),((.product 82 15),2254866004),((.product 87 59),50263874143),((.product 87 57),40620532124),((.product 84 57),43969372326),((.product 87 55),20144773671),((.product 72 53),32408712158),((.product 55 25),10502975903),((.product 86 0),73309526107),((.product 69 53),40289547341),((.product 69 61),60406524467),((.product 53 51),28136280282),((.product 84 53),9643856771),((.product 84 61),104992568285),((.product 91 44),8501495995),((.product 61 17),5362828556),((.product 61 15),28612270373),((.product 61 14),647453592)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5468,1,111522701227,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,370824454978,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14544,5,244877888854,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5919,6,51565317105,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,75397475841,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,145812161955,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 36 25),490411408),((.product 61 43),49218160979),((.product 87 47),8031470266),((.product 61 19),14391083430),((.five 6084321700),177840),((.five 5107759200),81134),((.product 91 53),72840517964),((.product 87 0),68751024426),((.product 85 0),75356498955),((.product 72 43),7375840037),((.product 72 47),6438288803),((.product 75 44),9673823953),((.product 86 55),5138501889),((.product 88 55),96058023279),((.product 55 0),150712997783),((.product 89 57),28257662679),((.product 88 57),36387477460),((.product 57 0),12440583537),((.product 91 82),44058351015),((.product 82 0),11260449057),((.product 63 4),63891165402),((.product 72 4),3245369489),((.product 79 51),77724963116),((.product 79 53),40452384865),((.product 79 69),2),((.product 79 75),35846582539),((.product 82 79),16259629569),((.product 83 79),72774954938),((.product 72 7),170201606304),((.product 69 8),89739386979),((.product 77 0),11260449056),((.product 85 8),91009670562),((.product 70 8),106425176208),((.product 82 8),314243566678),((.product 57 9),145681035948),((.product 88 12),24799213227),((.product 93 12),83166693962),((.product 91 8),52434027226),((.product 89 8),33510899843),((.product 60 4),52843796064),((.product 88 79),44517292244),((.product 82 57),72774954936),((.product 87 82),44058350998),((.product 93 4),55122111135),((.product 82 50),17),((.product 63 57),56515325463),((.product 84 57),12637272579),((.product 87 55),107801999701),((.product 75 17),685133589),((.product 69 53),69922963484),((.product 92 84),2),((.product 53 51),20701524303),((.product 84 53),78429765590),((.product 84 61),59629568936),((.product 21 0),33194558274),((.product 45 0),1291591523),((.product 91 47),8031470263),((.product 51 17),7113587945),((.product 61 15),12129159160),((.product 43 36),4620881822),((.product 25 25),2113751843)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 4927 (.normal d0) (.cut 13107 (.normal d1) (.cut 15812 (.normal d2) (.cut 4923 (.normal d3) (.normal d4)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 4927))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 4927))).push (cutRow 13107))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 4927))).push (flip (cutRow 13107))).push (cutRow 15812))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 4927))).push (flip (cutRow 13107))).push (flip (cutRow 15812))).push (cutRow 4923))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 4927))).push (flip (cutRow 13107))).push (flip (cutRow 15812))).push (flip (cutRow 4923)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩)
end H14Root10400.C006

namespace H14Root10400.C007
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(1,16383,-2,1996),(-1,16383,2,3788),(-1,16383,2,10531),(-1,16383,2,14548)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5212,1,35257868,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,215236696,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10400,6,150905274,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,149826294,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,37138627,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,459094,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,28290692,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1996,11,6967176,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12339,11,9459818,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨12595,11,113920164,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14532,5,46710127,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,4,120515917,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14528,5,85312253,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 43 25),1595937),((.product 43 17),3144891),((.product 43 33),319285),((.product 61 44),8595106),((.product 61 43),24575141),((.product 89 48),3952890),((.product 89 47),10528),((.product 89 21),1944967),((.product 69 21),91819),((.product 61 36),3285399),((.five 6084321700),3858),((.product 90 84),5241843),((.product 88 61),45604226),((.product 90 89),9302573),((.product 89 88),7282394),((.product 61 0),19574374),((.product 89 0),3124170),((.product 87 0),115675418),((.product 88 85),45850689),((.product 90 72),3124170),((.product 86 75),3124170),((.product 75 0),459094),((.product 70 21),376152),((.product 61 2),37175005),((.product 88 57),27304839),((.product 90 70),41960209),((.product 82 48),21825886),((.product 82 36),12802578),((.product 82 27),7154131),((.product 82 35),7051574),((.product 90 83),66011190),((.product 89 4),101241956),((.product 88 82),21134422),((.product 82 0),53691490),((.product 87 79),41434906),((.product 79 57),21597809),((.product 89 8),1976798),((.product 69 8),74009509),((.product 70 8),104236255),((.product 82 8),121137186),((.product 53 9),37597721),((.product 87 9),44300063),((.product 57 9),75195443),((.product 82 9),124041340),((.product 84 12),19534794),((.product 61 12),35975685),((.product 87 12),3124170),((.product 69 12),90168759),((.product 61 13),3021292),((.product 88 12),3124170),((.product 90 9),41592788),((.product 34 8),15046801),((.product 80 0),26503789),((.product 88 7),54133850),((.product 79 79),70300376),((.product 81 79),3390459),((.product 88 79),61196701),((.product 90 79),10180473),((.product 89 83),85502585),((.product 70 53),92157926),((.product 84 57),40469790),((.product 87 55),45597678),((.product 87 63),39312959),((.product 63 61),41943112),((.product 87 85),22150031),((.product 86 0),182943661),((.product 88 86),4770289),((.product 89 87),1169927),((.product 89 53),13270629),((.product 84 53),64928753),((.product 84 61),45885976),((.product 61 30),15588896),((.product 43 36),300921),((.product 47 47),893038),((.product 33 17),55091)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5212,1,77221929,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,161616291,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5919,6,28539530,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,39142469,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,363527453,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,10485729,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,3725275,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨12595,11,128054931,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,12,121210090,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11460,12,66476302,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 91 25),3503923),((.product 61 44),45717447),((.product 61 43),24470727),((.product 61 34),9373192),((.product 53 34),13323236),((.product 61 36),1746504),((.five 6085881700),1901),((.five 6084321700),3945),((.product 88 61),32813142),((.product 91 53),17881841),((.product 91 90),1862777),((.product 91 87),21302616),((.product 90 88),48202752),((.product 89 0),56388738),((.product 87 0),119715343),((.product 88 85),14111150),((.product 85 0),2408420),((.product 55 43),640984),((.product 88 63),17442586),((.product 52 43),5865979),((.product 91 57),21036526),((.product 82 47),88474),((.product 83 48),10729265),((.product 82 40),3817473),((.product 82 21),8540389),((.product 82 38),5322465),((.product 82 27),1249963),((.product 90 4),22489261),((.product 89 4),100870033),((.product 88 83),47522438),((.product 82 0),65628494),((.product 85 4),18928618),((.product 75 4),19545158),((.product 76 4),2202689),((.product 83 4),113810579),((.product 89 79),53877459),((.product 87 79),40941897),((.product 90 80),8212291),((.product 84 8),54887146),((.product 69 8),296835320),((.product 70 8),20952987),((.product 82 8),228433518),((.product 61 9),47869244),((.product 53 9),8624968),((.product 52 9),7134817),((.product 57 9),10352487),((.product 87 10),7204328),((.product 75 10),114075273),((.product 88 10),89913795),((.product 43 10),16321714),((.product 34 8),17358677),((.product 79 79),36582841),((.product 82 75),15318856),((.product 82 71),52213683),((.product 82 69),491204),((.product 88 4),128516888),((.product 89 82),19111736),((.product 90 82),21423591),((.product 84 83),10978647),((.product 39 4),3019009),((.product 83 25),1246404),((.product 87 76),32088075),((.product 70 57),65649762),((.product 87 70),491204),((.product 90 57),27188859),((.product 70 53),14834428),((.product 84 57),28260966),((.product 75 55),3725275),((.product 87 75),39140815),((.product 87 55),4614201),((.product 90 55),23880919),((.product 87 63),22123102),((.product 87 85),18628933),((.product 88 0),89725221),((.product 69 53),8351712),((.product 88 86),20404703),((.product 91 88),63227386),((.product 90 87),33964321),((.product 89 89),27573610),((.product 91 91),14860621),((.product 90 61),7972874),((.product 84 53),98963554),((.product 84 61),79780683),((.product 91 36),10100),((.product 91 39),16917083),((.product 91 16),2833288),((.product 91 34),1841456),((.product 88 40),1053528),((.product 88 48),4601130),((.product 88 45),409337),((.product 91 43),11366879),((.square #[8,3,2,-6,-10,2,-6,-6,-2,1,12,1,5,4]),109156)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5468,1,42043494,⟨2,[(82,2),(86,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,177664599,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10400,6,34193891,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,409381401,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,7569217,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,11203160,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1996,11,30840334,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12595,11,103588010,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,12,179153008,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10452,12,4362886,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 88 29),117206),((.product 61 44),27381745),((.product 61 43),25523120),((.product 61 48),26045768),((.product 61 34),21310751),((.product 53 34),7569217),((.five 6085884200),636),((.five 6084321700),4884),((.product 88 84),17210622),((.product 88 61),31458410),((.product 92 87),6450082),((.product 89 88),78816916),((.product 87 86),1732573),((.product 90 0),68995085),((.product 87 0),64065294),((.product 88 85),18534592),((.product 92 75),89287141),((.product 88 55),7620918),((.product 70 21),3273062),((.product 92 57),28218862),((.product 82 24),3549139),((.product 83 43),5339597),((.product 82 48),11957239),((.product 82 47),16577319),((.product 82 36),12221316),((.product 82 27),1070343),((.product 82 35),11957837),((.product 84 4),5929844),((.product 90 4),10849012),((.product 89 4),78483912),((.product 88 82),19207721),((.product 88 83),82787005),((.product 75 4),177114900),((.product 83 4),34546692),((.product 90 79),7549318),((.product 90 78),7542585),((.product 87 79),38481069),((.product 83 79),85339597),((.product 33 8),27283924),((.product 84 8),107266538),((.product 69 8),88461395),((.product 70 8),179496533),((.product 61 9),2276002),((.product 53 9),66672552),((.product 57 9),74241769),((.product 82 9),78107920),((.product 92 9),2470806),((.product 47 8),23832756),((.product 80 0),51417115),((.product 88 4),168970602),((.product 87 82),2879115),((.product 89 83),50340757),((.product 89 82),29868485),((.product 90 57),10076231),((.product 70 53),23660126),((.product 84 57),43528760),((.product 70 17),7334017),((.product 87 75),43784609),((.product 90 55),20292056),((.product 87 63),47973338),((.product 87 85),20452747),((.product 88 0),82283143),((.product 86 0),10874896),((.product 88 88),20058603),((.product 92 88),71784320),((.product 89 87),12900164),((.product 90 87),11670930),((.product 92 92),5789352),((.product 89 89),40089622),((.product 90 61),26951591),((.product 84 53),86710256),((.product 84 61),87057521),((.product 92 43),21021747),((.product 61 25),1536586)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5212,1,46919910,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,211145809,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,6,441808436,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,15278490,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,6686864,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1996,11,40233046,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨12595,11,39735881,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10436,12,198191564,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 61 44),37842789),((.product 61 43),23292162),((.product 61 48),9916708),((.product 87 44),9365960),((.product 61 39),3872912),((.product 87 39),11128098),((.five 6084321700),5793),((.product 93 61),1256894),((.product 88 84),23629043),((.product 88 61),17827753),((.product 93 90),27089257),((.product 89 88),42202413),((.product 90 0),58295140),((.product 92 0),27852611),((.product 87 0),8078407),((.product 88 85),14563686),((.product 85 0),10640876),((.product 93 75),113212149),((.product 88 75),19476941),((.product 70 43),32725860),((.product 70 47),5465703),((.product 93 57),3693001),((.product 82 43),11894870),((.product 82 48),19912064),((.product 82 47),4246476),((.product 82 22),8379571),((.product 82 39),839932),((.product 88 83),77132758),((.product 90 79),15278490),((.product 89 79),25983065),((.product 92 79),38738445),((.product 83 79),80000000),((.product 90 80),29320801),((.product 80 75),9707139),((.product 33 8),24269090),((.product 84 8),124371941),((.product 70 8),210330666),((.product 61 9),30609803),((.product 53 9),72430669),((.product 57 9),96909811),((.product 82 9),155078070),((.product 93 9),4490018),((.product 34 8),13100495),((.product 47 8),14991170),((.product 80 0),154724876),((.product 83 57),15278490),((.product 82 63),21232381),((.product 87 83),15062534),((.product 92 82),45771080),((.product 91 82),44408883),((.product 84 82),51543195),((.product 82 15),10798277),((.product 75 57),30482405),((.product 85 57),4600326),((.product 90 57),11649188),((.product 70 53),118191564),((.product 70 61),55042337),((.product 84 57),37023227),((.product 92 75),18606385),((.product 92 55),6025014),((.product 90 55),29484969),((.product 87 63),38601725),((.product 87 85),29547891),((.product 92 85),13525985),((.product 88 86),22386002),((.product 93 88),58658821),((.product 90 87),15586628),((.product 92 92),24212693),((.product 92 90),36853362),((.product 90 90),15571092),((.product 90 61),9682281),((.product 84 53),91608794),((.product 84 61),79398742),((.product 88 19),4473290),((.product 88 47),1417333),((.product 88 46),279655),((.product 61 33),3872912)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨11169,1,303954991,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5919,6,25171911,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,6,41908731,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,368343405,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,26588873,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10436,12,234032090,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 34 25),8915191),((.product 61 44),12146697),((.product 61 43),5024380),((.product 61 48),28688477),((.product 93 48),11348198),((.product 93 47),6458012),((.product 93 31),1126901),((.five 6085881700),35),((.five 6085884200),71),((.five 6084321700),5631),((.product 94 50),708481),((.product 88 84),689727),((.product 88 61),40466764),((.product 94 93),32864138),((.product 89 88),18897687),((.product 61 0),66622213),((.product 89 0),29960408),((.product 87 0),210833507),((.product 88 85),47624505),((.product 85 0),14182121),((.product 70 21),2760575),((.product 94 70),70035424),((.product 88 70),82638050),((.product 82 44),14369660),((.product 82 48),23405710),((.product 82 40),5317775),((.product 82 36),19040633),((.product 84 4),2358825),((.product 92 4),17186914),((.product 88 82),65747031),((.product 88 83),24207126),((.product 82 0),271919150),((.product 63 4),19037299),((.product 87 79),145864),((.product 90 80),19429048),((.product 84 8),141908731),((.product 82 8),96361742),((.product 53 9),124500938),((.product 87 9),7903730),((.product 57 9),124500938),((.product 82 9),270985622),((.product 90 10),708481),((.product 93 12),28622630),((.product 88 9),32998541),((.product 94 9),56280475),((.product 80 80),4484268),((.product 79 78),67364034),((.product 86 78),9474891),((.product 82 70),57791207),((.product 85 82),45765785),((.product 88 4),15653261),((.product 92 83),3067306),((.product 89 83),22115024),((.product 93 82),14436341),((.product 84 83),10493853),((.product 87 59),25928318),((.product 75 57),28364243),((.product 87 67),2242134),((.product 90 57),14890602),((.product 84 57),58149615),((.product 70 17),33333611),((.product 70 25),30006),((.product 87 75),19078975),((.product 87 55),12360909),((.product 87 63),7607835),((.product 93 63),4373828),((.product 75 61),31289852),((.product 87 85),48951865),((.product 93 85),17167118),((.product 85 61),48956033),((.product 86 0),233044384),((.product 86 86),10982496),((.product 90 87),946030),((.product 93 89),56984788),((.product 87 84),27127527),((.product 93 61),49608252),((.product 90 61),27522401),((.product 84 53),35073974),((.product 84 61),78899771),((.product 47 34),3720775)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5212,1,23506788,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,209259877,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5150,6,33296486,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,168675720,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,235185751,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,12555344,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1740,11,125366048,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10432,2,178962336,⟨5,[(44,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5947,2,13191649,⟨2,[(94,1)]⟩,⟨5,[(44,1)]⟩⟩],[((.product 25 0),6095347),((.product 61 44),17973217),((.product 61 43),7334888),((.product 61 47),3685008),((.product 90 43),1391745),((.product 87 44),5493631),((.product 87 24),1186576),((.product 61 31),2739812),((.product 61 36),4811327),((.product 94 19),3939582),((.product 87 38),1186576),((.five 6084319200),230),((.five 5938618575),21),((.five 6084321700),6749),((.product 88 61),49667092),((.product 94 86),40854740),((.product 94 88),7491171),((.product 87 0),141282496),((.product 88 85),46613621),((.product 55 43),7057497),((.product 55 34),8125097),((.product 55 0),17820759),((.product 70 47),6119625),((.product 88 70),32979116),((.product 18 4),1842754),((.product 82 20),5828764),((.product 82 48),14593137),((.product 82 47),1347556),((.product 82 16),8102288),((.product 82 36),11148861),((.product 82 27),6723904),((.product 82 35),16970921),((.product 90 4),20831333),((.product 92 4),11202710),((.product 84 81),16224447),((.product 61 5),74449373),((.product 83 80),29360297),((.product 85 8),33834249),((.product 70 8),152009542),((.product 53 9),121994272),((.product 57 9),83518743),((.product 82 9),111395287),((.product 85 10),614830),((.product 87 12),45255204),((.product 88 9),13272338),((.product 21 9),758913),((.product 88 7),64515564),((.product 79 78),69696381),((.product 86 78),26427323),((.product 86 79),4044338),((.product 83 63),10303619),((.product 93 82),14208043),((.product 19 4),4481084),((.product 47 4),5915737),((.product 44 4),6145982),((.product 57 57),1528520),((.product 87 70),9788023),((.product 94 57),4536979),((.product 70 53),49123083),((.product 84 57),9240810),((.product 67 17),4481084),((.product 70 25),4463471),((.product 67 25),1907212),((.product 87 75),39322324),((.product 85 62),614830),((.product 87 85),31406220),((.product 86 0),186103097),((.product 86 86),6404209),((.product 87 87),4894011),((.product 94 87),2134998),((.product 94 61),27928050),((.product 84 53),78210596),((.product 21 0),348992),((.product 85 33),243484),((.product 85 17),4447813),((.product 85 25),970360),((.product 94 17),8306178),((.product 61 25),10523720)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14532 (.normal d0) (.cut 11716 (.normal d1) (.cut 10708 (.normal d2) (.cut 10692 (.normal d3) (.cut 10436 (.normal d4) (.normal d5))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 14532))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 14532))).push (cutRow 11716))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 14532))).push (flip (cutRow 11716))).push (cutRow 10708))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 14532))).push (flip (cutRow 11716))).push (flip (cutRow 10708))).push (cutRow 10692))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 14532))).push (flip (cutRow 11716))).push (flip (cutRow 10708))).push (flip (cutRow 10692))).push (cutRow 10436))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((base.push (flip (cutRow 14532))).push (flip (cutRow 11716))).push (flip (cutRow 10708))).push (flip (cutRow 10692))).push (flip (cutRow 10436)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C007

namespace H14Root10400.C008
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(-1,16383,2,1996),(1,16383,-2,1485),(1,16383,-2,13660)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5212,1,42358674484,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,107378167611,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,188421052617,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4915,3,89736842105,⟨2,[(72,2),(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11716,3,47763157898,⟨2,[(89,1)]⟩,⟨2,[(72,2),(85,1)]⟩⟩,⟨10432,5,193026315809,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,44975633539,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,101603313836,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,86052631594,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,98684210521,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 61 43),31817738788),((.product 61 47),8105263157),((.product 61 36),104288496),((.five 6085884200),23270),((.five 6084321700),1430677),((.product 61 0),23162768045),((.product 53 0),58947368425),((.product 86 0),23289473688),((.product 85 0),35657894727),((.product 55 0),43094541926),((.product 75 0),24736842074),((.product 89 70),3),((.product 82 44),2763157895),((.product 82 43),18131578951),((.product 82 37),8868421051),((.product 82 35),16026315792),((.product 87 79),22368421053),((.product 79 63),31578947361),((.product 79 52),40921052622),((.product 25 8),11686159837),((.product 86 8),65557992182),((.product 66 8),70896686166),((.product 85 8),65557992172),((.product 77 2),47763157877),((.product 70 8),238952241677),((.product 69 10),1),((.product 58 12),4215399618),((.product 89 12),10),((.product 56 55),13737816764),((.product 79 60),9342105274),((.product 79 79),29736842108),((.product 60 4),15921052649),((.product 88 79),2),((.product 89 79),20460526304),((.product 83 73),9342105263),((.product 87 82),4802631581),((.product 86 82),54144736840),((.product 73 70),5),((.product 73 57),7894736857),((.product 73 55),13157894740),((.product 58 57),7894736827),((.product 58 52),8),((.product 57 57),64210526305),((.product 58 55),1452241714),((.product 85 58),5852826508),((.product 54 52),1),((.product 90 58),5852826509),((.product 90 57),2),((.product 72 55),33421052639),((.product 87 55),5126705659),((.product 55 54),19683235875),((.product 87 85),2),((.product 87 53),41057504868),((.product 88 0),52368421048),((.product 89 0),11705653030),((.product 61 54),11978557478),((.product 86 61),11581384023),((.product 84 53),61184210528),((.product 84 61),10857699819),((.product 61 33),1),((.product 61 26),2341130610),((.product 84 25),11118421045)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5212,1,95797732,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,9433673,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10913,1,21596288,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨11169,1,169514824,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4659,3,29338916,⟨2,[(72,2),(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4915,3,139296795,⟨2,[(72,2),(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨15808,3,38700441,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11716,5,5390977,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,49859088,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,261563961,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14387,6,4567305,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1484,9,118278045,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,56661955,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 90 25),1780824),((.product 90 17),11014986),((.product 61 48),7440604),((.product 93 48),99794),((.product 61 27),5886706),((.five 5353071702),118),((.five 6084321650),27),((.five 5107759150),119),((.five 5596040400),63),((.five 6084321700),1561),((.product 92 53),27880725),((.product 93 89),2789181),((.product 86 0),34618470),((.product 90 85),495606),((.product 85 0),49953289),((.product 63 46),2660211),((.product 72 44),979389),((.product 72 43),6917688),((.product 63 21),2656999),((.product 72 27),4050143),((.product 89 63),8636548),((.product 75 0),54843976),((.product 89 58),17238228),((.product 86 2),20969656),((.product 92 70),3268856),((.product 75 2),15751500),((.product 89 73),16209064),((.product 92 76),21214058),((.product 59 0),11177162),((.product 59 2),32557756),((.product 83 44),10618416),((.product 82 35),12281424),((.product 90 83),39274779),((.product 92 82),34687629),((.product 72 4),25191352),((.product 60 17),1037491),((.product 60 53),40338670),((.product 86 79),24124358),((.product 60 55),8844700),((.product 79 58),41901457),((.product 79 73),18526400),((.product 14 8),7285657),((.product 25 8),8019757),((.product 30 8),27441310),((.product 86 8),54108210),((.product 92 77),3268856),((.product 85 8),33468687),((.product 63 8),141805523),((.product 67 8),116247970),((.product 93 12),22693526),((.product 87 12),25331977),((.product 56 55),13333333),((.product 34 8),41682926),((.product 44 8),6024136),((.product 79 2),52832978),((.product 78 0),89029069),((.product 87 83),44981321),((.product 86 82),73811271),((.product 83 50),18999935),((.product 82 14),286085),((.product 59 58),11952012),((.product 86 73),5578362),((.product 46 2),91835),((.product 72 55),54718168),((.product 63 54),29906280),((.product 86 72),10446896),((.product 63 53),7456736),((.product 93 85),4577228),((.product 87 61),4038958),((.product 92 0),13058898),((.product 88 0),77370571),((.product 90 0),6217833),((.product 66 61),13301056),((.product 93 53),14314588),((.product 90 27),4803525),((.product 90 21),3496609),((.product 92 24),3909547),((.product 90 44),5045386),((.product 61 26),2701051),((.product 61 14),9256716)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5212,1,42431003,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,12259523,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,39352390,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4659,3,153663401,⟨2,[(54,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4915,3,41549241,⟨2,[(56,2),(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11716,5,57789139,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,95746996,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,4498301,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,150886685,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,6,118377663,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,113719111,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,9421960,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,160304588,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 93 25),1600601),((.product 92 18),307284),((.product 54 43),57312490),((.product 54 20),3315516),((.product 90 50),9954295),((.product 90 61),19732546),((.product 92 84),6147060),((.product 90 86),52642517),((.product 92 86),31340402),((.product 92 87),11203806),((.product 92 85),26393454),((.product 87 0),35914272),((.product 90 63),37148401),((.product 92 74),7706274),((.product 92 75),10106964),((.product 72 0),9513410),((.product 14 2),55820),((.product 30 2),1401313),((.product 93 57),40504058),((.product 86 2),74845633),((.product 68 2),8947105),((.product 66 2),2579281),((.product 87 2),3872988),((.product 85 2),29224706),((.product 63 2),58944126),((.product 92 73),21188296),((.product 60 53),28119916),((.product 87 60),39933380),((.product 79 52),2893782),((.product 79 58),57014486),((.product 79 73),54735272),((.product 50 8),31599841),((.product 86 8),58445434),((.product 71 8),51811313),((.product 70 8),96637597),((.product 63 10),37968646),((.product 63 11),80820393),((.product 25 12),9838097),((.product 50 12),30178762),((.product 86 12),13224199),((.product 87 12),43225657),((.product 90 12),22755012),((.product 56 55),11446690),((.product 87 56),33891084),((.product 93 8),61303746),((.product 90 8),33996592),((.product 56 53),45800192),((.product 34 8),12901474),((.product 92 6),24969),((.product 79 79),16970063),((.product 90 79),13052909),((.product 86 82),23384887),((.product 92 2),3625488),((.product 70 61),23514780),((.product 38 2),2458084),((.product 72 72),27655124),((.product 72 63),13493794),((.product 63 53),26906197),((.product 85 61),5723345),((.product 87 51),77465),((.product 93 0),16775136),((.product 69 61),16797669),((.product 66 61),33656313),((.product 92 90),4566222),((.product 86 86),6623286),((.product 93 93),4827712),((.product 93 90),6477445),((.product 86 51),35343481),((.product 93 35),4300837),((.product 93 39),22014),((.product 93 20),5823331),((.product 93 43),13223300),((.product 93 44),5886811),((.product 93 28),2884042),((.product 61 33),1370326),((.product 54 25),19781011)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5468,1,172192596526,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,180000000000,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨819,3,32628147994,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4659,3,35307213836,⟨2,[(72,2),(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4915,3,100174182659,⟨2,[(72,2),(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11716,3,48145717970,⟨2,[(89,1)]⟩,⟨2,[(72,2),(85,1)]⟩⟩,⟨14528,5,35384254343,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,205308327960,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,6,13205856975,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,31070649700,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,132729391072,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,13853660965,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 90 25),484338258),((.product 90 17),149332948),((.product 61 47),16812533187),((.product 61 36),227414094),((.five 6084321700),1562500),((.product 90 86),3596298263),((.product 91 0),13145717970),((.product 53 0),175512212698),((.product 86 0),1936608701),((.product 92 0),38282079667),((.product 75 0),31280484336),((.product 53 2),6198702875),((.product 87 2),4285324850),((.product 73 0),34862085641),((.product 82 44),24723355837),((.product 82 43),10814619207),((.product 82 21),7778635364),((.product 82 35),6683389593),((.product 79 50),64884723697),((.product 60 53),8570649700),((.product 92 79),15301062448),((.product 87 79),46855834692),((.product 33 8),28264317682),((.product 56 19),2346298263),((.product 86 8),137394964158),((.product 92 8),9938462414),((.product 85 8),27955984981),((.product 70 8),247940434650),((.product 83 8),58550168778),((.product 25 12),12384140560),((.product 87 12),33890924865),((.product 70 12),17141299401),((.product 89 12),31962043920),((.product 22 12),2382168323),((.product 43 12),19321251802),((.product 42 12),3428259880),((.product 44 12),9907328567),((.product 90 8),75983605780),((.product 34 8),11479575969),((.product 60 4),75834929455),((.product 78 0),24563879618),((.product 89 79),7557638151),((.product 60 44),8570649700),((.product 83 73),15115276303),((.product 82 73),30684143404),((.product 86 83),10480270519),((.product 86 82),55618658974),((.product 90 4),23506670523),((.product 73 57),22653701737),((.product 58 57),31224351437),((.product 57 57),22653701737),((.product 88 2),4285324850),((.product 55 54),23422210423),((.product 63 53),2371946825),((.product 87 53),40230552606),((.product 88 0),91247819161),((.product 86 86),3596298263),((.product 92 61),4285324850),((.product 84 61),12966035804),((.product 19 0),1069516612),((.product 48 0),1714751005),((.product 90 21),3664703121),((.product 90 43),6356839775),((.product 90 44),13687748900),((.product 61 18),12342221042),((.product 61 25),5464129940),((.product 84 25),12108183835)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5212,1,10110527,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,13200417,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,324965302,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1823,5,30969820,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4895,5,62618404,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5919,5,55891560,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10436,5,26421096,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10692,5,6169650,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11716,5,62618404,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14788,5,39206151,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,96171575,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14387,6,49965049,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14387,9,221692044,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 88 49),611900),((.product 91 17),2220331),((.product 25 0),29914192),((.product 17 0),27417966),((.product 61 20),7247566),((.product 61 47),607847),((.product 61 16),9510784),((.product 61 19),8301168),((.product 61 36),8493653),((.product 61 27),9198756),((.product 90 61),20752920),((.product 91 86),14956468),((.product 91 62),32886040),((.product 86 0),95786605),((.product 85 0),15130333),((.product 88 63),45375802),((.product 88 72),15712853),((.product 88 55),15712853),((.product 91 58),3278717),((.product 89 57),22961432),((.product 90 52),4589247),((.product 88 52),4021923),((.product 89 67),40107792),((.product 82 43),40904072),((.product 83 43),6066316),((.product 82 16),180328),((.product 83 16),10361770),((.product 82 39),1475043),((.product 91 83),49004594),((.product 79 14),1225825),((.product 79 15),14963175),((.product 84 79),12283581),((.product 87 79),23559149),((.product 85 79),14036207),((.product 69 8),134729356),((.product 77 0),266389083),((.product 67 8),158546840),((.product 70 8),113677578),((.product 82 10),6129127),((.product 18 12),23033361),((.product 33 12),16103901),((.product 88 12),104271140),((.product 89 12),57831606),((.product 22 12),2038315),((.product 34 12),11810473),((.product 43 12),44391089),((.product 90 11),15712853),((.product 90 10),34252196),((.product 56 55),38507127),((.product 90 8),55476198),((.product 89 8),87210893),((.product 91 8),5772861),((.product 79 27),1039419),((.product 79 19),32635322),((.product 79 20),4234670),((.product 86 82),76593826),((.product 83 15),1639162),((.product 83 14),1262296),((.product 70 52),26400835),((.product 52 52),57401048),((.product 58 55),111803382),((.product 86 52),38841443),((.product 55 54),53905925),((.product 87 61),29029774),((.product 88 0),97863417),((.product 86 86),17126098),((.product 89 88),18524147),((.product 89 89),16958940),((.product 86 51),38816116),((.product 91 91),5548905),((.product 38 0),22360676),((.product 19 0),11378902),((.product 39 0),2328055),((.product 91 35),808005),((.product 91 27),5165408),((.product 45 0),15415008),((.product 88 16),1223799),((.product 91 21),1733490),((.product 91 34),2323628),((.product 91 20),213384),((.product 91 41),315612),((.product 91 45),5762486),((.product 61 30),25659261),((.product 61 15),16296386),((.product 61 25),18109797)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5212,1,7463768,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,143550725,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,223304348,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10432,5,199275362,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,110405797,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,5217391,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,32898551,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,154666667,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,4260870,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11716,12,34550725,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11717,12,14811594,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4890,5,69594203,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 17 0),7565217),((.product 61 43),24133333),((.product 61 36),7368116),((.five 6084321700),1050),((.product 61 0),56507246),((.product 53 0),41202899),((.product 86 0),45782609),((.product 90 0),1434783),((.product 85 0),35811594),((.product 63 41),2144928),((.product 55 0),107420290),((.product 58 19),3478261),((.product 61 2),2144928),((.product 87 2),956522),((.product 75 2),4289855),((.product 88 59),2028986),((.product 82 44),2324638),((.product 82 43),16776812),((.product 82 37),4115942),((.product 82 34),857971),((.product 84 4),33057971),((.product 88 82),2144928),((.product 72 4),4260870),((.product 73 4),3507246),((.product 89 79),15985507),((.product 79 69),1681159),((.product 78 63),2144928),((.product 79 72),24869565),((.product 60 55),4057971),((.product 79 57),8724638),((.product 79 73),48028986),((.product 79 76),31971014),((.product 84 8),22485507),((.product 61 8),94362319),((.product 89 8),104442029),((.product 86 8),22362319),((.product 90 8),170137681),((.product 85 8),29724638),((.product 70 8),218681159),((.product 56 4),4260870),((.product 79 56),19652174),((.product 56 55),4159420),((.product 77 63),26000000),((.product 47 8),21463768),((.product 88 79),840580),((.product 82 71),57391304),((.product 87 82),3492754),((.product 86 82),82956522),((.product 82 25),4272464),((.product 89 73),1753623),((.product 70 57),4057971),((.product 57 57),79420290),((.product 58 55),51594203),((.product 90 58),28956522),((.product 90 57),1347826),((.product 88 2),3217391),((.product 87 55),29934783),((.product 55 54),6275362),((.product 63 54),4289855),((.product 86 72),2608696),((.product 89 72),2130435),((.product 90 90),14384058),((.product 85 61),24753623),((.product 87 53),14413043),((.product 88 0),100340580),((.product 89 54),2130435),((.product 86 61),11086957),((.product 89 84),16528986),((.product 84 53),27652174),((.product 84 61),60710145),((.product 44 0),565217),((.product 61 33),7773913)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨5212,1,21760221760,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5468,1,78236781480,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,212458466783,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10400,6,186728849432,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,143881553071,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,39391095878,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,104226180442,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,80487348055,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11460,5,49642074507,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨4891,5,83187428593,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 44),4785712948),((.product 61 43),25291491075),((.product 86 34),704837894),((.five 6084321700),1688538),((.product 91 53),14768219363),((.product 88 86),1762094735),((.product 53 0),155459534378),((.product 86 0),71820531550),((.product 54 0),25615740481),((.product 90 84),4177014853),((.product 90 86),11921765841),((.product 90 85),29963336517),((.product 88 63),23589556292),((.product 91 55),3640875803),((.product 88 55),12028244461),((.product 75 0),46048210373),((.product 90 63),56829240883),((.product 58 0),71865857542),((.product 85 2),6815287221),((.product 75 2),31892266487),((.product 88 59),1231480961),((.product 82 44),5213050889),((.product 82 43),16985297147),((.product 82 37),8633552471),((.product 82 34),9928414901),((.product 88 82),24821037253),((.product 90 82),10422824071),((.product 63 4),18474274690),((.product 79 49),1697664400),((.product 84 79),51321196456),((.product 89 79),8179843045),((.product 85 79),216234946),((.product 85 60),9130846023),((.product 60 55),17749808020),((.product 79 70),29594313648),((.product 79 59),27131351726),((.product 79 76),16359686089),((.product 61 8),44368526531),((.product 66 8),140486973460),((.product 69 8),18001348542),((.product 70 8),163544230301),((.product 82 8),35886947238),((.product 90 10),32411642412),((.product 79 79),22162349460),((.product 88 79),14797156824),((.product 87 83),30143282576),((.product 87 82),20843025978),((.product 86 82),81621153378),((.product 84 83),30529209043),((.product 82 25),8009702010),((.product 76 59),2462961922),((.product 86 73),21083890543),((.product 70 57),2462961922),((.product 57 57),31034256710),((.product 58 55),62250191980),((.product 85 58),5868404787),((.product 87 57),37019160533),((.product 86 57),4696297129),((.product 89 57),1231480961),((.product 70 53),15286846098),((.product 87 55),15040175310),((.product 63 54),15286846098),((.product 86 63),11167612519),((.product 90 0),35260343504),((.product 85 61),6249086925),((.product 90 88),12824539716),((.product 87 86),5043359368),((.product 87 53),8235283100),((.product 88 0),130550654605),((.product 69 53),8769642824),((.product 86 86),9847773969),((.product 91 91),17001554569),((.product 86 61),7159446349),((.product 89 61),9237137345),((.product 84 53),50519375925),((.product 84 61),59756513270),((.product 90 34),5129815887),((.product 90 43),2875840497),((.product 61 33),9435822517),((.product 86 25),3991459235)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨5468,1,86666666670,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,226666666666,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10432,5,159166666678,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,167499999987,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,46666666667,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,26666666669,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,113333333330,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,173333333335,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 61 43),18666666669),((.product 53 43),6666666667),((.product 86 44),1291666668),((.product 86 47),9375000001),((.product 86 23),2666666667),((.product 61 36),12000000000),((.five 6084321700),166667),((.product 88 86),6666666667),((.product 53 0),166666666653),((.product 91 0),13333333328),((.product 86 0),76666666668),((.product 85 0),76666666669),((.product 90 85),6666666669),((.product 55 44),14666666670),((.product 55 22),25333333333),((.product 88 55),1),((.product 75 0),80000000017),((.product 57 44),17166666667),((.product 57 43),9499999996),((.product 57 21),26666666661),((.product 59 43),1),((.product 82 44),2666666667),((.product 82 35),2666666666),((.product 63 4),80000000014),((.product 79 49),7499999998),((.product 87 79),10833333339),((.product 79 55),833333334),((.product 61 8),13333333333),((.product 86 8),73333333330),((.product 85 8),73333333326),((.product 67 8),6666666655),((.product 70 8),200000000002),((.product 79 56),79166666664),((.product 83 9),66666666665),((.product 61 12),33333333342),((.product 91 13),1),((.product 78 0),14166666666),((.product 79 34),2499999999),((.product 79 23),2500000001),((.product 79 47),4166666667),((.product 79 41),2499999996),((.product 83 83),26666666667),((.product 86 83),13124999999),((.product 91 82),36666666667),((.product 84 82),36666666664),((.product 82 25),21333333336),((.product 86 70),13333333333),((.product 91 57),13333333336),((.product 87 55),20000000000),((.product 91 55),63333333336),((.product 84 55),16666666667),((.product 87 53),33333333330),((.product 88 0),126666666671),((.product 86 86),6666666667),((.product 91 86),6666666667),((.product 89 61),13333333333),((.product 84 53),53333333334),((.product 84 61),46666666666),((.product 61 26),5333333333),((.product 61 15),4000000000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 15812 (.cut 115 (.normal d0) (.cut 823 (.cut 124 (.cut 179 (.normal d1) (.normal d2)) (.normal d3)) (.normal d4))) (.cut 11717 (.normal d5) (.cut 11460 (.normal d6) (.normal d7))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 15812)).push (cutRow 115))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((((base.push (cutRow 15812)).push (flip (cutRow 115))).push (cutRow 823)).push (cutRow 124)).push (cutRow 179))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((((base.push (cutRow 15812)).push (flip (cutRow 115))).push (cutRow 823)).push (cutRow 124)).push (flip (cutRow 179)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 15812)).push (flip (cutRow 115))).push (cutRow 823)).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (cutRow 15812)).push (flip (cutRow 115))).push (flip (cutRow 823)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((base.push (flip (cutRow 15812))).push (cutRow 11717))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((base.push (flip (cutRow 15812))).push (flip (cutRow 11717))).push (cutRow 11460))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 62 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 62 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=(((base.push (flip (cutRow 15812))).push (flip (cutRow 11717))).push (flip (cutRow 11460)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 62 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 62 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩),p3⟩),p4⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p5,(Bool.and_eq_true_iff.mpr ⟨p6,p7⟩)⟩)⟩)
end H14Root10400.C008

namespace H14Root10400.C009
open H14Moment H14Packet H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(-1,16383,2,1996),(1,16383,-2,1485),(-1,16383,2,13660)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5919,5,4843750001,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,162168898809,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,94709821426,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,109687500001,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,9687500000,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,74218750001,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,159531250001,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11169,12,255937500000,⟨2,[(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10448,5,3433779762,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5468,1,125781250001,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 61 44),12658482143),((.product 61 43),39154017857),((.product 61 20),1625000000),((.product 61 39),686755952),((.product 61 36),6844494048),((.five 6084321700),253906),((.product 90 86),7656250000),((.product 53 0),27499999999),((.product 86 0),60312500001),((.product 55 0),69999999999),((.product 57 21),1406250000),((.product 90 57),12578125000),((.product 57 0),11249999999),((.product 89 57),45000000000),((.product 59 2),1),((.product 82 43),24843749999),((.product 86 4),19841889881),((.product 82 0),50011160714),((.product 87 4),3433779762),((.product 89 82),8437500001),((.product 57 4),128597470239),((.product 79 15),1825892857),((.product 88 79),1992187500),((.product 79 66),6941964286),((.product 87 79),33498883929),((.product 85 79),4029017858),((.product 79 75),43839285715),((.product 61 8),7183779759),((.product 86 8),12812500001),((.product 88 8),78749999997),((.product 77 0),178761160713),((.product 85 8),12031250000),((.product 63 8),50000000001),((.product 67 8),162968750005),((.product 82 8),26874999993),((.product 79 56),62299107139),((.product 77 55),54843750000),((.product 85 56),9687500000),((.product 90 8),63593749999),((.product 81 0),32020089286),((.product 90 79),21796875000),((.product 79 39),3165178572),((.product 79 42),2185267857),((.product 83 83),32656249999),((.product 83 73),43593750001),((.product 82 71),55781250000),((.product 89 4),5470610119),((.product 86 82),41015625000),((.product 90 4),15624999999),((.product 82 25),17812500000),((.product 86 76),5625000000),((.product 73 53),25156250000),((.product 57 57),40781250000),((.product 58 55),25156250000),((.product 85 58),28203125000),((.product 86 58),2890625000),((.product 85 54),97812500000),((.product 90 89),7812500000),((.product 87 53),58437500000),((.product 86 86),12656250000),((.product 88 53),27421875000),((.product 86 84),2031250000),((.product 84 53),73984375000),((.product 84 61),73281250000),((.product 61 18),5593750000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5919,5,3554958210,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨10432,5,38185560082,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5406,6,106642026124,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,94476878489,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,195134612962,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,154728044018,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,83837204418,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,31164685624,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11169,12,182836742409,⟨2,[(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14544,5,79485908690,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,11242807342,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10708,10,18710571633,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 89 25),2995337897),((.product 61 48),7519173422),((.product 61 47),13224242934),((.five 6084321700),236969),((.product 91 53),18710571633),((.product 61 0),99973959427),((.product 53 0),100084841866),((.product 90 0),22265529842),((.product 89 86),1777479105),((.product 72 43),519131421),((.product 72 0),71509093201),((.product 55 0),37421143265),((.product 89 75),1073543618),((.product 57 0),70160023521),((.product 89 57),21451551934),((.product 55 2),37421143265),((.product 57 2),37421143265),((.product 82 44),13461800160),((.product 82 43),24168675711),((.product 82 47),16309798816),((.product 82 37),14880759377),((.product 90 4),1073543618),((.product 91 82),18710571632),((.product 87 4),16823050107),((.product 87 79),8518627410),((.product 79 72),36954092988),((.product 79 58),33637700029),((.product 79 73),56818850015),((.product 30 8),12477634508),((.product 61 8),137647108239),((.product 88 8),105907009958),((.product 77 0),137450543912),((.product 85 8),72814481919),((.product 67 8),23777563097),((.product 77 2),18710571633),((.product 70 8),65444159771),((.product 82 8),1344029569),((.product 79 56),10614473518),((.product 61 9),11236087194),((.product 55 11),33258011676),((.product 91 8),73880465375),((.product 21 8),20244445378),((.product 80 0),36870091142),((.product 79 60),23181149985),((.product 60 4),2147087236),((.product 81 0),6422781301),((.product 91 79),11590574993),((.product 86 82),16726447982),((.product 90 82),17896593725),((.product 84 83),5339157461),((.product 82 25),7131756898),((.product 85 73),22265529842),((.product 87 57),40000000000),((.product 90 57),22265529842),((.product 55 54),47261119745),((.product 86 72),35754546600),((.product 86 63),18710571633),((.product 89 89),4677642908),((.product 89 0),8474946449),((.product 85 54),95001050023),((.product 91 89),9355285816),((.product 87 53),92383552439),((.product 87 61),2027804612),((.product 90 86),11132764921),((.product 88 53),16629005838),((.product 86 84),11815279936),((.product 84 53),88853794784),((.product 61 61),2521735479),((.product 84 61),49110840439),((.product 89 47),6359947919)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨10432,5,160483871,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,6,32525346,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,110668203,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,15354839,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,41129032,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,139451613,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11169,12,195741935,⟨2,[(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11716,4,56612903,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11460,5,23774194,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5468,1,111723502,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5212,1,40889401,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨4891,5,71645161,⟨2,[(84,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 61 43),14716129),((.product 61 20),7993548),((.product 61 47),16806452),((.product 61 37),7645161),((.five 6084321700),1315),((.product 92 91),10379032),((.product 61 0),30096774),((.product 53 0),16322581),((.product 91 0),7629032),((.product 90 0),23177419),((.product 86 0),24435484),((.product 89 61),28596774),((.product 92 58),52838710),((.product 90 2),80645),((.product 82 44),9041935),((.product 82 43),15183871),((.product 82 37),14022581),((.product 82 21),3880645),((.product 92 82),13612903),((.product 91 4),28596774),((.product 83 0),12290323),((.product 89 82),14782258),((.product 79 74),8451613),((.product 79 75),6903226),((.product 79 73),14451613),((.product 79 76),41838710),((.product 30 8),1299539),((.product 33 8),10082028),((.product 61 8),68608295),((.product 86 8),9239631),((.product 88 8),147944700),((.product 77 0),139677419),((.product 85 8),25997696),((.product 52 8),176870968),((.product 77 2),39548387),((.product 82 8),163562212),((.product 77 63),25580645),((.product 92 8),108894009),((.product 21 8),867281),((.product 80 2),15258065),((.product 80 0),185290323),((.product 79 2),15258065),((.product 87 83),4032258),((.product 87 82),9330645),((.product 86 82),83088710),((.product 90 82),14782258),((.product 73 52),15258065),((.product 73 55),1064516),((.product 90 73),7629032),((.product 58 57),20483871),((.product 57 57),17354839),((.product 58 55),47419355),((.product 87 57),13451613),((.product 55 54),32580645),((.product 86 72),8145161),((.product 85 54),97403226),((.product 85 84),16661290),((.product 91 87),3814516),((.product 87 53),37370968),((.product 92 92),3959677),((.product 88 61),12790323),((.product 86 84),16193548),((.product 90 84),14298387),((.product 84 53),34983871),((.product 84 61),63580645),((.product 47 0),5290323)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10400,6,291479029,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,63841060,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,30640177,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,100000000,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,132362031,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11169,12,281677704,⟨2,[(85,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5468,1,100000000,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 61 44),14053999),((.product 61 43),54210902),((.product 61 20),52980),((.product 86 47),6007132),((.product 61 22),4697572),((.product 61 36),9501104),((.five 6084321700),436),((.product 61 0),19463406),((.product 86 0),95194430),((.product 85 0),13516726),((.product 55 0),68205128),((.product 57 21),4155544),((.product 89 57),59337748),((.product 82 44),25822381),((.product 82 40),4079470),((.product 82 38),6384106),((.product 89 82),14693496),((.product 59 4),95744609),((.product 79 50),31017151),((.product 84 79),1098659),((.product 87 79),31569027),((.product 78 55),31920530),((.product 79 70),29971133),((.product 79 76),26272712),((.product 86 8),40022075),((.product 88 8),45739514),((.product 77 0),280397351),((.product 85 8),49602649),((.product 70 8),252759382),((.product 59 8),35320088),((.product 82 8),84635762),((.product 79 56),19069452),((.product 86 9),22339956),((.product 79 60),60988283),((.product 79 19),6011207),((.product 79 41),5045339),((.product 79 46),948888),((.product 82 57),64900662),((.product 86 83),17646460),((.product 92 83),1849210),((.product 92 82),21991849),((.product 84 83),75518764),((.product 21 4),3735099),((.product 23 4),851078),((.product 57 57),14365767),((.product 58 55),44679912),((.product 85 58),32538631),((.product 58 53),3399558),((.product 92 55),22339956),((.product 85 54),115320088),((.product 92 85),16269316),((.product 87 53),52030905),((.product 87 61),5452539),((.product 86 86),9249448),((.product 88 53),15960265),((.product 92 53),1699779),((.product 92 61),11743929),((.product 84 53),85629139),((.product 84 61),81258278),((.product 89 47),2293089),((.product 21 0),7171336),((.product 47 0),2221090),((.product 48 0),11445067)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5212,1,143691377,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,176157337,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,10166415,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,322541604,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,6,47443268,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,60121029,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,46898638,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,129258699,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14544,5,16278366,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10704,5,47443268,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 61 43),40617247),((.product 61 48),9307110),((.five 6084321700),996),((.product 91 61),11195159),((.product 91 53),2768533),((.product 53 0),136217852),((.product 58 43),5488654),((.product 57 21),5361573),((.product 58 21),2744327),((.product 57 0),40060514),((.product 82 43),13331316),((.product 83 0),46898638),((.product 84 79),38638427),((.product 79 51),46898638),((.product 79 54),46898638),((.product 79 52),544629),((.product 79 58),74387292),((.product 82 79),67503782),((.product 61 8),272233989),((.product 86 8),121775088),((.product 88 8),91850731),((.product 90 8),144684821),((.product 89 8),138976299),((.product 70 8),56631367),((.product 55 11),47987897),((.product 58 12),56127080),((.product 56 53),16006051),((.product 39 8),6880484),((.product 34 8),3179022),((.product 44 8),52159355),((.product 80 0),129258699),((.product 79 79),19334342),((.product 60 4),56127080),((.product 79 2),544629),((.product 83 73),60121029),((.product 86 82),88078669),((.product 82 25),6729198),((.product 57 57),21361573),((.product 87 57),20030257),((.product 58 17),2744327),((.product 58 25),2744327),((.product 57 25),2868381),((.product 72 53),16006051),((.product 87 53),76111952),((.product 88 53),23993949),((.product 84 53),104962179),((.product 84 61),64962179)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5212,1,139964112,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,122618132,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10432,5,56438520,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,404169871,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,6,6280441,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,11321883,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15264,6,72502777,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,17815945,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14386,9,92839443,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14387,9,76048876,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 91 28),12837758),((.product 91 44),3805233),((.product 91 42),7573557),((.product 91 40),7250278),((.product 91 34),2798131),((.product 91 21),8806562),((.product 90 36),683585),((.product 91 0),30684499),((.product 89 0),38024438),((.product 72 0),40032470),((.product 58 44),21618388),((.product 86 2),7690336),((.product 58 0),109069256),((.product 89 2),8907972),((.product 73 44),21618388),((.product 73 0),22985559),((.product 82 44),26538067),((.product 82 42),4274723),((.product 82 45),9243178),((.product 82 0),155441209),((.product 82 4),19952742),((.product 79 26),6456084),((.product 84 79),41023877),((.product 90 60),2969324),((.product 87 60),10659660),((.product 89 60),41290161),((.product 75 60),5938648),((.product 78 73),17815945),((.product 61 8),227078527),((.product 86 8),160129881),((.product 88 8),127915919),((.product 90 8),171644023),((.product 89 8),111317611),((.product 77 60),5938648),((.product 91 9),32971721),((.product 82 9),51951897),((.product 58 10),5938648),((.product 73 10),5938648),((.product 90 11),2734342),((.product 58 12),122148167),((.product 60 9),79076946),((.product 77 56),1367171),((.product 56 56),11962745),((.product 77 72),42766812),((.product 56 54),56224900),((.product 78 78),5468683),((.product 79 5),58728709),((.product 60 4),33629198),((.product 79 2),67700768),((.product 79 27),7726829),((.product 79 36),8102920),((.product 79 22),43902205),((.product 79 37),29091306),((.product 79 43),1251044),((.product 82 57),3643119),((.product 89 82),3167071),((.product 90 83),4785098),((.product 90 82),30376826),((.product 86 83),16582732),((.product 84 83),27380800),((.product 83 25),4633427),((.product 90 73),10958729),((.product 86 73),1217637),((.product 90 58),2050756),((.product 91 58),21434734),((.product 72 72),21917457),((.product 90 72),17281894),((.product 84 72),26638469),((.product 91 71),8081973),((.product 91 90),12280357),((.product 84 54),21661113),((.product 88 84),341793),((.product 86 84),1911903),((.product 84 51),36251389),((.product 91 84),4006718),((.product 84 61),37212681)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨10432,5,173551585251,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,44774002548,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,6,109136975448,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,42662398018,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,155437364453,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,144562635546,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨15265,1,144562635547,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5468,1,185312403182,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 91 25),8010327378),((.product 61 43),14562429000),((.product 61 47),16800165238),((.product 88 43),7033977072),((.five 6084321700),1246876),((.product 91 86),1922441392),((.product 61 0),61306757541),((.product 86 0),105996419840),((.product 90 84),36963750903),((.product 90 88),4007022617),((.product 89 0),44783985677),((.product 90 89),8432304038),((.product 91 63),761127751),((.product 55 0),200360769723),((.product 75 0),5562325725),((.product 86 2),24587421254),((.product 91 70),129232675823),((.product 90 70),12312299908),((.product 89 2),24587421255),((.product 59 0),49174842508),((.product 76 0),3),((.product 82 44),13251678196),((.product 82 43),19938448828),((.product 82 37),14493442115),((.product 84 79),20692967057),((.product 87 79),58306310025),((.product 79 72),74433543323),((.product 60 55),24624599814),((.product 79 52),31771145304),((.product 79 70),1003821130),((.product 79 73),1003821132),((.product 86 8),86752039657),((.product 90 56),4466590932),((.product 90 77),21449963855),((.product 85 8),69265723432),((.product 54 12),144562635541),((.product 58 12),29875038736),((.product 90 12),16864608077),((.product 88 77),23195290716),((.product 34 8),16886502118),((.product 79 60),32774966435),((.product 79 79),46221212433),((.product 60 4),29875038727),((.product 79 0),172958105255),((.product 82 71),9170711558),((.product 89 83),15885572653),((.product 89 82),21014148507),((.product 91 4),103273778),((.product 86 82),25033563978),((.product 84 82),70671279555),((.product 82 50),73799442322),((.product 59 57),17207477023),((.product 73 57),1458225757),((.product 73 55),28166890426),((.product 58 57),1458225757),((.product 58 55),3542290612),((.product 63 57),7342765671),((.product 87 57),25385727565),((.product 88 70),140783847978),((.product 87 55),44120623774),((.product 90 0),78707356536),((.product 88 85),8691521223),((.product 89 88),1844469689),((.product 87 53),16121036868),((.product 91 0),135662845532),((.product 88 88),5260249923),((.product 86 86),10665599504),((.product 88 61),11975627388),((.product 88 84),36912114014),((.product 86 84),10665599504),((.product 84 53),33541257875),((.product 84 61),37212640710),((.product 61 33),11472477538),((.product 88 15),717133120),((.product 61 25),12102447589)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨10432,5,153716026522,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,139309479720,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,6,59151783048,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,13600143361,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1484,9,143021324891,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,9,165379606953,⟨2,[(86,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5212,1,84082193417,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11169,1,159778985724,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨15265,1,5600621229,⟨2,[(89,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨5468,1,76359835135,⟨2,[(82,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 61 43),21810644525),((.product 61 47),22529359059),((.five 6084321700),1425572),((.product 53 0),20252075742),((.product 86 0),105890329132),((.product 90 84),35964100113),((.product 91 90),13698703781),((.product 89 0),85490114091),((.product 90 87),17300340481),((.product 55 0),21124186130),((.product 86 2),19126097605),((.product 57 0),305018816080),((.product 90 52),2800310615),((.product 90 58),2093064930),((.product 89 2),19126097605),((.product 59 0),38252195209),((.product 82 43),21575055254),((.product 82 35),20116599964),((.product 79 51),7321068037),((.product 79 72),46703960337),((.product 60 57),22020189953),((.product 79 70),26300519682),((.product 79 76),12921689266),((.product 83 79),4951257392),((.product 61 8),156589212114),((.product 86 8),108224120423),((.product 91 8),12813452004),((.product 77 0),28518009677),((.product 90 56),9600382295),((.product 90 77),19198375246),((.product 89 8),105423809808),((.product 70 8),169153515322),((.product 79 56),34824263783),((.product 58 12),23021324891),((.product 73 12),5600621229),((.product 79 10),4409891882),((.product 16 8),837225972),((.product 34 8),20612878562),((.product 44 8),7159894869),((.product 79 78),20699898453),((.product 60 4),17420703662),((.product 79 2),30710411564),((.product 90 60),2800310615),((.product 79 0),9246102383),((.product 79 22),8194002748),((.product 79 37),4727686518),((.product 89 82),16325786990),((.product 86 82),13197538976),((.product 84 83),38158473210),((.product 84 82),29137387253),((.product 82 50),38252195209),((.product 59 57),16232005257),((.product 73 57),39867391434),((.product 73 55),16801863688),((.product 85 73),2800310615),((.product 58 57),22033331342),((.product 58 55),12615733827),((.product 85 58),2800310615),((.product 87 57),40618839974),((.product 91 58),2093064930),((.product 89 72),2800310615),((.product 87 55),15391553671),((.product 86 72),8400931844),((.product 90 0),164096529479),((.product 91 87),22800011947),((.product 87 53),18071202437),((.product 87 61),35552237023),((.product 91 54),20599725225),((.product 91 91),4099516158),((.product 91 86),4099516158),((.product 86 86),599725225),((.product 91 51),2800310615),((.product 91 84),35964100113),((.product 86 84),3400035840),((.product 84 53),36627441610),((.product 84 61),36627441610),((.product 61 25),12771280091)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1118 (.cut 11732 (.normal d0) (.cut 14804 (.normal d1) (.cut 11716 (.normal d2) (.normal d3)))) (.cut 7517 (.cut 14800 (.normal d4) (.normal d5)) (.cut 13404 (.normal d6) (.normal d7))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1118)).push (cutRow 11732))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 1118)).push (flip (cutRow 11732))).push (cutRow 14804))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 1118)).push (flip (cutRow 11732))).push (flip (cutRow 14804))).push (cutRow 11716))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 1118)).push (flip (cutRow 11732))).push (flip (cutRow 14804))).push (flip (cutRow 11716)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((base.push (flip (cutRow 1118))).push (cutRow 7517)).push (cutRow 14800))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 1118))).push (cutRow 7517)).push (flip (cutRow 14800)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((base.push (flip (cutRow 1118))).push (flip (cutRow 7517))).push (cutRow 13404))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=(((base.push (flip (cutRow 1118))).push (flip (cutRow 7517))).push (flip (cutRow 13404)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 63 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 63 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩),(Bool.and_eq_true_iff.mpr ⟨p6,p7⟩)⟩)⟩)
end H14Root10400.C009

namespace H14Root10400.C010
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(1,16383,-2,11169),(-1,16383,2,1996),(-1,16383,2,1485)]
private def d0:H14Detailed.Data:=⟨[⟨1988,3,114774424,⟨2,[(58,2),(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨5919,5,136461563,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5150,6,93048625,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5663,6,16078982,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,17416843,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,186820416,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1357,7,37792807,⟨2,[(57,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14898,7,2914070,⟨2,[(87,1)]⟩,⟨2,[(57,2),(85,1)]⟩⟩,⟨14512,6,203649046,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14496,6,5948685,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14513,1,185094540,⟨2,[(89,1)]⟩,⟨2,[(57,2),(85,1)]⟩⟩],[((.product 61 0),76981616),((.product 87 84),373302),((.product 87 86),15410027),((.product 88 84),26466959),((.product 89 87),16680994),((.product 89 88),38249643),((.product 75 0),23099071),((.product 88 71),12503389),((.product 58 19),9486318),((.product 57 0),115501546),((.product 88 58),24087170),((.product 75 2),32656377),((.product 58 4),38729969),((.product 79 25),5742967),((.product 79 50),1601312),((.product 61 60),1673112),((.product 60 54),7727121),((.product 79 52),9267097),((.product 79 70),29976324),((.product 78 73),5948685),((.product 86 8),5330336),((.product 77 0),209516578),((.product 85 8),35881752),((.product 70 8),234801560),((.product 79 56),26705191),((.product 77 8),17753113),((.product 72 10),38343882),((.product 61 12),19897744),((.product 89 12),2974342),((.product 58 12),70707624),((.product 79 9),189746746),((.product 87 9),8738811),((.product 77 56),7727121),((.product 78 8),20538310),((.product 77 72),1472306),((.product 43 8),2387449),((.product 79 60),28829877),((.product 79 78),29976324),((.product 60 4),31977655),((.product 78 0),154671257),((.product 79 19),654227),((.product 79 40),983945),((.product 79 28),2402971),((.product 82 73),71905357),((.product 76 59),5948685),((.product 73 70),5948685),((.product 73 55),7437327),((.product 85 73),29636374),((.product 86 73),9722293),((.product 72 70),1472306),((.product 71 57),61553960),((.product 89 57),26151088),((.product 70 54),7727121),((.product 58 53),8290575),((.product 61 58),13159230),((.product 58 17),3672911),((.product 75 63),15622172),((.product 74 72),8462361),((.product 89 55),7758728),((.product 72 50),8462361),((.product 85 54),118968771),((.product 88 0),12444994),((.product 87 0),80679580),((.product 61 61),13558406),((.product 84 61),1364293),((.product 61 50),1673112),((.product 87 35),1569736),((.product 87 38),594868),((.product 87 47),3768008),((.product 87 43),4149161),((.product 87 44),651298),((.product 61 25),14973484)]⟩
private def d1:H14Detailed.Data:=⟨[⟨1477,3,132694092,⟨2,[(58,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1988,3,21737577,⟨2,[(58,2),(85,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨10432,5,62919156,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5150,6,116866059,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,47268889,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,156527063,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11169,6,174769577,⟨2,[(85,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1868,7,26752277,⟨2,[(89,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14387,7,21427157,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14898,7,55430789,⟨2,[(87,1)]⟩,⟨2,[(57,2),(85,1)]⟩⟩,⟨14385,7,183607365,⟨2,[(86,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 61 44),3046421),((.product 61 43),10202506),((.product 61 37),19589743),((.product 86 43),26251771),((.product 86 37),2096920),((.product 61 34),1976076),((.product 61 22),2448899),((.product 86 36),7270741),((.product 86 0),21365994),((.product 89 61),59311974),((.product 57 43),17664523),((.product 58 44),15356606),((.product 57 2),27227268),((.product 73 43),31383779),((.product 73 48),15371589),((.product 73 47),9287208),((.product 73 37),7927629),((.product 87 73),23183490),((.product 79 71),27227268),((.product 79 72),91670108),((.product 79 58),14887080),((.product 84 8),114455171),((.product 86 8),75614092),((.product 69 8),23629538),((.product 77 0),253320942),((.product 85 8),91709394),((.product 70 8),181183946),((.product 61 9),50879785),((.product 54 9),11017219),((.product 72 9),61164468),((.product 58 9),1354494),((.product 57 10),27227268),((.product 84 11),18953445),((.product 89 11),18953445),((.product 79 9),109431049),((.product 77 56),88576267),((.product 89 8),70941351),((.product 87 8),8135191),((.product 86 56),6387509),((.product 22 8),26685138),((.product 43 8),20705231),((.product 89 79),6397202),((.product 85 82),17752078),((.product 86 82),9841881),((.product 85 73),7852144),((.product 61 59),9880382),((.product 84 73),23766267),((.product 58 58),3439652),((.product 71 58),43077798),((.product 85 57),17380646),((.product 84 58),20772678),((.product 57 25),1544248),((.product 72 72),3093842),((.product 72 71),12415105),((.product 84 72),30216479),((.product 87 87),13876751),((.product 85 54),93737103),((.product 69 54),88576267),((.product 69 61),28026509),((.product 84 54),2251979),((.product 86 84),48790188),((.product 84 61),58508400)]⟩
private def d2:H14Detailed.Data:=⟨[⟨5919,5,97556719,⟨2,[(84,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5150,6,188612565,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5406,6,65837696,⟨2,[(84,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5919,6,14310646,⟨2,[(84,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨1357,7,49476440,⟨2,[(57,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1868,7,49476440,⟨2,[(57,2),(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨15281,1,361343805,⟨2,[(88,1)]⟩,⟨5,[(21,1)]⟩⟩,⟨14512,6,40663176,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,132722513,⟨2,[(88,1)]⟩,⟨5,[(25,1)]⟩⟩],[((.product 43 25),2849796),((.product 61 43),49695172),((.product 88 43),22472949),((.product 85 43),4406632),((.product 88 37),5129145),((.product 88 21),7438045),((.product 61 39),9895288),((.product 61 19),9895288),((.product 88 19),5300175),((.product 88 36),623037),((.product 88 35),4766143),((.five 5107756700),4400),((.product 86 0),72949389),((.product 72 0),208813264),((.product 57 37),19790576),((.product 57 36),2984293),((.product 73 0),2705061),((.product 79 49),8799302),((.product 84 79),48278069),((.product 60 53),22774869),((.product 79 54),2859220),((.product 88 79),173884526),((.product 79 55),28077371),((.product 86 8),202159686),((.product 77 0),338568935),((.product 85 8),107897033),((.product 57 8),143542757),((.product 70 8),471291449),((.product 59 8),18630017),((.product 56 4),68586387),((.product 86 9),72949389),((.product 88 9),26500873),((.product 72 9),139267016),((.product 73 9),2705061),((.product 54 12),68586387),((.product 58 12),396596859),((.product 79 9),270727167),((.product 87 9),72949389),((.product 77 55),22774869),((.product 87 8),33486038),((.product 60 4),396596859),((.product 79 1),24304828),((.product 87 79),1429610),((.product 79 0),239790576),((.product 73 72),46771379),((.product 72 57),14485166),((.product 70 53),22774869),((.product 58 53),23996510),((.product 72 72),6631763),((.product 86 72),34773124),((.product 87 0),72949389),((.product 61 61),169808028),((.product 88 17),26705061),((.product 61 15),9895288),((.product 44 44),972193)]⟩
private def tree:Chart:=(.cut 1102 (.cut 14513 (.normal d0) (.normal d1)) (.normal d2))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : pass base tree=true:=by decide +kernel
end H14Root10400.C010

namespace H14Sub10400AA43
open H14Moment H14Packet H14Detailed
private def base:Rows:=(((#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416)]).push (cutRow 5919)).push (cutRow 11169))
private def tree:Chart:=(Chart.cut 1996 (Chart.cut 3788 (Chart.cut 10291 H14Root10400.C000.tree (Chart.cut 2615 H14Root10400.C001.tree H14Root10400.C002.tree)) (Chart.cut 10531 (Chart.cut 14548 H14Root10400.C003.tree (Chart.cut 11716 H14Root10400.C004.tree H14Root10400.C005.tree)) (Chart.cut 14548 H14Root10400.C006.tree H14Root10400.C007.tree))) (Chart.cut 1485 (Chart.cut 13660 H14Root10400.C008.tree H14Root10400.C009.tree) H14Root10400.C010.tree))
set_option maxRecDepth 8192 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C000.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C001.checked,H14Root10400.C002.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C003.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C004.checked,H14Root10400.C005.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C006.checked,H14Root10400.C007.checked⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C008.checked,H14Root10400.C009.checked⟩),H14Root10400.C010.checked⟩)⟩)
end H14Sub10400AA43

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:H14Sub10400AA43.base=((baseOf 10400).push (H14Detailed.cutRow 5919)).push (H14Detailed.cutRow 11169):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:Case 5919 11169 true true :=by
 intro w h p q
 apply convert
 apply H14Detailed.chartSound H14Sub10400AA43.tree H14Sub10400AA43.base H14Sub10400AA43.checked w h.1.1
 · rw[baseEq];exact pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ true w p)) _ (massSide ⟨11169,by decide⟩ true w q)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1.H1:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H1.Actual.closed
