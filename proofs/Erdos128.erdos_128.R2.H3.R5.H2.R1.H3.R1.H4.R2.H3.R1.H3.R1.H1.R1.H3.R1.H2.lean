import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H2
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


namespace Cert
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(-1,16383,2,14704)]
private def v0:List H14Detailed.Term:=[(82,50),(87,25),(94,25)]
private def z0:Rows:=(((((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (cutRow 4446)).push (cutRow 2528)).push (cutRow 10720)
set_option maxHeartbeats 60000000 in
private theorem p0:pass z0 (.void v0)=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1870,7,17,⟨2,[(91,1)]⟩,⟨2,[(82,2),(96,1)]⟩⟩,⟨4446,10,1372,⟨2,[(92,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨10417,12,318,⟨2,[(96,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10464,12,2841,⟨2,[(84,1)]⟩,⟨2,[(91,1),(94,1),(96,1)]⟩⟩,⟨10656,6,645,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10929,12,1662,⟨2,[(96,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14640,7,3145,⟨2,[(82,2),(96,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 0 58),550),((.product 0 61),168),((.product 0 84),194),((.product 2 83),115),((.product 2 93),94),((.product 4 56),1719),((.product 4 60),1097),((.product 6 61),64),((.product 6 72),1389),((.product 8 70),1481),((.product 8 96),581),((.product 9 58),1620),((.product 9 61),611),((.product 9 69),7),((.product 9 72),7),((.product 9 73),7),((.product 10 60),7),((.product 11 60),23),((.product 11 70),33),((.product 13 61),108),((.product 13 82),71),((.product 13 94),191),((.product 17 87),1),((.product 18 60),6),((.product 25 87),34),((.product 33 87),11),((.product 34 73),8),((.product 38 72),1),((.product 38 73),42),((.product 45 60),4),((.product 47 72),107),((.product 47 73),58),((.product 54 60),268),((.product 54 70),238),((.product 54 96),859),((.product 56 77),65),((.product 56 78),206),((.product 57 94),7),((.product 58 63),469),((.product 58 68),44),((.product 58 70),215),((.product 58 82),837),((.product 58 91),394),((.product 58 94),448),((.product 58 96),686),((.product 59 82),18),((.product 60 81),255),((.product 60 84),656),((.product 60 89),101),((.product 61 63),242),((.product 61 68),234),((.product 61 87),756),((.product 61 91),131),((.product 61 94),411),((.product 61 96),99),((.product 63 91),1),((.product 69 69),33),((.product 69 89),17),((.product 70 72),39),((.product 70 84),751),((.product 70 89),83),((.product 71 82),23),((.product 72 74),203),((.product 72 96),104),((.product 73 82),210),((.product 73 96),104),((.product 74 79),2),((.product 74 84),6),((.product 77 91),72),((.product 77 92),41),((.product 78 92),66),((.product 79 93),36),((.product 80 91),99),((.product 81 92),32),((.product 82 88),147),((.product 82 94),481),((.product 82 95),60),((.product 83 83),246),((.product 83 96),1),((.product 84 87),925),((.product 84 94),207),((.product 84 96),53),((.product 87 90),182),((.product 87 96),1),((.product 89 96),16),((.product 91 91),61),((.product 91 94),172),((.product 93 94),167)]⟩
private def z1:Rows:=(((((((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (cutRow 4446)).push (cutRow 2528)).push (flip (cutRow 10720))).push (cutRow 4410)).push (cutRow 11185)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
private theorem p1:pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1870,7,502886687,⟨2,[(91,1)]⟩,⟨2,[(82,2),(90,1)]⟩⟩,⟨4446,10,212552061,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10464,8,1430917483,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,6,2221215219,⟨2,[(90,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11169,4,2738532242,⟨2,[(90,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14385,7,1812609507,⟨2,[(82,2),(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14448,7,1081286802,⟨2,[(82,2),(84,1)]⟩,⟨20,[(61,10),(90,5),(91,5)]⟩⟩],[((.product 0 61),1337268419),((.product 0 77),4004566997),((.product 0 83),465345397),((.product 0 89),15108430),((.product 0 96),815137154),((.product 2 44),11338701),((.product 2 47),32694044),((.product 2 79),239471943),((.product 2 96),15108430),((.product 6 72),534137584),((.product 8 70),2521009932),((.product 9 51),30216861),((.product 9 57),1073043228),((.product 9 58),330834410),((.product 9 61),669337929),((.product 9 72),1103260089),((.product 9 82),1571792641),((.product 9 84),1463320408),((.product 11 63),313514290),((.product 12 87),279911),((.product 20 87),15504980),((.product 25 87),329737013),((.product 27 72),6043372),((.product 27 84),327875916),((.product 28 72),6043372),((.product 32 72),12086744),((.product 34 84),122863708),((.product 34 87),5461867),((.product 47 72),6043372),((.product 48 84),49432716),((.product 50 61),182335200),((.product 51 82),266839006),((.product 51 94),51912208),((.product 54 60),88065489),((.product 54 90),44779549),((.product 56 90),1249461439),((.product 58 60),438288094),((.product 58 82),706119461),((.product 58 83),80683613),((.product 58 90),893522907),((.product 58 92),155320982),((.product 59 94),6586917),((.product 60 60),182995835),((.product 60 61),783599023),((.product 60 77),90650582),((.product 60 89),309062186),((.product 60 94),360493984),((.product 61 63),617664800),((.product 61 70),313514290),((.product 61 85),249676863),((.product 61 92),430690794),((.product 63 87),205059235),((.product 63 96),91167600),((.product 67 87),118031162),((.product 69 73),60433721),((.product 69 84),341691800),((.product 69 87),694981879),((.product 69 95),54186414),((.product 70 84),599770777),((.product 70 89),116530231),((.product 71 82),519964068),((.product 72 79),206405285),((.product 72 90),534941835),((.product 73 83),266839006),((.product 73 90),504724975),((.product 75 95),15108430),((.product 77 90),45325291),((.product 77 92),161855522),((.product 77 95),84403274),((.product 82 84),1553881159),((.product 82 91),589540512),((.product 82 93),794997085),((.product 82 94),3992185868),((.product 83 83),67815597),((.product 83 96),15108430),((.product 84 94),817521887),((.product 85 96),7554215),((.product 87 90),32769147),((.product 89 92),50517019),((.product 89 94),754689),((.product 89 95),26353583),((.product 90 95),55256355),((.product 94 95),114462861),((.product 94 96),85111641),((.five 225860625),755)]⟩
private def z2:Rows:=(((((((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (cutRow 4446)).push (cutRow 2528)).push (flip (cutRow 10720))).push (cutRow 4410)).push (flip (cutRow 11185))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
private theorem p2:pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨4190,10,150786327,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4446,10,1580001173,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10657,6,325233820,⟨2,[(90,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10688,5,1713451984,⟨1000,[(24,50),(27,50),(44,100),(48,50),(85,125),(90,250),(92,250),(95,125)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,6,574877576,⟨2,[(90,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11169,10,697275044,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨11460,3,183788935,⟨2,[(95,1)]⟩,⟨2,[(72,2),(90,1)]⟩⟩,⟨11461,3,333006367,⟨2,[(95,1)]⟩,⟨2,[(72,2),(90,1)]⟩⟩,⟨11461,5,107832179,⟨2,[(95,1)]⟩,⟨2,[(90,1),(92,1),(94,1)]⟩⟩,⟨14385,7,4333746596,⟨1000,[(25,50),(47,200),(54,250),(82,250),(89,125),(90,250),(95,125)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 0 80),2806517927),((.product 0 84),525007119),((.product 0 89),326371525),((.product 0 95),873682243),((.product 2 58),94157160),((.product 2 60),157390017),((.product 2 92),3516464),((.product 2 95),458978854),((.product 4 63),420574998),((.product 8 33),4715240),((.product 8 92),853979332),((.product 9 52),86810350),((.product 9 72),289895365),((.product 9 73),185672927),((.product 9 93),458276058),((.product 11 92),205840836),((.product 12 77),72285439),((.product 12 95),59452203),((.product 13 89),44249732),((.product 13 95),193495212),((.product 15 94),70599905),((.product 20 82),12443738),((.product 21 95),61035149),((.product 22 95),11008062),((.product 23 87),28135177),((.product 24 72),3482417),((.product 24 82),27011490),((.product 24 95),49716619),((.product 25 87),81080368),((.product 27 87),25629940),((.product 31 87),24991712),((.product 33 87),26423676),((.product 35 87),5661337),((.product 36 94),93922148),((.product 38 87),13809725),((.product 43 73),6666140),((.product 44 87),40626791),((.product 45 95),4884713),((.product 47 72),122256621),((.product 47 73),101660811),((.product 47 87),26614815),((.product 48 82),144756170),((.product 48 95),28997690),((.product 49 95),1587782),((.product 50 89),158578848),((.product 54 69),697762602),((.product 54 82),510995315),((.product 54 90),377340345),((.product 55 87),62270114),((.product 57 90),189276446),((.product 60 61),693666074),((.product 60 77),138779372),((.product 60 80),216099391),((.product 60 84),480497118),((.product 60 89),466352736),((.product 61 63),137666292),((.product 61 90),265232715),((.product 61 93),473493480),((.product 63 75),17412087),((.product 63 77),1160606674),((.product 64 77),386802542),((.product 64 84),262328684),((.product 66 89),23267414),((.product 67 89),108273845),((.product 69 82),578346359),((.product 71 82),1207716581),((.product 72 85),839275619),((.product 72 90),206688534),((.product 77 90),185957676),((.product 77 93),64629553),((.product 80 90),8445660),((.product 84 85),3078452),((.product 84 90),607918209),((.product 84 92),107024925),((.product 84 93),21676724),((.product 86 87),60594627),((.product 86 95),148234850),((.product 87 91),354064451),((.product 89 93),81241453),((.product 94 94),327090454),((.product 94 95),147890687),((.square #[-12,5,2,5,-1,-3,9,-4,0,5,0,0,-4,1]),3194752),((.square #[-5,3,-10,3,-6,-12,1,5,-4,1,-2,1,11,4]),1450574),((.square #[-1,-1,8,-1,5,-4,-1,4,-5,-12,-1,-5,3,3]),1765769),((.five 225860625),435)]⟩
private def z3:Rows:=((((((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (cutRow 4446)).push (cutRow 2528)).push (flip (cutRow 10720))).push (flip (cutRow 4410))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
private theorem p3:pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1870,7,2825789,⟨2,[(91,1)]⟩,⟨120,[(30,2),(33,12),(46,2),(47,22),(49,4),(84,25),(90,25),(93,30)]⟩⟩,⟨4446,10,14244170,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10657,6,9645326,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10688,5,18135195,⟨2,[(79,2),(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11169,10,16104252,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14385,7,39045267,⟨120,[(30,2),(33,12),(46,2),(47,22),(49,4),(84,25),(90,25),(93,30)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 0 24),1604185),((.product 0 39),3831106),((.product 0 44),1993804),((.product 0 75),9448074),((.product 0 76),6889625),((.product 0 89),2946502),((.product 0 93),16455361),((.product 2 33),1249797),((.product 2 37),63783),((.product 2 40),234842),((.product 2 44),800000),((.product 4 63),3220850),((.product 8 70),17627810),((.product 9 60),1558299),((.product 9 61),523122),((.product 9 70),1673525),((.product 9 72),15720165),((.product 9 79),3720165),((.product 9 87),2930710),((.product 9 91),855037),((.product 9 93),381716),((.product 12 58),8886285),((.product 12 91),1947874),((.product 13 33),669058),((.product 13 39),166101),((.product 13 44),1321637),((.product 13 93),8394311),((.product 14 93),206985),((.product 22 87),190507),((.product 24 84),680384),((.product 24 93),476194),((.product 27 69),425015),((.product 27 93),486694),((.product 28 72),99863),((.product 29 69),86679),((.product 33 69),2108595),((.product 33 72),575034),((.product 34 82),3203135),((.product 35 69),614864),((.product 36 82),4238830),((.product 37 82),2154585),((.product 45 87),49595),((.product 47 93),2481782),((.product 48 87),161378),((.product 56 90),1574760),((.product 57 90),4104252),((.product 58 60),3500686),((.product 58 63),4000000),((.product 58 65),287927),((.product 58 70),3037176),((.product 58 85),2978122),((.product 58 92),674897),((.product 60 75),4674897),((.product 60 76),4499314),((.product 60 82),16420914),((.product 60 84),1373574),((.product 60 87),2616579),((.product 60 89),1355281),((.product 61 87),4495848),((.product 63 75),674897),((.product 63 84),3599451),((.product 63 91),2052126),((.product 64 84),357565),((.product 69 82),12750018),((.product 69 86),2146427),((.product 70 73),818229),((.product 70 84),9408317),((.product 70 89),296296),((.product 72 90),11465021),((.product 72 92),1220850),((.product 72 93),2677203),((.product 73 83),355983),((.product 73 92),1470508),((.product 75 87),2223600),((.product 75 90),587106),((.product 75 92),587106),((.product 77 90),1437586),((.product 78 87),2426221),((.product 83 93),4345158),((.product 84 85),5593964),((.product 84 87),554394),((.product 84 90),166897),((.product 86 87),1235786),((.product 86 93),456473),((.product 87 87),1943602),((.product 87 91),785656),((.product 90 91),1506173),((.product 91 92),145405),((.product 92 92),529492),((.product 92 93),963033),((.five 227813775),29)]⟩
private def z4:Rows:=((((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (cutRow 4446)).push (flip (cutRow 2528))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
private theorem p4:pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1870,7,6813326,⟨2,[(91,1)]⟩,⟨70,[(47,14),(49,2),(89,10),(90,10),(92,25)]⟩⟩,⟨4190,8,8795037,⟨2,[(89,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,6,33785057,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11168,6,3095628,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11169,6,11406645,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11169,10,3513726,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14385,7,32590580,⟨70,[(47,14),(49,2),(89,10),(90,10),(92,25)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 0 3),5503433),((.product 0 4),22240278),((.product 0 58),20137916),((.product 0 75),8736578),((.product 0 77),2043611),((.product 0 79),21302514),((.product 0 88),7320301),((.product 0 91),974081),((.product 2 74),222401),((.product 2 76),912235),((.product 2 79),1531591),((.product 4 60),2578095),((.product 4 63),1724925),((.product 9 58),1359326),((.product 9 72),18154363),((.product 9 73),3458235),((.product 9 79),3864859),((.product 9 84),8480040),((.product 9 89),4457293),((.product 9 91),1772280),((.product 12 61),2181043),((.product 25 87),325700),((.product 32 92),384175),((.product 33 82),812889),((.product 34 92),2299333),((.product 35 87),93041),((.product 36 82),3408869),((.product 36 87),588872),((.product 37 82),512180),((.product 43 72),117670),((.product 47 72),338447),((.product 47 82),2084697),((.product 47 87),328248),((.product 48 82),5685292),((.product 48 87),1622772),((.product 48 92),12075),((.product 50 58),6046677),((.product 56 82),5006073),((.product 56 90),9973866),((.product 57 90),6365617),((.product 58 60),5926450),((.product 58 63),2321309),((.product 58 85),1657839),((.product 60 61),818688),((.product 60 75),1962350),((.product 60 76),1506232),((.product 60 78),567318),((.product 60 82),7375459),((.product 60 83),938914),((.product 60 89),1217963),((.product 60 92),1320113),((.product 63 75),456118),((.product 63 84),1449990),((.product 63 87),4464241),((.product 63 89),5020758),((.product 63 91),2909479),((.product 69 92),9599786),((.product 70 84),2315881),((.product 70 89),22733670),((.product 71 72),1642791),((.product 71 73),1186674),((.product 71 89),5208282),((.product 71 92),976680),((.product 72 90),13658081),((.product 73 83),567318),((.product 74 92),4113860),((.product 75 87),2315881),((.product 75 90),283659),((.product 77 85),567318),((.product 77 90),283659),((.product 79 92),9229734),((.product 82 87),5507668),((.product 82 92),1795561),((.product 84 90),5858637),((.product 85 89),3021518),((.product 85 91),575793),((.product 86 87),1157941),((.product 87 87),783509),((.product 87 90),1114617),((.product 87 92),1189206),((.product 89 90),1627301),((.five 69455000),14)]⟩
private def z5:Rows:=(((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (cutRow 1870)).push (flip (cutRow 4446))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 63 z5 d5=true:=by decide +kernel
private theorem p5:pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 63 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨4190,10,682,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5212,1,800,⟨2,[(57,2),(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10464,2,910,⟨2,[(84,1)]⟩,⟨2,[(63,2),(91,1)]⟩⟩,⟨10464,8,101,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10656,6,1485,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10657,6,856,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11169,1,690,⟨2,[(90,1)]⟩,⟨2,[(57,2),(91,1)]⟩⟩,⟨11169,6,101,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14512,6,1750,⟨2,[(91,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨14512,8,1525,⟨2,[(91,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14513,6,707,⟨2,[(91,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨14640,7,392,⟨2,[(82,2),(90,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 0 49),48),((.product 0 53),272),((.product 0 57),10),((.product 0 61),399),((.product 0 67),64),((.product 0 82),58),((.product 0 83),749),((.product 0 84),605),((.product 0 89),64),((.product 4 58),180),((.product 4 60),1147),((.product 4 61),340),((.product 4 84),519),((.product 4 87),225),((.product 8 63),2367),((.product 8 70),1489),((.product 8 82),1085),((.product 9 56),442),((.product 9 72),21),((.product 12 58),1270),((.product 13 61),921),((.product 13 82),102),((.product 49 77),17),((.product 49 78),37),((.product 52 70),52),((.product 54 63),209),((.product 54 70),148),((.product 55 58),131),((.product 56 75),10),((.product 56 77),49),((.product 56 85),219),((.product 56 86),5),((.product 56 90),297),((.product 57 60),156),((.product 58 63),96),((.product 58 70),92),((.product 58 77),13),((.product 58 78),29),((.product 58 85),104),((.product 58 86),28),((.product 58 90),38),((.product 59 73),77),((.product 59 79),77),((.product 60 70),52),((.product 60 78),49),((.product 61 70),306),((.product 61 75),414),((.product 61 79),1303),((.product 61 82),61),((.product 61 87),290),((.product 61 91),1232),((.product 63 73),96),((.product 63 75),284),((.product 63 82),83),((.product 63 83),244),((.product 63 87),132),((.product 63 91),142),((.product 69 91),971),((.product 70 72),216),((.product 70 73),171),((.product 70 82),514),((.product 70 83),267),((.product 70 84),354),((.product 72 75),16),((.product 72 77),74),((.product 72 82),1004),((.product 72 85),795),((.product 72 86),8),((.product 72 90),42),((.product 73 75),54),((.product 73 77),119),((.product 73 82),79),((.product 73 86),27),((.product 73 90),64),((.product 75 79),52),((.product 75 87),108),((.product 77 89),25),((.product 79 84),54),((.product 82 82),591),((.product 82 91),993),((.product 84 84),43),((.product 84 87),93),((.product 84 91),1297),((.product 86 87),166),((.product 86 91),122),((.product 87 90),146)]⟩
private def z6:Rows:=((((base).push (cutRow 4190)).push (cutRow 4191)).push (cutRow 11169)).push (flip (cutRow 1870))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
private theorem p6:pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨1807,5,186,⟨2,[(61,2),(85,1)]⟩,⟨2,[(79,2),(91,1)]⟩⟩,⟨1866,2,1111,⟨2,[(63,2),(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10464,2,2248,⟨2,[(84,1)]⟩,⟨2,[(63,2),(91,1)]⟩⟩,⟨10656,6,1767,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14512,6,712,⟨2,[(91,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨14512,8,1690,⟨2,[(91,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14513,2,1012,⟨2,[(91,1)]⟩,⟨2,[(63,2),(84,1)]⟩⟩,⟨14513,8,977,⟨2,[(91,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14544,5,296,⟨2,[(79,2),(91,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩],[((.product 0 55),375),((.product 0 70),146),((.product 0 82),1184),((.product 0 84),622),((.product 2 82),759),((.product 4 56),122),((.product 4 78),107),((.product 4 90),61),((.product 5 84),140),((.product 6 55),689),((.product 7 56),764),((.product 7 90),382),((.product 7 91),404),((.product 8 70),545),((.product 11 70),638),((.product 12 77),122),((.product 12 78),107),((.product 12 91),717),((.product 13 82),306),((.product 14 61),8),((.product 20 61),61),((.product 24 61),68),((.product 28 61),218),((.product 30 69),20),((.product 33 69),90),((.product 34 61),66),((.product 35 61),54),((.product 40 61),8),((.product 41 55),17),((.product 42 55),20),((.product 42 61),9),((.product 42 84),70),((.product 49 55),19),((.product 49 61),16),((.product 54 70),114),((.product 54 82),431),((.product 55 63),11),((.product 55 78),463),((.product 55 83),90),((.product 55 87),311),((.product 55 91),120),((.product 56 59),114),((.product 56 69),21),((.product 56 85),1250),((.product 57 79),7),((.product 59 63),11),((.product 59 78),627),((.product 59 79),111),((.product 59 87),219),((.product 59 90),57),((.product 61 77),236),((.product 61 87),171),((.product 61 88),544),((.product 63 70),11),((.product 66 91),111),((.product 69 69),57),((.product 69 86),11),((.product 70 83),748),((.product 70 87),209),((.product 70 90),57),((.product 75 85),61),((.product 77 77),7),((.product 77 84),590),((.product 82 82),766),((.product 82 83),421),((.product 82 90),215),((.product 82 91),306),((.product 84 85),219),((.product 84 87),119),((.product 84 91),122),((.product 85 90),595)]⟩
private def z7:Rows:=((((base).push (cutRow 4190)).push (cutRow 4191)).push (flip (cutRow 11169))).push (cutRow 14513)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 63 z7 d7=true:=by decide +kernel
private theorem p7:pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 63 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d8:H14Detailed.Data:=⟨[⟨1807,7,9988194,⟨20,[(61,10),(91,5),(92,5)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨10464,8,13069658,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10656,6,10413223,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10657,9,38417946,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14385,7,12113341,⟨2,[(82,2),(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14448,7,15997639,⟨2,[(82,2),(84,1)]⟩,⟨20,[(61,10),(91,5),(92,5)]⟩⟩],[((.product 0 61),94451),((.product 0 77),14970484),((.product 0 80),13317591),((.product 1 83),1204250),((.product 2 33),878394),((.product 2 44),1152977),((.product 2 47),1515939),((.product 2 48),844662),((.product 8 70),15584416),((.product 13 83),5454545),((.product 14 82),541294),((.product 17 82),709170),((.product 25 82),283241),((.product 28 84),242031),((.product 33 69),141677),((.product 33 82),5045483),((.product 33 83),28335),((.product 35 82),428290),((.product 35 84),242031),((.product 37 82),468320),((.product 43 43),1208456),((.product 46 82),541294),((.product 47 47),110080),((.product 47 48),22668),((.product 48 82),164952),((.product 49 82),1344802),((.product 61 63),2266824),((.product 61 70),3471074),((.product 61 71),9988194),((.product 61 85),9126328),((.product 61 87),6528926),((.product 62 82),7189520),((.product 63 77),3329398),((.product 63 84),11446281),((.product 63 91),2195986),((.product 64 77),6658796),((.product 68 84),11080283),((.product 69 69),4887839),((.product 69 84),1363636),((.product 69 87),16942149),((.product 69 92),531287),((.product 70 78),5596222),((.product 70 82),4704560),((.product 70 84),4374262),((.product 71 77),6658796),((.product 77 85),1877214),((.product 82 90),1170799),((.product 83 84),1363636),((.product 83 87),1806375),((.product 83 90),602125),((.product 84 92),2036600),((.product 85 89),2497048),((.product 85 91),129870),((.product 87 91),4817001),((.product 91 92),3122786),((.product 92 92),360094),((.five 720001250),30)]⟩
private def z8:Rows:=(((((base).push (cutRow 4190)).push (cutRow 4191)).push (flip (cutRow 11169))).push (flip (cutRow 14513))).push (cutRow 10657)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t8:H14Rich.valid 63 z8 d8=true:=by decide +kernel
private theorem p8:pass z8 (.normal d8)=true:=decide_eq_true (H14Rich.validSound 63 z8 d8 t8)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d9:H14Detailed.Data:=⟨[⟨1807,7,51052632,⟨2,[(61,2),(85,1)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨10464,8,180350877,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10656,0,392105263,⟨2,[(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,6,117543860,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14448,7,258947368,⟨2,[(82,2),(84,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩],[((.product 1 83),12807018),((.product 2 69),11689159),((.product 2 82),77485380),((.product 4 63),5087719),((.product 6 69),34790823),((.product 12 85),7982456),((.product 19 82),15035088),((.product 23 83),631579),((.product 24 82),15035088),((.product 25 69),7241116),((.product 26 69),12892488),((.product 28 93),798246),((.product 29 69),3986955),((.product 31 82),28362123),((.product 32 92),2543860),((.product 33 33),2196041),((.product 33 47),4110121),((.product 33 48),3915789),((.product 33 92),11069051),((.product 35 69),12892488),((.product 35 93),798246),((.product 40 82),15035088),((.product 41 69),896986),((.product 43 43),20395592),((.product 44 44),2364912),((.product 44 92),344017),((.product 45 82),16233918),((.product 47 82),3865047),((.product 47 92),5429037),((.product 47 93),2394737),((.product 48 83),3157895),((.product 54 70),4561404),((.product 57 87),7982456),((.product 59 85),7982456),((.product 60 70),3157895),((.product 61 63),47017544),((.product 61 64),11929825),((.product 61 68),74912281),((.product 61 71),59824561),((.product 61 85),115087719),((.product 61 87),38596491),((.product 63 77),31052632),((.product 63 84),177894737),((.product 63 93),1447368),((.product 64 77),47017544),((.product 65 82),46464238),((.product 66 87),97615834),((.product 68 77),70350877),((.product 68 84),153684211),((.product 68 89),1578947),((.product 69 79),31918578),((.product 69 93),9967386),((.product 70 84),50000000),((.product 70 87),16228070),((.product 70 90),701754),((.product 71 77),47017544),((.product 71 91),1578947),((.product 77 85),217894737),((.product 79 84),38596491),((.product 82 91),59912281),((.product 83 90),6403509),((.product 83 92),63630792),((.product 84 85),45570175),((.product 85 89),11973684),((.product 85 91),45000000),((.product 87 91),44130679),((.product 87 92),6535088),((.product 87 93),44816689),((.product 92 92),16798246),((.five 5602876300),399)]⟩
private def z9:Rows:=((((((base).push (cutRow 4190)).push (cutRow 4191)).push (flip (cutRow 11169))).push (flip (cutRow 14513))).push (flip (cutRow 10657))).push (cutRow 5966)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t9:H14Rich.valid 63 z9 d9=true:=by decide +kernel
private theorem p9:pass z9 (.normal d9)=true:=decide_eq_true (H14Rich.validSound 63 z9 d9 t9)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d10:H14Detailed.Data:=⟨[⟨1807,7,8729,⟨2,[(61,2),(85,1)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨1870,12,10037,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10401,8,5682,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10417,12,10773,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10464,8,22780,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10656,0,14116,⟨2,[(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,6,14319,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14385,7,5028,⟨2,[(82,2),(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14448,7,8537,⟨2,[(82,2),(84,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩],[((.product 0 61),8895),((.product 0 91),539),((.product 4 27),184),((.product 4 63),396),((.product 4 87),1953),((.product 4 92),4125),((.product 6 53),2136),((.product 6 55),1280),((.product 6 61),525),((.product 10 82),162),((.product 10 87),3310),((.product 16 82),870),((.product 18 82),514),((.product 20 82),777),((.product 25 70),1473),((.product 31 82),413),((.product 32 69),368),((.product 32 92),111),((.product 33 33),316),((.product 33 69),689),((.product 33 79),297),((.product 33 83),968),((.product 34 92),158),((.product 36 82),2194),((.product 42 70),368),((.product 44 83),1585),((.product 45 82),1212),((.product 46 82),213),((.product 47 47),19),((.product 48 48),137),((.product 48 92),900),((.product 49 93),382),((.product 53 85),3310),((.product 61 63),6593),((.product 61 68),2910),((.product 62 92),3310),((.product 63 80),4217),((.product 63 84),3729),((.product 63 91),267),((.product 64 77),7127),((.product 64 84),1054),((.product 64 91),654),((.product 68 77),5810),((.product 68 80),2716),((.product 68 84),12325),((.product 69 83),16364),((.product 69 87),8094),((.product 69 93),1625),((.product 70 80),2819),((.product 70 82),7187),((.product 70 92),496),((.product 74 77),5018),((.product 74 80),2109),((.product 74 93),1054),((.product 77 85),5921),((.product 77 93),797),((.product 79 92),3694),((.product 83 84),1625),((.product 84 85),8448),((.product 85 92),1213),((.product 86 87),1655),((.product 87 91),438),((.product 91 92),2062)]⟩
private def z10:Rows:=((((((base).push (cutRow 4190)).push (cutRow 4191)).push (flip (cutRow 11169))).push (flip (cutRow 14513))).push (flip (cutRow 10657))).push (flip (cutRow 5966))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t10:H14Rich.valid 63 z10 d10=true:=by decide +kernel
private theorem p10:pass z10 (.normal d10)=true:=decide_eq_true (H14Rich.validSound 63 z10 d10 t10)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d11:H14Detailed.Data:=⟨[⟨1823,7,33402,⟨2,[(50,2),(89,1)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨4190,0,80312,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨4190,13,29455,⟨2,[(88,1)]⟩,⟨2,[(69,2),(89,1)]⟩⟩,⟨10464,8,206742,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,12,60189,⟨2,[(84,1)]⟩,⟨2,[(50,2),(89,1)]⟩⟩,⟨10656,6,111219,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11168,6,31513,⟨2,[(89,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14640,7,383634,⟨2,[(90,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14642,7,63533,⟨2,[(90,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 1 69),21055),((.product 2 79),41676),((.product 4 52),7928),((.product 4 60),20491),((.product 4 73),66),((.product 4 79),24508),((.product 8 69),252233),((.product 8 70),55823),((.product 8 79),101696),((.product 8 89),105863),((.product 9 49),2910),((.product 9 60),5425),((.product 9 61),680),((.product 9 69),12109),((.product 9 84),10561),((.product 10 54),51880),((.product 10 58),34513),((.product 11 69),65940),((.product 11 89),26641),((.product 12 87),2654),((.product 14 72),1374),((.product 18 89),9538),((.product 21 69),284),((.product 32 72),5931),((.product 32 84),610),((.product 33 69),5973),((.product 33 73),2180),((.product 34 73),1188),((.product 34 84),15092),((.product 43 72),31600),((.product 44 72),2876),((.product 44 84),10758),((.product 45 69),672),((.product 47 73),3317),((.product 50 54),67183),((.product 50 58),53507),((.product 50 61),71678),((.product 50 84),179866),((.product 51 89),6361),((.product 52 82),121313),((.product 52 87),94723),((.product 54 68),11502),((.product 54 70),22251),((.product 54 76),11510),((.product 54 79),23291),((.product 54 89),17672),((.product 54 90),33268),((.product 56 76),45715),((.product 57 70),10443),((.product 58 69),4046),((.product 58 70),752),((.product 58 76),23367),((.product 58 79),51808),((.product 58 89),47454),((.product 58 90),23745),((.product 59 87),8322),((.product 60 68),22246),((.product 60 76),28299),((.product 60 90),2169),((.product 61 70),49376),((.product 61 76),22015),((.product 61 77),63360),((.product 61 78),14388),((.product 61 87),66125),((.product 61 89),50643),((.product 63 87),28910),((.product 69 80),45771),((.product 69 82),23375),((.product 69 87),48699),((.product 69 89),27314),((.product 70 77),3030),((.product 70 80),5777),((.product 70 82),11438),((.product 70 84),39390),((.product 72 89),19358),((.product 72 90),50714),((.product 73 82),142617),((.product 73 84),13402),((.product 73 90),27186),((.product 76 77),57485),((.product 76 84),72039),((.product 76 87),9566),((.product 77 77),68903),((.product 79 80),875),((.product 79 82),58976),((.product 80 89),21644),((.product 82 83),20488),((.product 82 89),5621),((.product 82 90),80558),((.product 84 87),37540),((.product 84 89),94173),((.product 87 90),41344),((.product 89 89),12458),((.square #[0,-6,4,-4,12,2,-6,2,-8,0,4,-1,0,0]),277),((.square #[-12,-3,-2,6,-2,6,-3,1,-4,5,-6,-3,5,-9]),23),((.square #[-2,4,3,-2,3,1,-6,0,12,-1,1,-9,4,-1]),375)]⟩
private def z11:Rows:=(((base).push (cutRow 4190)).push (flip (cutRow 4191))).push (cutRow 14642)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t11:H14Rich.valid 63 z11 d11=true:=by decide +kernel
private theorem p11:pass z11 (.normal d11)=true:=decide_eq_true (H14Rich.validSound 63 z11 d11 t11)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d12:H14Detailed.Data:=⟨[⟨1823,7,10139,⟨2,[(50,2),(89,1)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨1823,12,11258,⟨2,[(50,2),(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨5213,1,2942,⟨2,[(82,2),(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,5803,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10656,6,22926,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10688,5,844,⟨2,[(79,2),(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11168,1,5456,⟨2,[(89,1)]⟩,⟨2,[(82,2),(90,1)]⟩⟩,⟨11168,6,3647,⟨2,[(89,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14448,7,14752,⟨2,[(82,2),(84,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨14640,1,16715,⟨2,[(82,2),(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14640,7,5517,⟨2,[(82,2),(85,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 4 49),364),((.product 4 70),669),((.product 4 89),3204),((.product 8 69),15156),((.product 8 70),15866),((.product 8 89),3861),((.product 9 49),50),((.product 9 51),1247),((.product 9 57),381),((.product 9 58),1218),((.product 9 60),2048),((.product 9 61),6418),((.product 9 77),411),((.product 9 82),9195),((.product 9 84),6328),((.product 10 72),8923),((.product 10 90),4652),((.product 11 70),2394),((.product 21 82),12),((.product 22 69),6),((.product 22 82),162),((.product 22 89),174),((.product 24 69),70),((.product 25 82),290),((.product 25 89),496),((.product 27 82),408),((.product 29 82),629),((.product 30 82),186),((.product 32 49),14),((.product 34 82),444),((.product 35 82),618),((.product 35 84),799),((.product 36 69),433),((.product 38 82),138),((.product 38 84),89),((.product 39 69),309),((.product 43 49),99),((.product 43 69),71),((.product 44 82),651),((.product 45 69),503),((.product 47 82),2200),((.product 48 69),518),((.product 50 51),1911),((.product 50 61),4559),((.product 50 72),1222),((.product 50 84),260),((.product 50 86),1076),((.product 50 90),3555),((.product 53 89),2189),((.product 54 70),821),((.product 57 89),312),((.product 58 70),851),((.product 58 76),851),((.product 59 87),3296),((.product 60 76),396),((.product 61 68),1427),((.product 61 77),2149),((.product 61 79),4081),((.product 61 89),1199),((.product 63 79),1117),((.product 68 75),1913),((.product 68 84),5388),((.product 69 84),287),((.product 69 90),2569),((.product 70 75),449),((.product 70 81),181),((.product 70 84),1758),((.product 70 90),513),((.product 72 79),7024),((.product 72 86),912),((.product 74 75),3457),((.product 74 90),1537),((.product 75 75),103),((.product 75 76),2516),((.product 75 77),297),((.product 75 78),3131),((.product 75 89),6879),((.product 76 77),1695),((.product 76 90),295),((.product 77 77),5091),((.product 79 79),1288),((.product 79 90),5122),((.product 80 89),1219),((.product 82 86),302),((.product 83 83),5822),((.product 83 84),4683),((.product 84 85),6547),((.product 84 89),2435),((.product 85 90),81),((.product 86 87),2265),((.product 86 89),416),((.product 88 89),122),((.product 89 90),4456)]⟩
private def z12:Rows:=(((base).push (cutRow 4190)).push (flip (cutRow 4191))).push (flip (cutRow 14642))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t12:H14Rich.valid 63 z12 d12=true:=by decide +kernel
private theorem p12:pass z12 (.normal d12)=true:=decide_eq_true (H14Rich.validSound 63 z12 d12 t12)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d13:H14Detailed.Data:=⟨[⟨94,12,388,⟨2,[(50,2),(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1823,7,8972,⟨2,[(50,2),(88,1)]⟩,⟨2,[(82,2),(84,1)]⟩⟩,⟨4186,2,22109,⟨2,[(71,2),(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10464,2,1758,⟨2,[(84,1)]⟩,⟨2,[(71,2),(88,1)]⟩⟩,⟨10464,8,18719,⟨2,[(84,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10464,12,7356,⟨2,[(84,1)]⟩,⟨2,[(50,2),(88,1)]⟩⟩,⟨10656,6,4666,⟨2,[(85,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨10657,6,906,⟨2,[(88,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11168,6,447,⟨2,[(88,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨11169,6,9556,⟨2,[(88,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨14640,7,25122,⟨2,[(82,2),(85,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 0 22),120),((.product 0 58),10108),((.product 0 61),3654),((.product 0 75),5367),((.product 0 77),1936),((.product 0 80),3576),((.product 0 84),3909),((.product 0 86),96),((.product 2 82),13763),((.product 4 72),171),((.product 4 73),5469),((.product 4 79),3801),((.product 4 88),2409),((.product 8 70),20924),((.product 9 58),4360),((.product 9 72),5026),((.product 9 87),2754),((.product 10 54),3482),((.product 10 56),606),((.product 10 57),675),((.product 10 61),3744),((.product 10 72),9283),((.product 10 84),819),((.product 11 88),447),((.product 13 82),7948),((.product 14 72),21),((.product 14 84),765),((.product 16 82),76),((.product 16 84),846),((.product 18 69),593),((.product 18 82),24),((.product 18 88),102),((.product 20 75),69),((.product 20 82),36),((.product 20 88),92),((.product 22 75),518),((.product 27 82),118),((.product 28 82),21),((.product 30 82),856),((.product 31 82),123),((.product 33 69),89),((.product 34 84),2981),((.product 37 82),580),((.product 38 72),670),((.product 38 84),2026),((.product 39 75),551),((.product 40 75),793),((.product 42 75),179),((.product 43 69),211),((.product 43 72),1042),((.product 44 72),1924),((.product 44 82),934),((.product 47 72),3439),((.product 47 84),85),((.product 48 84),1370),((.product 50 58),4430),((.product 52 84),3011),((.product 53 88),583),((.product 54 56),621),((.product 54 70),2177),((.product 54 88),2417),((.product 55 61),1346),((.product 56 56),1608),((.product 56 77),6041),((.product 56 86),449),((.product 57 77),893),((.product 57 88),532),((.product 58 74),3517),((.product 58 78),1340),((.product 58 83),6480),((.product 58 86),1117),((.product 58 88),3526),((.product 61 77),3406),((.product 61 79),5),((.product 61 86),3043),((.product 61 88),4527),((.product 63 87),8753),((.product 69 87),3507),((.product 72 86),447),((.product 72 87),447),((.product 72 88),3257),((.product 75 76),966),((.product 75 79),407),((.product 75 87),699),((.product 75 88),1883),((.product 76 76),896),((.product 76 79),5018),((.product 76 83),1518),((.product 77 77),835),((.product 77 86),835),((.product 84 87),5998),((.product 84 88),16468),((.product 86 86),97),((.product 86 87),1011)]⟩
private def z13:Rows:=(base).push (flip (cutRow 4190))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t13:H14Rich.valid 63 z13 d13=true:=by decide +kernel
private theorem p13:pass z13 (.normal d13)=true:=decide_eq_true (H14Rich.validSound 63 z13 d13 t13)
private def tree:Chart:=(Chart.cut 4190 (Chart.cut 4191 (Chart.cut 11169 (Chart.cut 1870 (Chart.cut 4446 (Chart.cut 2528 (Chart.cut 10720 (.void v0) (Chart.cut 4410 (Chart.cut 11185 (.normal d1) (.normal d2)) (.normal d3))) (.normal d4)) (.normal d5)) (.normal d6)) (Chart.cut 14513 (.normal d7) (Chart.cut 10657 (.normal d8) (Chart.cut 5966 (.normal d9) (.normal d10))))) (Chart.cut 14642 (.normal d11) (.normal d12))) (.normal d13))
set_option maxRecDepth 8192 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩),p3⟩)⟩),p4⟩),p5⟩),p6⟩),(Bool.and_eq_true_iff.mpr ⟨p7,(Bool.and_eq_true_iff.mpr ⟨p8,(Bool.and_eq_true_iff.mpr ⟨p9,p10⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p11,p12⟩)⟩),p13⟩)
end Cert

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:Cert.base=(((((baseOf 10400)).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Detailed.cutRow 2103)).push (H14Packet.flip (H14Detailed.cutRow 14704)):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
 intro w h p0 p1 p2 p3
 apply convert
 apply H14Detailed.chartSound Cert.tree Cert.base Cert.checked w h.1.1
 · rw[baseEq];exact (pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ false w p0)) _ (massSide ⟨10656,by decide⟩ true w p1)) _ (massSide ⟨2103,by decide⟩ true w p2)) _ (massSide ⟨14704,by decide⟩ false w p3))
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1.H2 := OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H2.Actual.closed
