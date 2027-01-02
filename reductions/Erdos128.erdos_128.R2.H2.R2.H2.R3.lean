import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2
import Mathlib
/-
Every actual finite graph mapping into a Vega host of any index subject to one of 221 occupied-support patterns on its eight peripheral sites has a floor-half spanning at most n^2/50 edges. The fibres may be empty, unequal or incomplete. Twelve explicit three-colour clock foldings keep the entire arbitrary Andrasfai core, then compress to an Andrasfai graph. This includes deleting any consecutive pair of ring sites or a ring site and its nonadjacent apex. Six minimal obstructions refer only to these twelve maps; no counterexample is claimed. Nonfolding supports with both apices present and those without are the residual children. A cyclic minimum-prefix proof of the Bedenknecht--Mota--Reiher--Schacht sparse-half theorem is included, with the two-fifths independent-set bound and floor rounding. This is not a solution to all Vega cases or unrestricted Erdos 128. Compare Bispo--Mendonca--Mota section 6 (arXiv:2612.17292) and Bispo--Mendonca--Mota--Parente on vertex-deleted/weighted cases. Credit @sanchan for the host, @osvo #306596 for the separate asymptotic word and exterior-mass reduction, @DonnieFi, @adammcarter and @bigdegenenergy for independent-set or rounding foundations; @damred for the certified support census, foldings, and discrete proof.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R3
namespace VegaRankJan2
open Finset
private abbrev Core (i:ℕ):=Fin (3*i-1)
private def shade (i:ℕ) (v:Core i):Fin 3:=if v.val< i then 0 else if v.val<2*i then 1 else 2
private def whenAt (i:ℕ) (v:Core i):ℕ:=if v.val< i then 3*v.val else if v.val<2*i then 3*(v.val-i)+1 else 3*(v.val-2*i)+2
private def circ (i:ℕ) (p q:Core i):Prop:=
 i≤(q.val+(3*i-1)-p.val)%(3*i-1) ∧ (q.val+(3*i-1)-p.val)%(3*i-1)≤2*i-1
private def step (p q:Fin 3×ℕ):Prop:=q.1=p.1+1 ∧ p.2< q.2
private def time (i:ℕ) (p:Core i):Fin 3×ℕ:=(shade i p,whenAt i p)
lemma remF {p q N:ℕ}(h:p≤ q) (hq:q< N):
 (q+N-p)%N=q-p:=by
 have e:q+N-p=q-p+N:=by omega
 rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma remB {p q N:ℕ}(h:q< p) (hp:p< N):
 (q+N-p)%N=q+N-p:=Nat.mod_eq_of_lt (by omega)
private lemma succ_table : ∀a b:Fin 3,b=a+1→ a.val< b.val∨(a=2 ∧ b=0):=by decide
set_option maxHeartbeats 1000000 in
lemma circ_iff (i:ℕ) (hi:0< i) (p q:Core i):
 circ i p q↔step (time i p) (time i q)∨step (time i q) (time i p):=by
 have hp:=p.isLt;have hq:=q.isLt
 unfold circ step time
 dsimp only[Prod.fst,Prod.snd]
 by_cases ord:p.val≤ q.val
 · rw[remF ord hq]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega
 · rw[remB (by omega) hp]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega
private def rank (S:Finset ℕ) (t:ℕ):ℕ:=(S.filter (·< t)).card
lemma rank_le (S:Finset ℕ) (t:ℕ):rank S t≤ S.card:=Finset.card_le_card (Finset.filter_subset _ _)
lemma rank_mon (S:Finset ℕ){a b:ℕ}(e:a≤ b):rank S a≤ rank S b:=by
 apply card_le_card
 intro z h;obtain ⟨h1,h2⟩:=mem_filter.mp h
 exact mem_filter.mpr ⟨h1,lt_of_lt_of_le h2 e⟩
lemma rank_strict (S:Finset ℕ){a b:ℕ}(ha:a∈S) (ab:a< b):rank S a< rank S b:=by
 have st:insert a (S.filter (·< a))⊆ S.filter (·< b):=by
  intro z h;rcases mem_insert.mp h with e|e
  · subst z;exact mem_filter.mpr ⟨ha,ab⟩
  · have m:=mem_filter.mp e;exact mem_filter.mpr ⟨m.1,lt_trans m.2 ab⟩
 have bad:a∉S.filter (·< a):=by simp
 have le:=card_le_card st;rw[card_insert_of_notMem bad]at le
 exact le
lemma rank_lt (S:Finset ℕ){a:ℕ}(h:a∈S):rank S a< S.card:=
 lt_of_lt_of_le (rank_strict S h (Nat.lt_succ_self _)) (rank_le S _)
private def packed (S:Finset ℕ) (x:Fin 3×ℕ) (rare:x.1=2→ x.2∈S):Core (S.card+1):=
 ⟨x.1.val*(S.card+1)+rank S x.2,by
   have le:=rank_le S x.2
   have lt:x.1=2→ rank S x.2< S.card:=fun e=> rank_lt S (rare e)
   rcases x with ⟨c,t⟩;fin_cases c <;> simp_all <;> omega⟩
theorem unpacked (S:Finset ℕ) (x:Fin 3×ℕ) (rare:x.1=2→ x.2∈S):
 time (S.card+1) (packed S x rare)=(x.1,3*rank S x.2+x.1.val):=by
 have le:=rank_le S x.2; have lt:x.1=2→ rank S x.2< S.card:=fun e=> rank_lt S (rare e)
 rcases x with ⟨c,t⟩;fin_cases c <;> simp_all [time,packed,shade,whenAt] <;> (try split_ifs) <;> simp_all <;> first | exact ⟨by omega,by omega⟩ | omega
lemma forward (S:Finset ℕ) (x y:Fin 3×ℕ) (rx:x.1=2→ x.2∈S) (ry:y.1=2→ y.2∈S) (e:step x y):
 step (time _ (packed S x rx)) (time _ (packed S y ry)):=by
 rw[unpacked,unpacked];refine ⟨e.1,?_⟩;dsimp only [Prod.snd]
 have h:=rank_mon S e.2.le
 have h':x.1=2→ rank S x.2< rank S y.2:=fun c=> rank_strict S (rx c) e.2
 rcases succ_table _ _ e.1 with h0|⟨h0,h1⟩
 · omega
 · have hs:=h' h0; have xx:=x.1.isLt; have yy:=y.1.isLt;omega
theorem compress (S:Finset ℕ) (x y:Fin 3×ℕ) (rx:x.1=2→ x.2∈S) (ry:y.1=2→ y.2∈S) (e:step x y∨step y x):
 circ (S.card+1) (packed S x rx) (packed S y ry):=by
 apply (circ_iff (S.card+1) (by omega) _ _).mpr
 exact e.imp (forward S x y rx ry) (forward S y x ry rx)
end VegaRankJan2

namespace VegaTailLiteBasisJan2
open Finset VegaRankJan2
private abbrev V (I:Type):=I ⊕ Fin 8
private abbrev Clock:=(Fin 3×ℕ) ⊕ Fin 8
private def same (i:Fin 3)(p:Fin 8):Bool:=decide (p.val<6 ∧ p.val%3=i.val)
private def tail(p q:Fin 8):Bool:=decide ((p.val<6 ∧ q.val<6 ∧ ((p.val+1)%6=q.val ∨ (q.val+1)%6=p.val)) ∨
 (p.val=6 ∧ (q.val=0∨q.val=4∨q.val=2∨q.val=7)) ∨ (q.val=6 ∧ (p.val=0∨p.val=4∨p.val=2∨p.val=7)) ∨
 (p.val=7 ∧ (q.val=3∨q.val=1∨q.val=5∨q.val=6)) ∨ (q.val=7 ∧ (p.val=3∨p.val=1∨p.val=5∨p.val=6)))
private def liftClk {I:Type}(c:I→Fin 3)(k:I→ℕ):V I→Clock:= Sum.elim (fun p=>.inl (c p,k p)) Sum.inr
private def edge : Clock→Clock→Prop
  | .inl a,.inl b => (b.1=a.1+1 ∧ a.2<b.2) ∨ (a.1=b.1+1 ∧ b.2<a.2)
  | .inl a,.inr q | .inr q,.inl a => same a.1 q=true
  | .inr p,.inr q => tail p q=true
private def adjV (i:ℕ) : V (Core i)→V (Core i)→Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
      i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
      (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
private lemma same_tab : ∀j:Fin 3,∀p:Fin 8,
  same j p=true ↔ (((p.val=0∨p.val=3)∧j=0) ∨ ((p.val=4∨p.val=1)∧j=1) ∨ ((p.val=2∨p.val=5)∧j=2)) := by decide +kernel
private lemma mixed (i:ℕ)(v:Core i)(p:Fin 8)(e:adjV i (.inl v) (.inr p)):same (shade i v) p=true := by
  apply (same_tab _ _).mpr
  rcases e with ⟨h,k⟩|⟨h,a,b⟩|⟨h,k⟩
  · exact Or.inl ⟨h,by simp only[shade,if_pos k]⟩
  · exact Or.inr (Or.inl ⟨h,by simp only[shade,if_neg (not_lt_of_ge a),if_pos b]⟩)
  · exact Or.inr (Or.inr ⟨h,by simp only[shade,if_neg (show ¬ v.val < i by omega),if_neg (not_lt_of_ge k)]⟩)
private lemma shell : ∀p q:Fin 8,adjV 1 (.inr p) (.inr q)→tail p q = true := by
  intro p q;fin_cases p <;> fin_cases q <;> simp +decide [adjV,tail]
theorem hom (i:ℕ)(hi:0 < i) (v u:V (Core i))(e:adjV i v u):
    edge (liftClk (shade i) (whenAt i) v) (liftClk (shade i) (whenAt i) u) := by
  rcases v with v|v <;> rcases u with u|u
  · exact (circ_iff i hi v u).mp e
  · exact mixed i v u e
  · exact mixed i u v e
  · exact shell v u e
end VegaTailLiteBasisJan2

namespace VegaTailLiteOrderJan2
open Finset VegaTailLiteBasisJan2 VegaRankJan2
private def masks : Array ℕ := #[111,123,126,159,183,189,207,222,231,243,249,252]
private def cols : Array (Array (Fin 3)) := #[#[1,0,1,2,0,0,0,0],#[1,0,0,1,2,0,0,0],#[0,0,1,2,0,1,2,0],#[1,0,1,2,0,0,0,1],#[1,0,1,0,2,0,0,1],#[1,0,0,1,2,0,0,2],#[1,0,1,2,0,0,0,1],#[0,0,1,2,0,0,2,1],#[1,0,1,0,0,0,0,1],#[1,0,0,0,2,0,0,1],#[1,0,0,1,2,0,0,2],#[0,0,0,1,0,1,1,0]]
private def levels : Array (Array ℕ) := #[#[5,0,1,2,0,4,0,0],#[5,0,0,2,3,4,4,0],#[0,0,1,2,3,4,2,0],#[5,0,1,2,3,0,0,1],#[5,0,1,0,3,4,0,5],#[5,0,1,2,3,4,0,3],#[4,0,1,2,0,0,0,1],#[0,0,1,2,3,0,2,1],#[4,0,1,0,0,3,0,4],#[4,0,0,0,2,3,3,4],#[4,0,0,1,2,3,3,2],#[0,0,3,4,0,1,4,0]]
private def bars : Array ℕ := #[3,1,5,4,2,0,3,4,2,1,0,2]
private def active (k:Fin 12)(p:Fin 8):Bool:=(masks[k.val]?.getD 0).testBit p.val
private def tc (k:Fin 12)(p:Fin 8):Fin 3:=((cols[k.val]?.getD #[])[p.val]?).getD 0
private def level (k:Fin 12)(p:Fin 8):ℕ:=((levels[k.val]?.getD #[])[p.val]?).getD 0
private def bar (k:Fin 12):ℕ:=bars[k.val]?.getD 0
private lemma mix : ∀k:Fin 12,∀p:Fin 8,∀j:Fin 3,active k p=true→same j p=true→
   (j=tc k p+1 ∧ level k p<bar k) ∨ (tc k p=j+1 ∧ bar k<level k p) := by decide +kernel
private lemma ext : ∀k:Fin 12,∀p q:Fin 8,active k p=true→active k q=true→tail p q=true→
   (tc k q=tc k p+1 ∧ level k p<level k q) ∨ (tc k p=tc k q+1 ∧ level k q<level k p) := by decide +kernel
private def ok (m:Fin 256) : Bool := decide (∃k:Fin 12,∀p:Fin 8,m.val.testBit p.val=true→active k p=true)
/-- Exact enumeration of arbitrary present/absent peripheral classes in this explicit folding scheme. -/
theorem census : ((univ:Finset (Fin 256)).filter (fun m=>ok m=true)).card=221 := by decide +kernel
private def obs : Array ℕ := #[63,85,170,219,237,246]
/-- Six inclusion-minimal obstructions *to these extension plans*, not to the underlying graph problem. -/
theorem masks_ok : ∀m:Fin 256, ok m=true ↔ ∀j:Fin 6,m.val &&& (obs[j.val]?.getD 0)≠(obs[j.val]?.getD 0) := by decide +kernel

private def times (k:Fin 12)(W:ℕ):Clock→Fin 3×ℕ:=Sum.elim (fun v=>(v.1,bar k*W+v.2)) (fun p=>(tc k p,level k p*W))
private def valid (k:Fin 12)(W:ℕ):Clock→Prop:=Sum.elim (fun v=>v.2<W) (fun p=>active k p=true)
private lemma sep {a b d W:ℕ} (h:a<b)(w:d<W): a*W+d<b*W:=by
  calc a*W+d < a*W+W := Nat.add_lt_add_left w _
       _ = (a+1)*W := by rw[Nat.add_mul,Nat.one_mul]
       _ ≤ b*W := Nat.mul_le_mul_right _ (by omega)
lemma map (k:Fin 12)(W:ℕ)(v u:Clock)(wv:valid k W v)(wu:valid k W u)(pos:0<W)(ed:edge v u):
 step (times k W v) (times k W u) ∨ step (times k W u) (times k W v) := by
  rcases v with v|v <;>rcases u with u|u
  all_goals dsimp only [step,times,Sum.elim_inr,Sum.elim_inl]
  · rcases ed with h|h
    · exact Or.inl ⟨h.1,Nat.add_lt_add_left h.2 _⟩
    · exact Or.inr ⟨h.1,Nat.add_lt_add_left h.2 _⟩
  · rcases mix k u v.1 wu ed with h|h
    · exact Or.inr ⟨h.1,lt_of_lt_of_le (by simpa only[Nat.add_zero] using sep h.2 pos) (Nat.le_add_right _ v.2)⟩
    · exact Or.inl ⟨h.1,sep h.2 wv⟩
  · rcases mix k v u.1 wv ed with h|h
    · exact Or.inl ⟨h.1,lt_of_lt_of_le (by simpa only[Nat.add_zero] using sep h.2 pos) (Nat.le_add_right _ u.2)⟩
    · exact Or.inr ⟨h.1,sep h.2 wu⟩
  · rcases ext k v u wv wu ed with h|h
    · exact Or.inl ⟨h.1,by simpa only[Nat.add_zero] using sep h.2 pos⟩
    · exact Or.inr ⟨h.1,by simpa only[Nat.add_zero] using sep h.2 pos⟩
end VegaTailLiteOrderJan2

namespace CircularHalfCycleJan2
open Finset
private def pref (f:ℕ→ℤ) (k:ℕ):ℤ:=∑i∈range k,f i
lemma pref_add (f:ℕ→ℤ) (a b:ℕ):pref f (a+b)=pref f a + ∑j∈range b,f (a+j):=by
 unfold pref;rw[sum_range_add]
lemma good_rotation (n:ℕ) (hn:0< n) (f:ℕ→ℤ) (per:∀j,f (n+j)=f j) (total:0≤ pref f n):
 ∃r< n,∀k≤ n,0≤∑j∈range k,f (r+j):=by
 obtain ⟨r,rr,lo⟩:=exists_min_image (range n) (pref f) ⟨0,mem_range.mpr hn⟩
 have hr:=mem_range.mp rr
 refine ⟨r,hr,fun k hk=>?_⟩
 have h:=pref_add f r k
 by_cases wrap:r+k< n
 · have m:=lo (r+k) (mem_range.mpr wrap);omega
 · let s:=r+k-n
   have e:n+s=r+k:=by dsimp[s];omega
   have hs:s< n:=by dsimp[s];omega
   have m:=lo s (mem_range.mpr hs)
   have h':pref f (r+k)=pref f n+pref f s:=by
    rw[←e,pref_add];simp only[per,pref]
   omega

private def charge (n:ℕ) (d:ℕ→ℕ) (r:ℕ):ℕ:=∑j∈range (n/2), (n/2-(j+1+d (r+j)))
lemma linear_sum (u:ℕ):2*(∑j∈range u,(j:ℤ))=(u:ℤ)*((u:ℤ)-1):=by
 induction u with
 | zero=> simp
 | succ u ih=> rw[sum_range_succ];push_cast;linear_combination ih
theorem window (n:ℕ) (hn:0< n) (d:ℕ→ℕ) (period:∀i,d (n+i)=d i)
 (mono:∀i,d i≤1+d (i+1))
 (dense:0≤ pref (fun i=>(10:ℤ)*(d i)+5-3*n) n):
 ∃r< n,50*charge n d r≤ n^2:=by
 let m:=n/2
 obtain ⟨r,hr,good⟩:=good_rotation n hn (fun i=>(10:ℤ)*d i+5-3*n) (by intro j;rw[period]) dense
 have mo:Monotone (fun j:ℕ=> j+1+d (r+j)):=by
  apply monotone_nat_of_le_succ;intro j;have h:=mono (r+j);rw [Nat.add_assoc] at h;omega
 have ex:∃j:ℕ,m≤ j+1+d (r+j):=⟨m,by omega⟩
 let t:=Nat.find ex
 have ht:m≤ t+1+d (r+t):=Nat.find_spec ex
 have tm:t≤ m:=Nat.find_min' ex (by omega)
 have bef:∀j< t,j+1+d (r+j)< m:=by intro j h;exact lt_of_not_ge (Nat.find_min ex h)
 have aft:∀j,t≤ j→ m≤ j+1+d (r+j):=fun j h=> le_trans ht (mo h)
 have ce:charge n d r=∑j∈range t, (m-(j+1+d (r+j))):=by
  unfold charge;change (∑j∈range m, (m-(j+1+d (r+j))))=_
  apply (sum_subset (range_mono tm) ?_).symm
  intro j hj nj;exact Nat.sub_eq_zero_of_le (aft j (by simpa only[mem_range,not_lt] using nj))
 have ce':(charge n d r:ℤ)=∑j∈range t,((m:ℤ)-(j:ℤ)-1-(d (r+j):ℤ)):=by
  rw[ce,Nat.cast_sum];apply sum_congr rfl;intro j hj
  rw[Nat.cast_sub (bef j (mem_range.mp hj)).le];push_cast;ring
 have tn:t≤ n:=le_trans tm (Nat.div_le_self _ _)
 have pos:=good t tn
 simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at ce' pos
 have li:=linear_sum t
 have tw:2*m≤ n:=Nat.mul_div_le n 2
 have tw':(2:ℤ)*m≤ n:=by exact_mod_cast tw
 have mt:=mul_le_mul_of_nonneg_right tw' (Nat.cast_nonneg (α:=ℤ) t)
 refine ⟨r,hr,?_⟩;zify;push_cast
 nlinarith only[ce',pos,li,mt,sq_nonneg ((n:ℤ)-5*t)]
end CircularHalfCycleJan2

namespace CircularHalfGraphJan2
open Finset SimpleGraph CircularHalfCycleJan2
theorem window_edges {V:Type} [Fintype V] (G:SimpleGraph V) (u:ℕ→ V) (n m r:ℕ) (hm:m≤ n)
 (d:ℕ→ℕ) (close:∀i l,0< l→ l≤ d i→¬G.Adj (u i) (u (i+l)))
 (inj:∀x y,x< n→ y< n→ u (r+x)=u (r+y)→ x=y):
 ∃T:Finset V,T.card=m ∧ (G.induce (T:Set V)).edgeSet.ncard≤∑j∈range m, (m-(j+1+d (r+j))):=by
 classical
 let v:=fun j=> u (r+j)
 let T:Finset V:=(range m).image v
 have ct:T.card=m:=by
  rw[Finset.card_image_of_injOn];exact Finset.card_range m
  intro i hi j hj E; exact inj i j (lt_of_lt_of_le (mem_range.mp hi) hm) (lt_of_lt_of_le (mem_range.mp hj) hm) E
 let B:Finset (Σ_:ℕ,ℕ):=(range m).sigma (fun j=> Ico (j+1+d (r+j)) m)
 let P:=B.image (fun z=> s(v z.1,v z.2))
 have valid (j k:ℕ) (hj:j< m) (hk:k< m) (jk:j< k) (g:G.Adj (v j) (v k)):s(v j,v k)∈P:=by
  have far:d (r+j)< k-j:=by
   by_contra! h
   apply close (r+j) (k-j) (by omega) h
   have e:r+j+(k-j)=r+k:=by omega
   simpa only[e] using g
  apply mem_image.mpr
  refine ⟨⟨j,k⟩,mem_sigma.mpr ⟨mem_range.mpr hj,mem_Ico.mpr ⟨by change j+1+d (r+j)≤k;omega,hk⟩⟩,rfl⟩
 have sub:(G.edgeFinset.filter (fun e=> e.toFinset⊆T))⊆P:=by
  intro e h
  obtain ⟨⟨x,y⟩,rfl⟩:=Sym2.mk_surjective e
  obtain ⟨eg,st⟩:=mem_filter.mp h
  have g:G.Adj x y:=by simpa using eg
  obtain ⟨j,hj,rfl⟩:=mem_image.mp (st (by simp : x∈(s(x,y):Sym2 V).toFinset))
  obtain ⟨k,hk,rfl⟩:=mem_image.mp (st (by simp : y∈(s(v j,y):Sym2 V).toFinset))
  rcases lt_trichotomy j k with jk|jk|kj
  · exact valid _ _ (mem_range.mp hj) (mem_range.mp hk) jk g
  · subst k;exact (g.ne rfl).elim
  · change s(v j,v k)∈P;rw[Sym2.eq_swap];exact valid _ _ (mem_range.mp hk) (mem_range.mp hj) kj g.symm
 have bound:=le_trans (card_le_card sub) (card_image_le (s:=B) (f:=fun z=> s(v z.1,v z.2)))
 rw[card_filter_edgeFinset_toFinset_subset] at bound
 have ec:(G.induce (T:Set V)).edgeSet.ncard=(G.induce (T:Set V)).edgeFinset.card:=Set.ncard_eq_toFinset_card' _
 refine ⟨T,ct,?_⟩
 rw[ec]
 simpa only[B,card_sigma,Nat.card_Ico] using bound

theorem actual {V:Type} [Fintype V] (G:SimpleGraph V) (u:ℕ→ V) (d:ℕ→ℕ)
 (pos:0< Fintype.card V) (period:∀i,d (Fintype.card V+i)=d i)
 (mono:∀i,d i≤1+d (i+1))
 (dense:0≤ pref (fun i=>(10:ℤ)*d i+5-3*Fintype.card V) (Fintype.card V))
 (close:∀i l,0< l→ l≤ d i→¬G.Adj (u i) (u (i+l)))
 (inj:∀r x y,x< Fintype.card V→ y< Fintype.card V→ u (r+x)=u (r+y)→ x=y):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨r,_,h⟩:=window _ pos d period mono dense
 obtain ⟨T,c,b⟩:=window_edges G u (Fintype.card V) (Fintype.card V/2) r (Nat.div_le_self _ _) d close (inj r)
 exact ⟨T,c,le_trans (Nat.mul_le_mul_left 50 b) h⟩
end CircularHalfGraphJan2

namespace CircularHalfOrderJan2
open Finset
private structure OrderData (n:ℕ) where
 t:ℕ
 ht:0< t
 loc:Fin n→ℕ
 bound:∀i,loc i<3*t
 inc:StrictMono loc
namespace OrderData
variable {n:ℕ} [NeZero n] (H:OrderData n)
private def ix (k:ℕ):Fin n:=⟨k%n,Nat.mod_lt _ (NeZero.pos n)⟩
private def lift (k:ℕ):ℕ:=(3*H.t)*(k/n)+H.loc (ix k)
lemma lift_small (i:Fin n):H.lift i.val=H.loc i:=by
 have e:ix i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
 simp only[lift,Nat.div_eq_of_lt i.isLt,Nat.mul_zero,Nat.zero_add,e]
lemma lift_period (k:ℕ):H.lift (n+k)=H.lift k+3*H.t:=by
 have e:(ix (n+k):Fin n)=ix k:=by apply Fin.ext;dsimp[ix];rw[Nat.add_comm n k,Nat.add_mod_right]
 have h:(n+k)/n=k/n+1:=by rw[Nat.add_comm n k,Nat.add_div_right _ (NeZero.pos n)]
 simp only[lift,e,h];ring
lemma lift_inc:StrictMono H.lift:=by
 intro a b ab
 have dl:a/n≤ b/n:=Nat.div_le_div_right ab.le
 rcases lt_or_eq_of_le dl with l|l
 · have b1:=H.bound (ix a)
   have b2:=Nat.mul_le_mul_left (3*H.t) (Nat.succ_le_of_lt l)
   dsimp only[lift];rw[Nat.mul_succ] at b2;omega
 · have r1:=Nat.mod_add_div a n;have r2:=Nat.mod_add_div b n;rw[l]at r1
   have e:(ix a:Fin n)< ix b:=by change a%n< b%n;omega
   dsimp only[lift];rw[l];exact Nat.add_lt_add_left (H.inc e) _
private lemma exists_far (i:ℕ):∃j,H.lift i+H.t< H.lift (i+j):=by
 refine ⟨n,?_⟩;rw[Nat.add_comm i n,H.lift_period];have h:=H.ht;omega
private def first (i:ℕ):ℕ:=Nat.find (H.exists_far i)
private def d (i:ℕ):ℕ:=H.first i-1
private lemma first_p (i:ℕ):H.lift i+H.t< H.lift (i+H.first i):=Nat.find_spec (H.exists_far i)
private lemma first_pos (i:ℕ):0< H.first i:=by
 by_contra! h;have e:H.first i=0:=by omega
 have p:=H.first_p i;rw[e,Nat.add_zero]at p;omega
lemma d_lt (i:ℕ):H.d i< n:=by
 have f:H.first i≤ n:=Nat.find_min' (H.exists_far i) (by rw[Nat.add_comm i n,H.lift_period];have h:=H.ht;omega)
 have p:=H.first_pos i;unfold d;omega
lemma d_iff (i j:ℕ):j≤ H.d i↔H.lift (i+j)≤ H.lift i+H.t:=by
 have z:=H.first_pos i
 constructor
 · intro h;have h':j< H.first i:=by unfold d at h;omega
   exact le_of_not_gt (Nat.find_min (H.exists_far i) h')
 · intro h;by_contra! ng
   have h':H.first i≤ j:=by unfold d at ng;omega
   have l:=H.lift_inc.monotone (Nat.add_le_add_left h' i)
   have p:=H.first_p i;omega
lemma periodic (i:ℕ):H.d (n+i)=H.d i:=by
 have iff (j:ℕ):j≤ H.d (n+i)↔j≤ H.d i:=by
  rw[H.d_iff,H.d_iff,Nat.add_assoc,H.lift_period,H.lift_period];omega
 exact Nat.le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)
lemma slowly (i:ℕ):H.d i≤1+H.d (i+1):=by
 by_cases z:H.d i=0
 · omega
 · have e:i+1+(H.d i-1)=i+H.d i:=by omega
   have a:=(H.d_iff i (H.d i)).mp le_rfl
   have b:H.lift i≤H.lift (i+1):=H.lift_inc.monotone (Nat.le_succ i)
   have c:H.d i-1≤ H.d (i+1):=(H.d_iff _ _).mpr (by rw[e];omega)
   omega
private def dist (i j:Fin n):ℕ:=if i≤ j then H.loc j-H.loc i else 3*H.t+H.loc j-H.loc i
lemma delta_val (i j:Fin n):(j-i).val=if i≤ j then j.val-i.val else n+j.val-i.val:=by
 rw[Fin.val_sub];split_ifs with le
 · have eq:n-i.val+j.val=(j.val-i.val)+n:=by have:=i.isLt;change i.val≤ j.val at le;omega
   rw[eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by have:=j.isLt;omega)]
 · have li:j.val< i.val:=lt_of_not_ge le
   have e:n-i.val+j.val=n+j.val-i.val:=by have:=i.isLt;omega
   rw[e,Nat.mod_eq_of_lt (by omega)]
lemma lift_delta (i j:Fin n):H.lift (i.val+(j-i).val)=H.lift i.val+H.dist i j:=by
 rw[delta_val];unfold dist;split_ifs with h
 · have e:i.val+(j.val-i.val)=j.val:=by change i.val≤ j.val at h;omega
   rw[e,H.lift_small,H.lift_small];have l:=H.inc.monotone h;omega
 · have e:i.val+(n+j.val-i.val)=n+j.val:=by have:=i.isLt;omega
   rw[e,H.lift_period,H.lift_small,H.lift_small];have b:=H.bound i;omega
lemma dist_d (i j:Fin n):(j-i).val≤ H.d i.val↔H.dist i j≤ H.t:=by rw[H.d_iff,H.lift_delta];omega
lemma dist_sum (i j:Fin n) (ne:i≠j):H.dist i j+H.dist j i=3*H.t:=by
 rcases lt_or_gt_of_ne ne with h|h
 · have a:=H.inc h;have b:=H.bound j;simp only[dist,if_pos h.le,if_neg (not_le_of_gt h)];omega
 · have a:=H.inc h;have b:=H.bound i;simp only[dist,if_pos h.le,if_neg (not_le_of_gt h)];omega
end OrderData
export OrderData (ix dist)
end CircularHalfOrderJan2

namespace CircularHalfCountJan2
open Finset CircularHalfOrderJan2 CircularHalfCycleJan2
variable {n:ℕ}[NeZero n] (H:OrderData n)
private def near (i j:Fin n):Prop:=i≠j ∧ H.dist i j≤ H.t
private instance (i j:Fin n):Decidable (near H i j):=by unfold near;infer_instance
private def zone (i j:Fin n):Prop:=H.t< H.dist i j ∧ H.t< H.dist j i
private instance (i j:Fin n):Decidable (zone H i j):=by unfold zone;infer_instance
private def opp (i:Fin n):Finset (Fin n):=univ.filter (zone H i)
lemma dist_self (i:Fin n):H.dist i i=0:=by simp[CircularHalfOrderJan2.dist]
lemma row (i:Fin n): (∑j:Fin n, if near H i j then (1:ℤ) else 0)=H.d i.val:=by
 let w:=fun l:ℕ=> if 0< l ∧ l≤ H.d i.val then (1:ℤ) else 0
 have e (j:Fin n):(if near H i j then (1:ℤ) else 0)=w (j-i).val:=by
  have E:(0<(j-i).val)↔i≠j:=by
   rw[Nat.pos_iff_ne_zero];constructor
   · intro h eq;subst j;simpa using h
   · intro h z;have u:j-i=0:=Fin.ext (by simpa using z)
     exact h (sub_eq_zero.mp u).symm
  simp only[w,near,E,H.dist_d]
 have h:=Equiv.sum_comp (Equiv.subRight i) (fun j:Fin n=> w j.val)
 simp only [Equiv.subRight_apply] at h
 have R:((range n).filter (fun l=>0< l ∧ l≤ H.d i.val))=Icc 1 (H.d i.val):=by
  ext j;simp only[mem_filter,mem_range,mem_Icc];have z:=H.d_lt i.val;omega
 simp_rw[e];rw[h,Fin.sum_univ_eq_sum_range];unfold w
 rw[←sum_filter,R];simp
lemma partition (i j:Fin n): (if i=j then (1:ℤ) else 0)+(if near H i j then 1 else 0)+
 (if near H j i then 1 else 0)+(if zone H i j then 1 else 0)=1:=by
 by_cases e:i=j
 · subst j;simp [near,zone,dist_self]
 · have eo:=Ne.symm e;have ds:=H.dist_sum i j e;have hp:=H.ht
   unfold near zone
   by_cases f:H.dist i j≤ H.t <;> by_cases b:H.dist j i≤ H.t <;> simp_all <;> omega
lemma zone_sum (i:Fin n):(∑j:Fin n,if zone H i j then (1:ℤ) else 0)=(opp H i).card:=by
 rw[←sum_filter];simp only[opp,sum_const,nsmul_eq_mul,mul_one]
theorem dense (cap:∀i:Fin n,5*(opp H i).card≤2*n):
 0≤ pref (fun j=>(10:ℤ)*H.d j+5-3*n) n:=by
 have p (i:Fin n):
  1+(H.d i.val:ℤ)+(∑j:Fin n,if near H j i then (1:ℤ) else 0)+(opp H i).card=n:=by
  have s:=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun j _=> partition H i j)
  simp only[sum_add_distrib,row,zone_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at s
  simpa using s
 have p':=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun i _=> p i)
 have swapped:(∑i:Fin n,∑j:Fin n,if near H j i then (1:ℤ) else 0)=∑i:Fin n,(H.d i.val:ℤ):=by
  rw[sum_comm];simp_rw[row]
 simp only[sum_add_distrib,swapped,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p'
 have q (i:Fin n):(5:ℤ)*(opp H i).card≤2*n:=by exact_mod_cast cap i
 have u:=sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=> q i)
 simp only[←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
 unfold pref;rw[←Fin.sum_univ_eq_sum_range]
 simp only[sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 linarith only[p',u]
theorem zone_short (i a b:Fin n) (ha:zone H i a) (hb:zone H i b):
 H.dist a b≤ H.t∨H.dist b a≤ H.t:=by
 have na:i≠a:=by rintro rfl;have h:=ha.1;rw[dist_self]at h;omega
 have nb:i≠b:=by rintro rfl;have h:=hb.1;rw[dist_self]at h;omega
 have da:=H.dist_sum i a na;have db:=H.dist_sum i b nb
 have af:=ha.1;have ag:=ha.2;have bf:=hb.1;have bg:=hb.2
 have ia:=H.bound i;have aa:=H.bound a;have ba:=H.bound b
 unfold CircularHalfOrderJan2.dist at *
 simp only[←H.inc.le_iff_le] at *
 split_ifs at * <;> omega
end CircularHalfCountJan2

namespace R27HighAlphaJan2
open Finset
open scoped Classical
noncomputable section
private theorem indep_ge_half_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (hIw : 1 / 2 ≤ ∑ z ∈ I, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  set α := ∑ z ∈ I, w z
  have hα_pos : 0 < α := by linarith
  have hc0 : 0 ≤ 1 / (2 * α) := by positivity
  have hc1 : 1 / (2 * α) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨fun z => if z ∈ I then (1 / (2 * α)) * w z else 0, ?_, ?_, ?_⟩
  · intro z; dsimp only; split_ifs
    · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z => z ∈ I) = I := by ext z; simp
    rw [hfilt, ← Finset.mul_sum]
    change (1 / (2 * α)) * α = 1 / 2
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    field_simp
  · have hzero : (∑ x : V, ∑ y : V,
        if R x y then (if x ∈ I then (1 / (2 * α)) * w x else 0) *
          (if y ∈ I then (1 / (2 * α)) * w y else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hR hx hy
      · exact False.elim (hI x hx y hy hR)
      · ring
      · ring
      · ring
      · rfl
    rw [hzero]; norm_num

theorem continuous_razborov_two_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (I₀ : Finset V) (hI₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, ¬ R x y) (hI₀w : 2 / 5 ≤ ∑ z ∈ I₀, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  let indepSet : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hI₀_mem : I₀ ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₀
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image indepSet (fun S => ∑ z ∈ S, w z) ⟨I₀, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := (Finset.mem_filter.mp hI_mem).2
  have hα_max : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → (∑ z ∈ S, w z) ≤ ∑ z ∈ I, w z := by
    intro S hS
    exact hI_max S (by simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS)
  set α := ∑ z ∈ I, w z
  have hα_ge : 2 / 5 ≤ α := le_trans hI₀w (hα_max I₀ hI₀)
  by_cases hα_half : 1 / 2 ≤ α
  · exact indep_ge_half_sparse R w hw0 I hI hα_half
  push Not at hα_half
  set r := 1 / 2 - α with hr_def
  have hr_pos : 0 < r := by linarith
  have h25αr : 25 * (α * r) ≤ 1 := by
    have hsq : 0 ≤ (α - 2 / 5) * (α - 1 / 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  let degA : Finset V → V → ℝ := fun A v => ∑ x ∈ A, if R v x then w x else 0
  let R1 : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * degA I v)
  let R0 : Finset V := (Finset.univ \ I).filter (fun v => ¬ (α < 2 * degA I v))
  have hR1_sub : R1 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hR0_sub : R0 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hdisj_IR1 : Disjoint I R1 :=
    Finset.disjoint_left.mpr fun x hxI hxR1 => (Finset.mem_sdiff.mp (hR1_sub hxR1)).2 hxI
  have hdisj_IR0 : Disjoint I R0 :=
    Finset.disjoint_left.mpr fun x hxI hxR0 => (Finset.mem_sdiff.mp (hR0_sub hxR0)).2 hxI
  have hdisj_R1R0 : Disjoint R1 R0 :=
    Finset.disjoint_left.mpr fun x hx1 hx0 => (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
  have hunion_R : R1 ∪ R0 = Finset.univ \ I := by
    ext x; simp only [R1, R0, Finset.mem_union, Finset.mem_filter]; tauto
  have hR1_indep : ∀ u ∈ R1, ∀ v ∈ R1, ¬ R u v := by
    intro u hu v hv huv
    have hu' : α < 2 * degA I u := (Finset.mem_filter.mp hu).2
    have hv' : α < 2 * degA I v := (Finset.mem_filter.mp hv).2
    have hsum_le : degA I u + degA I v ≤ α := by
      dsimp only [degA, α]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hux hvx
      · exact False.elim (hTF u x v hux (hSymm v x hvx) huv)
      · linarith [hw0 x]
      · linarith [hw0 x]
      · linarith [hw0 x]
    linarith
  set m1 := ∑ z ∈ R1, w z
  set m0 := ∑ z ∈ R0, w z
  have hm1_le : m1 ≤ α := hα_max R1 hR1_indep
  set r1 := 1 / 2 - m1 with hr1_def
  have hr1_ge : r ≤ r1 := by linarith
  have hr1_pos : 0 < r1 := by linarith
  have hpart : α + m1 + m0 = 1 := by
    have h1 : m1 + m0 = ∑ z ∈ Finset.univ \ I, w z := by
      rw [← Finset.sum_union hdisj_R1R0, hunion_R]
    have h2 : α + ∑ z ∈ Finset.univ \ I, w z = ∑ z : V, w z := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    linarith
  have hm0_eq : m0 = r + r1 := by linarith
  have hm0_pos : 0 < m0 := by linarith
  have hr_le_m0 : r ≤ m0 := by linarith
  have hr1_le_m0 : r1 ≤ m0 := by linarith
  have hmix : ∀ (A B : Finset V), Disjoint A B → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) →
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 →
      (∑ z ∈ A, w z) + c * (∑ z ∈ B, w z) = 1 / 2 →
      2 * c * (∑ v ∈ B, w v * degA A v) +
        c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) ≤ α * r →
      ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
    intro A B hAB hA c hc0 hc1 hsum hcost
    let s : V → ℝ := fun z => if z ∈ A then w z else if z ∈ B then c * w z else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro z; dsimp only [s]; split_ifs
      · exact ⟨hw0 z, le_refl _⟩
      · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
      · exact ⟨le_refl 0, hw0 z⟩
    · have hs_supp : ∑ z : V, s z = ∑ z ∈ A ∪ B, s z := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [Finset.mem_union, not_or] at hz; simp only [s, if_neg hz.1, if_neg hz.2]
      rw [hs_supp, Finset.sum_union hAB]
      have hSA : ∑ z ∈ A, s z = ∑ z ∈ A, w z := Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
      have hSB : ∑ z ∈ B, s z = c * ∑ z ∈ B, w z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
        have hzA : z ∉ A := Finset.disjoint_right.mp hAB hz
        simp only [s, if_neg hzA, if_pos hz]
      rw [hSA, hSB, hsum]
    · have hQ_eq : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
          2 * c * (∑ v ∈ B, w v * degA A v) +
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
        have hsupp_xy : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
            ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if R x y then s x * s y else 0 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
          · intro x hx
            have hx' : x ∉ A ∧ x ∉ B := by simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hx
            refine Finset.sum_eq_zero fun y _ => by simp only [s, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
          · intro x _
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            simp only [Finset.mem_union, not_or] at hy
            simp only [s, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
        rw [hsupp_xy, Finset.sum_union hAB]; simp_rw [Finset.sum_union hAB]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hAA : (∑ x ∈ A, ∑ y ∈ A, if R x y then s x * s y else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
        have hBA : (∑ v ∈ B, ∑ x ∈ A, if R v x then s v * s x else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          dsimp only [degA]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [s, if_neg hvA, if_pos hv, if_pos hx]; split_ifs <;> ring
        have hAB_term : (∑ x ∈ A, ∑ v ∈ B, if R x v then s x * s v else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.sum_comm, ← hBA]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h : R x v
          · rw [if_pos h, if_pos (hSymm x v h), mul_comm]
          · rw [if_neg h, if_neg (fun h' => h (hSymm v x h'))]
        have hBB : (∑ u ∈ B, ∑ v ∈ B, if R u v then s u * s v else 0) =
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have huA : u ∉ A := Finset.disjoint_right.mp hAB hu
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp only [s, if_neg huA, if_pos hu, if_neg hvA, if_pos hv]; split_ifs <;> ring
        rw [hAA, hAB_term, hBA, hBB]; ring
      rw [hQ_eq]; linarith
  let indepR0 : Finset (Finset V) :=
    R0.powerset.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hempty_mem : (∅ : Finset V) ∈ indepR0 := by
    simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image indepR0 (fun S => ∑ z ∈ S, w z) ⟨∅, hempty_mem⟩
  have hJ_sub : J ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y := (Finset.mem_filter.mp hJ_mem).2
  set β := ∑ z ∈ J, w z
  by_cases hrβ : r ≤ β
  · have hβ_pos : 0 < β := by linarith
    have hc0 : 0 ≤ r / β := div_nonneg (le_of_lt hr_pos) (le_of_lt hβ_pos)
    have hc1 : r / β ≤ 1 := (div_le_one hβ_pos).mpr hrβ
    have hdisj_IJ : Disjoint I J := Finset.disjoint_of_subset_right hJ_sub hdisj_IR0
    have hsum_IJ : α + (r / β) * β = 1 / 2 := by
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos; field_simp; linarith
    have hJJ_zero : (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hJ_indep u hu v hv)
    have hIJ_cost : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) +
        (r / β) ^ 2 * (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) ≤ α * r := by
      rw [hJJ_zero, mul_zero, add_zero]
      have hdeg_le : 2 * (∑ v ∈ J, w v * degA I v) ≤ β * α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun v hv => ?_
        have h2d : 2 * degA I v ≤ α := by have := (Finset.mem_filter.mp (hJ_sub hv)).2; linarith
        nlinarith [hw0 v]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have h1 : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) = (r / β) * (2 * (∑ v ∈ J, w v * degA I v)) := by ring
      rw [h1]
      calc (r / β) * (2 * (∑ v ∈ J, w v * degA I v))
          ≤ (r / β) * (β * α) := mul_le_mul_of_nonneg_left hdeg_le hc0
        _ = α * r := by field_simp
    exact hmix I J hdisj_IJ hI (r / β) hc0 hc1 hsum_IJ hIJ_cost
  · push Not at hrβ
    set e1 := ∑ v ∈ R0, w v * degA I v
    set e2 := ∑ v ∈ R0, w v * degA R1 v
    set d0 := ∑ u ∈ R0, ∑ v ∈ R0, if R u v then w u * w v else 0
    have hF1 : e1 + e2 + d0 ≤ m0 * α := by
      have hd0_eq : d0 = ∑ v ∈ R0, w v * degA R0 v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [degA]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
      rw [hd0_eq]; dsimp only [e1, e2, m0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have htot : degA I v + degA R1 v + degA R0 v ≤ α := by
        dsimp only [degA]
        rw [add_assoc, ← Finset.sum_union hdisj_R1R0, hunion_R,
            ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ I), ← Finset.sum_filter]
        refine hα_max (Finset.univ.filter (R v)) fun x hx y hy hxy => ?_
        exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2 hxy
      nlinarith [hw0 v]
    have hF2 : e1 ≤ α * r := by
      have he1_swap : e1 = ∑ x ∈ I, w x * (∑ v ∈ R0.filter (R x), w v) := by
        dsimp only [e1, degA]
        have h1 : (∑ v ∈ R0, w v * ∑ x ∈ I, if R v x then w x else 0) =
            ∑ v ∈ R0, ∑ x ∈ I, if R v x then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
        rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := R0)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : R v x
        · rw [if_pos h, if_pos (hSymm v x h), mul_comm]
        · rw [if_neg h, if_neg (fun h' => h (hSymm x v h'))]
      rw [he1_swap]; dsimp only [α]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      have hNx_mem : R0.filter (R x) ∈ indepR0 := by
        simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩
        exact hTF u x v (hSymm x u hu.2) hv.2 huv
      have hNx_le : (∑ v ∈ R0.filter (R x), w v) ≤ r := le_trans (hJ_max _ hNx_mem) (le_of_lt hrβ)
      exact mul_le_mul_of_nonneg_left hNx_le (hw0 x)
    by_cases hcost1 : 2 * (r / m0) * e1 + (r / m0) ^ 2 * d0 ≤ α * r
    · have hsum1 : α + (r / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix I R0 hdisj_IR0 hI (r / m0) (div_nonneg (le_of_lt hr_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr_le_m0) hsum1 hcost1
    by_cases hcost2 : 2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0 ≤ α * r
    · have hsum2 : m1 + (r1 / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix R1 R0 hdisj_R1R0 hR1_indep (r1 / m0) (div_nonneg (le_of_lt hr1_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr1_le_m0) hsum2 hcost2
    push Not at hcost1 hcost2
    have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos
    have hF3 : α * m0 ^ 2 < 2 * m0 * e1 + r * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost1 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 = r * (2 * m0 * e1 + r * d0) := by field_simp
      rw [hsimp] at hm; nlinarith
    have hF4 : α * r * m0 ^ 2 < 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost2 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 = 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by field_simp
      linarith
    have hcomb :
        (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) +
        r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) +
        (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) +
        (2 * r1 * m0 ^ 2) * (α * r - e1) =
        -(α * m0 ^ 2 * (r1 - r) ^ 2) := by rw [hm0_eq]; ring
    have ht1 : 0 < (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) :=
      mul_pos (mul_pos hr1_pos (add_pos (mul_pos zero_lt_two hr_pos) hr1_pos)) (sub_pos.mpr hF3)
    have ht2 : 0 < r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) :=
      mul_pos hr_pos (sub_pos.mpr hF4)
    have ht3 : 0 ≤ (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr_pos)) (le_of_lt hr1_pos)) (le_of_lt hm0_pos)) (by linarith [hF1])
    have ht4 : 0 ≤ (2 * r1 * m0 ^ 2) * (α * r - e1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr1_pos)) (sq_nonneg m0)) (sub_nonneg.mpr hF2)
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
    have hrhs : -(α * m0 ^ 2 * (r1 - r) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (sq_nonneg m0)) (sq_nonneg (r1 - r)))
    linarith [hcomb, ht1, ht2, ht3, ht4, hrhs]


end
end R27HighAlphaJan2

/- Real-valued extension of merged @bigdegenenergy/#260573 rounding,
 adapted from the Apache-2.0 OMA pentagon-edit proof. -/
namespace ErdosRealHalfRound29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]

end ErdosRealHalfRound29

namespace CircularHalfLargeJan2
open Finset SimpleGraph
theorem large {V:Type} [Fintype V] (G:SimpleGraph V)
 (tf:∀x y z,G.Adj x y→ G.Adj y z→¬G.Adj x z)
 (hn:0< Fintype.card V) (I:Finset V) (ind:∀x∈I,∀y∈I,¬G.Adj x y)
 (big:2*Fintype.card V≤5*I.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℝ:=Fintype.card V
 have np:0< n:=by dsimp only [n];exact_mod_cast hn
 let w:=fun _:V=>(1:ℝ)/n
 have wn (i:V):0≤ w i:=by dsimp only[w];positivity
 have ws:(∑i:V,w i)=1:=by simp only[w,sum_const,card_univ,nsmul_eq_mul];change n*(1/n)=1;field_simp
 have ib:(2:ℝ)/5≤∑i∈I,w i:=by
  simp only[w,sum_const,nsmul_eq_mul];rw[←mul_div_assoc,mul_one]
  rw[le_div_iff₀ np];have c:(2:ℝ)*n≤5*(I.card:ℝ):=by dsimp only [n];exact_mod_cast big
  linarith
 obtain ⟨s,box,mass,cost⟩:=R27HighAlphaJan2.continuous_razborov_two_fifths G.Adj (fun _ _ h=> h.symm) tf w wn ws I ind ib
 let x:=fun i=> n*s i
 have b (i):0≤ x i ∧ x i≤1:=by
  have t: s i*n≤1:=(le_div_iff₀ np).mp (box i).2
  exact ⟨mul_nonneg np.le (box i).1,by simpa[x,mul_comm] using t⟩
 have size:(∑i:V,x i)=n/2:=by simp only[x,←mul_sum,mass];ring
 have tr (i j:V):(if G.Adj i j then x i*x j else 0) =n^2*(if G.Adj i j then s i*s j else 0):=by
  by_cases e:G.Adj i j <;> simp[e,x] <;> ring
 have calc':(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)=n^2*(∑i:V,∑j:V,if G.Adj i j then s i*s j else 0):=by simp_rw[tr,←mul_sum]
 have pay:(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)≤2*(n^2/50):=by
  rw[calc'];nlinarith only[mul_le_mul_of_nonneg_left cost (sq_nonneg n)]
 obtain ⟨T,ts,tc⟩:=ErdosRealHalfRound29.round_to G x (n^2/50) (by positivity) b size.ge pay
 refine ⟨T,ts,?_⟩;have c:(50:ℝ)*(G.induce (T:Set V)).edgeSet.ncard≤ n^2:=by linarith
 dsimp only [n] at c
 exact_mod_cast c
end CircularHalfLargeJan2

namespace CircularHalfActualJan2
open Finset SimpleGraph CircularHalfOrderJan2 CircularHalfCountJan2
variable {n : ℕ} [NeZero n]
private lemma iadd (r j : ℕ) : (ix (r+j) : Fin n) = ix r + ix j := by
  apply Fin.ext
  exact Nat.add_mod r j n
private lemma dmod (H : OrderData n) (r : ℕ) : H.d r = H.d (r%n) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < n
    · rw [Nat.mod_eq_of_lt small]
    · have hp := NeZero.pos n
      have e : r = n + (r-n) := by omega
      have m : r%n = (r-n)%n := calc
        r%n = (n+(r-n))%n := congrArg (·%n) e
        _ = (r-n)%n := by rw [Nat.add_comm n _,Nat.add_mod_right]
      calc
        H.d r = H.d (n+(r-n)) := congrArg H.d e
        _ = H.d (r-n) := H.periodic _
        _ = H.d ((r-n)%n) := ih _ (by omega)
        _ = H.d (r%n) := congrArg H.d m.symm

theorem ordered {V : Type} [Fintype V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (H : OrderData (Fintype.card V))
    (v : Fin (Fintype.card V) ≃ V)
    (safe : ∀ i j, G.Adj (v i) (v j) → H.t < H.dist i j) :
    ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  have adjzone (i j) (e : G.Adj (v i) (v j)) : zone H i j := ⟨safe _ _ e,safe _ _ e.symm⟩
  have dis (i a b) (ha : zone H i a) (hb : zone H i b) : ¬G.Adj (v a) (v b) := by
    intro e
    rcases zone_short H i a b ha hb with x|x
    · exact (not_lt_of_ge x) (safe _ _ e)
    · exact (not_lt_of_ge x) (safe _ _ e.symm)
  by_cases cap : ∀ i, 5*(opp H i).card ≤ 2*Fintype.card V
  · apply CircularHalfGraphJan2.actual G (fun k => v (ix k)) H.d (NeZero.pos _) H.periodic H.slowly (dense H cap)
    · intro r j _ hj e
      have dj := H.d_lt r
      have eq : ((ix (r+j) : Fin (Fintype.card V)) - ix r).val = j := by
        rw [iadd,add_sub_cancel_left];exact Nat.mod_eq_of_lt (by omega)
      have hd : ((ix (r+j) : Fin (Fintype.card V)) - ix r).val ≤ H.d (ix r : Fin (Fintype.card V)).val := by
        rw [eq];change j ≤ H.d (r%(Fintype.card V));rwa [←dmod]
      exact (not_lt_of_ge ((H.dist_d _ _).mp hd)) (safe _ _ e)
    · intro r x y hx hy eq
      have ee := v.injective eq
      rw [iadd,iadd,add_left_cancel_iff] at ee
      have zz := congrArg Fin.val ee
      simpa only [ix,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using zz
  · obtain ⟨i,hi⟩ := not_forall.mp cap
    let I := (opp H i).map v.toEmbedding
    apply CircularHalfLargeJan2.large G _ (NeZero.pos _) I _ _
    · intro x y z xy yz xz
      rcases v.surjective x with ⟨a,rfl⟩
      rcases v.surjective y with ⟨b,rfl⟩
      rcases v.surjective z with ⟨c,rfl⟩
      exact dis b a c (adjzone _ _ xy.symm) (adjzone _ _ yz) xz
    · intro x hx y hy
      obtain ⟨a,ma,rfl⟩ := mem_map.mp hx
      obtain ⟨b,mb,rfl⟩ := mem_map.mp hy
      exact dis i a b (mem_filter.mp ma).2 (mem_filter.mp mb).2
    · have t := (lt_of_not_ge hi).le
      simpa only [I,card_map] using t

private def distance (t x y : ℕ) := if x≤y then y-x else 3*t+y-x

theorem placed {V : Type} [Fintype V] [NeZero (Fintype.card V)] (G : SimpleGraph V)
    (t : ℕ) (ht : 0<t) (p : V → ℕ) (inj : Function.Injective p)
    (bound : ∀ v, p v < 3*t) (safe : ∀ x y, G.Adj x y → t < distance t (p x) (p y)) :
    ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  letI : LinearOrder V := LinearOrder.lift' p inj
  let v := Fintype.orderIsoFinOfCardEq V rfl
  let H : OrderData (Fintype.card V) := ⟨t,ht,fun j=>p (v j),fun j=>bound (v j),fun _ _ h=>v.strictMono h⟩
  apply ordered G H v.toEquiv
  intro i j e
  have h := safe (v i) (v j) e
  change t < (if i≤j then p (v j)-p (v i) else 3*t+p (v j)-p (v i))
  have ee : i≤j ↔ p (v i)≤p (v j) := H.inc.le_iff_le.symm
  simpa only [distance,←ee] using h
end CircularHalfActualJan2

namespace CircularHalfBlowJan2
private def pos (W a x : ℕ) := (3*W)*a+x
private def delta (t x y : ℕ) := if x≤y then y-x else 3*t+y-x

lemma lexlt (W a b x y : ℕ) (ab : a < b) (hx : x < W) : pos W a x < pos W b y := by
  have h := Nat.mul_le_mul_left (3*W) (Nat.succ_le_of_lt ab)
  rw [Nat.mul_succ] at h
  unfold pos
  omega

lemma inj {W a b x y : ℕ} (hx : x<W) (hy : y<W) (e : pos W a x = pos W b y) : a=b ∧ x=y := by
  rcases lt_trichotomy a b with h|h|h
  · have := lexlt W a b x y h hx;omega
  · subst b;exact ⟨rfl,Nat.add_left_cancel e⟩
  · have := lexlt W b a y x h hy;omega

lemma bound {i W a x : ℕ} (hp : a < 3*i-1) (hx : x<W) : pos W a x < 3*((3*i-1)*W) := by
  have h := lexlt W a (3*i-1) x 0 hp hx
  unfold pos at h ⊢
  nlinarith only [h]

private lemma shifted (i W a b x y : ℕ) (hi : 0 < i) (h : a+i ≤ b) (hx : x<W) :
    (3*i-1)*W+pos W a x < pos W b y := by
  have m := Nat.mul_le_mul_left (3*W) h
  have f : (3*i-1)*W+W=(3*i)*W := by
    rw [←Nat.succ_mul];congr 1;omega
  unfold pos
  nlinarith only [m,f,hx]

theorem separated {i W a b x y : ℕ} (hi : 0 < i) (ha : a<3*i-1) (hb : b<3*i-1)
    (hx : x<W) (hy : y<W) (e : i≤(b+(3*i-1)-a)%(3*i-1)) :
    (3*i-1)*W < delta ((3*i-1)*W) (pos W a x) (pos W b y) := by
  rcases le_or_gt a b with h|h
  · have eq : b+(3*i-1)-a=(b-a)+(3*i-1) := by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at e
    have hh := shifted i W a b x y hi (by omega) hx
    have p := lexlt W a b x y (by omega) hx
    rw [delta,if_pos p.le]
    omega
  · have ub : b+(3*i-1)-a < 3*i-1 := by omega
    rw [Nat.mod_eq_of_lt ub] at e
    have hh := shifted i W a (b+(3*i-1)) x y hi (by omega) hx
    have p := lexlt W b a y x h hy
    rw [delta,if_neg (not_le_of_gt p)]
    have eq : 3*((3*i-1)*W)+pos W b y=pos W (b+(3*i-1)) y := by unfold pos;ring
    omega
end CircularHalfBlowJan2

namespace CircularHalfAndrasfaiJan2
open Finset SimpleGraph CircularHalfActualJan2 CircularHalfBlowJan2 VegaRankJan2

/-- All Andrásfai-homomorphic finite graphs, including unequal, empty, odd, and incomplete fibres.
This is Bedenknecht–Mota–Reiher–Schacht's theorem, with a discrete minimum-prefix proof. -/
theorem finite {V : Type} [Fintype V] (G : SimpleGraph V) (i : ℕ) (hi : 0 < i)
    (c : V → Core i) (hom : ∀ a b, G.Adj a b → circ i (c a) (c b)) :
    ∃ T : Finset V,T.card = Fintype.card V/2 ∧
        50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  by_cases z : Fintype.card V=0
  · refine ⟨∅,by simp[z],?_⟩
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp z
    have e : G.induce ((∅ : Finset V) : Set V) = ⊥ := Subsingleton.elim _ _
    rw [e, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero]
    exact Nat.zero_le _
  letI : NeZero (Fintype.card V) := ⟨z⟩
  let W := Fintype.card V+1
  let lab := Fintype.equivFin V
  have sm (v : V) : (lab v).val<W := by have := (lab v).isLt;unfold W;omega
  let p := fun v : V => pos W (c v).val (lab v).val
  apply placed G ((3*i-1)*W) (Nat.mul_pos (by omega) (by unfold W;omega)) p
  · intro x y he
    have e := (CircularHalfBlowJan2.inj (sm x) (sm y) he).2
    exact lab.injective (Fin.ext e)
  · intro v
    exact CircularHalfBlowJan2.bound (c v).isLt (sm v)
  · intro a b h
    exact separated hi (c a).isLt (c b).isLt (sm a) (sm b) (hom a b h).1
end CircularHalfAndrasfaiJan2

namespace VegaTailLiteActualJan2
open Finset SimpleGraph VegaTailLiteBasisJan2 VegaRankJan2 VegaTailLiteOrderJan2
open scoped Classical
/-- The extension tables cover 221 outer-support patterns, including deletion of any consecutive ring
pair or deletion of a ring site and the apex nonadjacent to it. All core/retained outer fibres are arbitrary. -/
theorem graph {A:Type} [Fintype A] (G:SimpleGraph A)(i:ℕ)(hi:0 < i)(f:A → Core i ⊕ Fin 8)
    (hm:∀v u,G.Adj v u→adjV i (f v) (f u)) (k:Fin 12)
    (used:∀v p, f v=Sum.inr p→active k p=true) :
  ∃T:Finset A,T.card=Fintype.card A/2 ∧ 50*(G.induce (T:Set A)).edgeSet.ncard≤(Fintype.card A)^2:=by
  classical
  let W:=9*i+3
  have Wp:0<W:=by unfold W;omega
  let h:=fun v:A=>liftClk (shade i) (whenAt i) (f v)
  let lab:=fun v=>times k W (h v)
  let S:=univ.image (fun v=>(lab v).2)
  have inc (v:A): (lab v).2∈S:=mem_image_of_mem _ (mem_univ v)
  have va (v:A):valid k W (h v):=by
    rcases eq: f v with p|p
    · change valid k W (liftClk (shade i) (whenAt i) (f v));rw [eq]
      change whenAt i p<W
      have b:=p.isLt
      unfold whenAt W;split_ifs <;> omega
    · change valid k W (liftClk (shade i) (whenAt i) (f v));rw [eq];exact used v p eq
  let g:=fun v=>packed S (lab v) (fun _=>inc v)
  apply CircularHalfAndrasfaiJan2.finite G (S.card+1) (by omega) g
  intro v u ed
  have orig:edge (h v) (h u):=VegaTailLiteBasisJan2.hom i hi _ _ (hm v u ed)
  have mapped:=VegaTailLiteOrderJan2.map k W (h v) (h u) (va v) (va u) Wp orig
  exact compress S (lab v) (lab u) _ _ mapped
end VegaTailLiteActualJan2

open Finset SimpleGraph VegaTailLiteBasisJan2 VegaTailLiteOrderJan2 VegaRankJan2
private def residual (both : Bool) : Prop :=
 ∀ (A : Type) [Fintype A] (G : SimpleGraph A) (i : ℕ), 2 ≤ i →
 ∀ f : A → (Core i ⊕ Fin 8), (∀ v u, G.Adj v u → adjV i (f v) (f u)) →
 (¬ ∃ k : Fin 12, ∀ v p, f v=Sum.inr p → active k p=true) →
 ((∃v, f v=Sum.inr (6 : Fin 8)) ∧ ∃v, f v=Sum.inr (7 : Fin 8)) = (both=true) →
 ∃T:Set A, 2*T.ncard+1 ≥ Fintype.card A ∧ 50*(G.induce T).edgeSet.ncard≤(Fintype.card A)^2
/-- The nonfolding supports with both apices occupied. -/
def H1 : Prop := residual true
/-- The other nonfolding supports; these omit at least one apex. -/
def H2 : Prop := residual false

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2.H2 := by
  classical
  intro two less A inst G i hi rep
  obtain ⟨f,hom⟩:=rep
  have hm:∀v u,G.Adj v u→adjV i (f v) (f u):=fun v u e=>by
    have g:=hom v u e
    cases hv:f v <;> cases hu:f u <;> simpa only [hv,hu,adjV] using g
  by_cases ok : ∃ k : Fin 12, ∀v p, f v=Sum.inr p → active k p=true
  · obtain ⟨k,used⟩:=ok
    obtain ⟨T,ts,tr⟩:=VegaTailLiteActualJan2.graph G i (by omega) f hm k used
    refine ⟨T,?_,tr⟩
    rw[Set.ncard_coe_finset,ts];omega
  · by_cases apex:(∃v, f v=Sum.inr (6:Fin 8)) ∧ ∃v, f v=Sum.inr (7:Fin 8)
    · exact two A G i hi f hm ok (propext ⟨fun _ => rfl, fun _ => apex⟩)
    · exact less A G i hi f hm ok (propext ⟨fun h => False.elim (apex h), fun h => by cases h⟩)
end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R3
