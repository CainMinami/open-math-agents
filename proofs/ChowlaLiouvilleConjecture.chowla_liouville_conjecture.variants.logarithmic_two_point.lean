import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
section
namespace EDP.M02a
open scoped BigOperators
open Finset Real
open _root_.Nat hiding log log_pow log_pos div_pos zero_le
open Complex (reCLM)
namespace H
noncomputable section
private abbrev R:=ℝ
private abbrev P:=Primes
private abbrev I (a b:ℕ):=(Ioc a b).filter Nat.Prime
private abbrev G:=@mul_le_mul_of_nonneg_right
private abbrev mL:=@mul_le_mul_of_nonneg_left
private abbrev D:=@div_le_div_of_nonneg_right
private abbrev K:=@sum_le_sum
private abbrev W:=@sum_le_sum_of_subset_of_nonneg
private abbrev Z:=@cast_nonneg
private abbrev E:=@mem_filter
private abbrev J:=@mem_Ioc
private abbrev dL:=@div_le_iff₀
private abbrev V:=@Summable.of_nonneg_of_le
private abbrev lS:=@log_le_sub_one_of_pos
private abbrev oL:=@one_sub_inv_le_log_of_pos
private abbrev d_:=@div_le_div_of_nonneg_left
private abbrev L:=@log_nonneg
private abbrev lL:=@log_le_log
private abbrev T:=@Chebyshev.theta_le_log4_mul_x
private abbrev Y:=@sum_filter
private abbrev B:=@abs_le
private abbrev aR:=@Complex.abs_re_le_norm
section
variable {q:Prop}
private lemma O (h:q:=by omega):q:=h
private lemma C (h:q:=by linarith):q:=h
private lemma Q (h:q:=by positivity):q:=h
private lemma n_ (h:q:=by norm_num):q:=h
end
private lemma mc {m n:ℕ}(h:m<=n:=by omega):(m:R)<=n:=cast_le.2 h
private lemma c1 (n:ℕ)(h:1<=n:=by omega):(1:R)<=n:=by exact_mod_cast h
private lemma c2 (n:ℕ)(h:2<=n:=by omega):(2:R)<=n:=by exact_mod_cast h
private lemma np (n:ℕ)(h:0<n:=by omega):(0:R)<n:=cast_pos.2 h
private lemma lP (n:ℕ)(h:1<n:=by omega):0<log n:=log_pos (by exact_mod_cast h)
private lemma l3 (n:ℕ)(h:3<=n:=by omega):1<=log n:=(le_log_iff_exp_le (np n)).2 ((by linarith[exp_one_lt_d9]:exp 1<=3).trans (by exact_mod_cast h))
private lemma lg (n:ℕ)(h:1<=n:=by omega):1/((n:R)+1)<=log ((n:R)+1)-log n/\log ((n:R)+1)-log n<=1/(n:R):=by have p:=np n;rw[<-log_div C p.ne'];exact ⟨(oL Q).trans_eq' (by field_simp;ring),(lS Q).trans_eq (by field_simp;ring)⟩
private lemma l2:(1:R)/2<=log 2/\log 2<=1:=by have h:=lg 1;norm_num at h;exact h
private lemma l4:log 4=2*log 2:=by rw[show (4:R)=2^2 by norm_num,log_pow];ring
end
end H
open H
lemma sum_inv_Icc_ge_log {a b:ℕ}(ha:1<=a)(hab:a<=b):log (((b:ℝ)+1)/a)<=∑ n∈Icc a b,(1:ℝ)/n:=by
 have p:=(np a).ne';induction b,hab using le_induction with|base=>rw[Icc_self,sum_singleton,log_div Q p];exact (lg a ha).2|succ m _ ih=>rw[sum_Icc_succ_top O,log_div Q p];rw[<-cast_succ,log_div Q p] at ih;linarith[(lg (m+1) O).2]
lemma sum_inv_Ioc_le_log {a b:ℕ}(ha:1<=a)(hab:a<=b):∑ n∈Ioc a b,(1:ℝ)/n<=log ((b:ℝ)/a):=by
 have p:=(np a).ne';induction b,hab using le_induction with|base=>simp[div_self p]|succ m hm ih=>rw[sum_Ioc_succ_top hm,log_div Q p,cast_succ];rw[log_div (np m O).ne' p] at ih;linarith[(lg m O).1]
lemma sum_inv_Icc_le_log {a b:ℕ}(ha:1<=a)(hab:a<=b):∑ n∈Icc a b,(1:ℝ)/n<=log ((b:ℝ)/a)+(1:ℝ)/a:=by
 rw[show Icc a b=insert a (Ioc a b) by ext;simp;omega,sum_insert (by simp)];linarith[sum_inv_Ioc_le_log ha hab]
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
lemma mem_primesUpTo {N p:ℕ}:p∈primesUpTo N↔p<=N/\p.Prime:=by simp[primesUpTo];exact λh _=>h.one_le
private abbrev U:=primesUpTo
private abbrev M:=@mem_primesUpTo
private lemma th (n:ℕ):∑ p∈U n,log p=Chebyshev.theta n:=by rw[Chebyshev.theta,floor_natCast];rfl
theorem mertens_first_abs_le (N:ℕ)(hN:1<=N):|∑ p∈primesUpTo N,log p/p-log N|<=10:=by
 have sL2:∑ p∈U N,log p/((p:R)*(p-1))<=2-(log N+2)/N:=by
  induction N,hN using le_induction with|base=>simp[U,primesUpTo,Y]|succ m hm ih=>
   rw[U,primesUpTo,Y,sum_Icc_succ_top O,<-Y];dsimp[U,primesUpTo] at ih;set x:=(m:R);have:=c1 m hm
   have:(x+1)*(log (x+1)-log x)<=2:=(mL (lg m hm).2 C).trans (by rw[mul_one_div,dL C];linarith)
   have h2:log (x+1)/((x+1)*x)<=(log x+2)/x-(log (x+1)+2)/(x+1):=by rw[div_sub_div _ _ C C,mul_comm x (x+1)];exact D (by nlinarith) Q
   push_cast;split_ifs;rw[add_sub_cancel_right];linarith;linarith[div_nonneg (L (C:1<=x+1)) (Q:0<=(x+1)*x)]
 have:=np N;let F:=N.factorial;let v p:=padicValNat p F
 have c:log (F:R)=∑ p∈U N,(v p:R)*log p:=by
  have pf:(N !).primeFactors=U N:=by ext p;by_cases h:p.Prime;simp[mem_primeFactors,M,h,h.dvd_factorial,factorial_ne_zero];simp[mem_primeFactors,M,h]
  conv_lhs=>dsimp[F];rw[prod_primeFactors_pow_factorization (factorial_ne_zero N),pf]
  rw[cast_prod,log_prod λp q=>cast_ne_zero.2 (pow_ne_zero _ (M.1 q).2.ne_zero)]
  exact sum_congr rfl λp q=>by rw[cast_pow,log_pow,factorization_def (N !) (M.1 q).2]
 refine B.2 ⟨?_,?_⟩
 . have:=Stirling.le_log_factorial_stirling (O:N≠0);have l0:=L (c1 N hN)
   have h2:=c.trans_le (K (s:=U N) (g:=λp:ℕ=>(N:R)*(log p/p+log p/((p:R)*(p-1)))) λp q=>by
     have h:=(M.1 q).2;have:Fact p.Prime:=⟨h⟩;have:=c2 p h.two_le
     have:((p-1:ℕ):R)*(v p:R)<=N:=by exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (O:N≠0)).le
     rw[cast_sub h.one_le,cast_one] at this;exact (G ((le_div_iff₀ C).2 (by linarith):(v p:R)<=(N:R)/(p-1)) (L C)).trans_eq (by field_simp[(C:(p:R)≠0),(C:(p:R)-1≠0)];ring))
   rw[<-mul_sum,sum_add_distrib] at h2;nlinarith[L (by linarith[pi_gt_three]:(1:R)<=2*π),div_nonneg (by linarith:0<=log N+2) (Z N)]
 . have h2:=(K (s:=U N) (f:=λp:ℕ=>(N:R)*(log p/p)-log p) λp q=>by
     have h:=(M.1 q).2;have:Fact p.Prime:=⟨h⟩
     have hv:N/p<=v p:=by dsimp[v,F];rw[<-padicValNat_mul_div_factorial,padicValNat_factorial_mul];exact Nat.le_add_left ..
     exact (G ((by rw[sub_le_iff_le_add,dL (np p h.pos),mul_comm];exact_mod_cast (lt_mul_div_succ N h.pos).le:(N:R)/p-1<=(N/p:ℕ)).trans (cast_le.2 hv)) (L (c1 p h.one_le))).trans_eq' (by ring)).trans_eq c.symm
   rw[sum_sub_distrib,<-mul_sum] at h2;have:=(lL (np F (factorial_pos N)) ((cast_le.2 (factorial_le_pow N)).trans_eq (cast_pow N N))).trans_eq (log_pow ..)
   nlinarith[th N▸T (Z N),G (by linarith[l4,l2.2]:log 4<=2) (Z N)]
theorem mertens_second_Ioc {P Q:ℕ}(hP:2<=P)(hPQ:P<=Q):|∑ p∈(Ioc P Q).filter Nat.Prime,(1:ℝ)/p-log (log Q/log P)|<=25/log P:=by
 let M (n:ℕ):R:=∑ k∈Icc 1 n,if k.Prime then log k/k else 0;let r (n:ℕ):=M n-log n
 let A (q:ℕ):=(∑ p∈I P q,(1:R)/p)-(log (log q)-log (log P))-(r q/log q-r P/log P)
 have hR (k:ℕ)(h:1<=k):|r k|<=10:=by simpa[r,M,primesUpTo,Y] using mertens_first_abs_le k h
 have hi:|A Q|<=11*(1/log P-1/log Q):=by
  induction Q,hPQ using le_induction with|base=>simp[A,I]|succ m hm ih=>
   dsimp[A] at ih ⊢;set l0:=log m;set l1:=log ((m+1:ℕ):R);have a:0<l0:=lP m O;have b:0<l1:=lP (m+1) O;set d:=1/l0-1/l1;set x:=l1/l0;let u:=l0*d-(log l1-log l0)
   have d0:=sub_nonneg.2 (d_ zero_le_one a (lL (np m O) (mc (le_succ m))));have x0:=div_pos b a
   have ⟨e1,e2⟩:l0*d=1-x⁻¹/\(x-1)-(1-x⁻¹)=(l1-l0)*d:=by dsimp[x,d];constructor<;>field_simp[a.ne',b.ne']
   have:l1-l0<=1:=by dsimp[l0,l1];rw[cast_succ];exact (lg m O).2.trans ((div_le_one (np m O)).2 (c1 m O))
   have hu:|u|<=d:=by dsimp[u];rw[e1,<-log_div b.ne' a.ne'];exact B.2 ⟨by nlinarith[lS x0],by linarith[oL x0]⟩
   have hr:|r m*d|<=10*d:=by rw[abs_mul,abs_of_nonneg d0];exact G (hR m O) d0
   have:r (m+1)/l1-r m/l0+l0*d+r m*d=if (m+1).Prime then (1:R)/(m+1:ℕ) else 0:=by dsimp[r,d,M];rw[sum_Icc_succ_top O];dsimp[l0,l1] at a b ⊢;split_ifs<;>field_simp[a.ne',b.ne']<;>ring
   rw[I,Y,sum_Ioc_succ_top hm,<-Y];rw[B] at ih hu hr ⊢;dsimp[u] at hu;have:1/log P-1/l1=1/log P-1/l0+d:=by dsimp[d];ring
   constructor<;>linarith
 have p0:=lP P O;have q0:=lP Q O;rw[log_div q0.ne' p0.ne'];dsimp[A] at hi
 have k (n:ℕ)(h:2<=n):|r n/log n|<=10/log n:=by have p:=lP n O;rw[abs_div,abs_of_pos p];exact D (hR n O) p.le
 have hQ:=k Q O;have hP:=k P O;have:=inv_pos.2 p0;have:=inv_pos.2 q0;rw[B] at hi hQ hP ⊢;simp only[div_eq_mul_inv] at *;constructor<;>linarith
theorem mertens_second_le {N:ℕ}(hN:3<=N):|∑ p∈primesUpTo N,(1:ℝ)/p-log (log N)|<=55:=by
 rw[primesUpTo,show Icc 1 N=insert 1 (insert 2 (Ioc 2 N)) by ext;simp;omega,filter_insert,filter_insert,if_neg not_prime_one,if_pos prime_two,sum_insert (by simp)]
 have i:=mertens_second_Ioc (P:=2) (Q:=N) le_rfl O;have a:0<log 2:=by linarith[l2.1]
 have b:|log (log 2)|<=1:=B.2 ⟨by linarith[oL a,(inv_le_comm₀ a two_pos).2 (by linarith[l2.1])],by linarith[lS a,l2.2]⟩
 have:25/log 2<=50:=(d_ n_ n_ l2.1).trans n_;rw[cast_ofNat,log_div (lP N).ne' a.ne'] at i;rw[B] at i b ⊢;norm_num at *;constructor<;>linarith
lemma prime_count_Ioc_le {P Q:ℕ}(hP:2<=P):(((Ioc P Q).filter Nat.Prime).card:ℝ)<=2*Q/log P:=by
 rw[le_div_iff₀ (lP P)];linarith[(K (s:=I P Q) (f:=λ_=>log P) λp q=>lL (np P) (mc (J.1 (E.1 q).1).1.le)).trans_eq' (by rw[sum_const,nsmul_eq_mul]),th Q▸W (s:=I P Q) (f:=λp:ℕ=>log p) (λp q=>M.2 ⟨(J.1 (E.1 q).1).2,(E.1 q).2⟩) λp q _=>L (c1 p (M.1 q).2.one_le),T (Z Q),G (by linarith[l4,l2.2]:log 4<=2) (Z Q)]
lemma sum_prime_Ioc_four_ge {X:ℕ}(hX:10^8<=X):(1:ℝ)/(10*log X)<=∑ p∈(Ioc (X/4) X).filter Nat.Prime,(1:ℝ)/p:=by
 have a:=np X;have b:=lP X;let s:=√(X:R);let y:=I (X/4) X
 have h1:(10000:R)<=s:=(le_sqrt n_ a.le).2 (by exact_mod_cast hX);have h2:(100:R)<=√s:=(le_sqrt n_ Q).2 C
 have l:log (X:R)<=4*√s:=by rw[show log (X:R)=4*log (√s) by rw[log_sqrt Q,log_sqrt a.le];ring];linarith[lS (C:0<√s)]
 have g:(X:R)/10<=Chebyshev.theta X-Chebyshev.theta (X/4:ℕ):=by
  have:100*√s<=s:=by nlinarith[mul_self_sqrt (Q:0<=s)]
  have:2*s*log X+log ((X:R)+1)<=(X:R)/10:=by nlinarith[mul_self_sqrt a.le,(Q:0<=s),(Q:0<=√s),(lg X O).2,(div_le_one a).2 (c1 X O)]
  nlinarith[Chebyshev.theta_ge X,T (Z (X/4)),(by simpa using cast_div_le (α:=R) (m:=X) (n:=4):((X/4:ℕ):R)<=(X:R)/4),l2.1,l4]
 have:=sum_sdiff (f:=λp:ℕ=>log p) (λp q=>M.2 ⟨(M.1 q).1.trans (div_le_self X 4),(M.1 q).2⟩:U (X/4)⊆U X)
 rw[show U X\U (X/4)=y by ext p;simp only[y,I,mem_sdiff,M,E,J];by_cases h:p.Prime<;>simp[h];omega,th,th] at this
 have:=(K (s:=y) (f:=λp:ℕ=>log p) (g:=λp:ℕ=>(X:R)*log X*(1/p)) λp q=>by have h:=(J.1 (E.1 q).1).2;have p0:=np p (E.1 q).2.pos;rw[mul_one_div,le_div_iff₀ p0];nlinarith[lL p0 (mc h),mc h]).trans_eq (mul_sum ..).symm
 rw[dL Q];nlinarith
lemma sum_prime_tail_rpow_le {X:ℕ}(hX:3<=X)(S:Finset ℕ)(hS:∀p∈S,p.Prime/\X<p):∑ p∈S,((p:ℝ)^(1+1/log X))⁻¹<=100:=by
 have lX:=l3 X;let c j:=I (X^j) (X^(j+1));let g (p:ℕ):R:=((p:R)^(1+1/log X))⁻¹;let H:=exp (-1:R);let k:=S.sup id;let f p:=Nat.log X (p-1)
 have sh {j:ℕ}(hj:1<=j):∑ p∈c j,g p<=26*H^j:=by
  have hm:=(B.1 (mertens_second_Ioc ((O:2<=X).trans (le_self_pow (O:j≠0) X)) (Nat.pow_le_pow_right O (le_succ j)))).2
  rw[cast_pow,cast_pow,log_pow,log_pow,mul_div_mul_right _ _ (C:log X≠0)] at hm
  have:log (((j+1:ℕ):R)/j)<=1:=(lS Q).trans (by rw[sub_le_iff_le_add,dL (np j O)];push_cast;linarith[c1 j hj])
  have:1<=(j:R)*log X:=(by nlinarith[c1 j hj]);have:25/((j:R)*log X)<=25:=(dL C).2 C
  rw[mul_comm];refine ((K (s:=c j) (g:=λp:ℕ=>H^j*(1/p)) λp hp=>by
    have hg:=(J.1 (E.1 hp).1).1;have p0:=np p (E.1 hp).2.pos
    dsimp[g,H];rw[rpow_add p0,rpow_one,mul_inv,mul_comm,rpow_def_of_pos p0,<-exp_neg,one_div (p:R),<-exp_nat_mul]
    refine G (exp_le_exp.2 ?_) Q
    rw[mul_one_div,mul_neg_one,neg_le_neg_iff,le_div_iff₀ C,<-log_pow,<-cast_pow];exact lL (np (X^j) (pow_pos O j)) (mc hg.le)).trans_eq (mul_sum ..).symm).trans (mL (by dsimp[c,I];linarith) Q)
 have he:H<=1/2:=by dsimp[H];rw[exp_neg,inv_le_comm₀ (exp_pos 1) n_];linarith[add_one_le_exp (1:R)]
 have hk (n:ℕ):∑ j∈Ioc 0 n,H^j<=1-H^n:=by induction n with|zero=>simp|succ m ih=>rw[sum_Ioc_succ_top zero_le,pow_succ];nlinarith[(Q:0<=H^m)]
 rw[<-sum_fiberwise_of_maps_to (t:=Ioc 0 k) (g:=f) (λp hp=>by have:=(hS p hp).2;exact J.2 ⟨Nat.log_pos O O,(log_le_self X (p-1)).trans (by have:p<=k:=le_sup (f:=id) hp;omega)⟩) g]
 refine (K λj q=>(W (t:=c j) (λp hp=>by rcases E.1 hp with ⟨ps,rfl⟩;have:=(hS p ps).2;dsimp[f];exact E.2 ⟨J.2 ⟨by have:=pow_log_le_self X (O:p-1≠0);omega,by have:p-1<X^(Nat.log X (p-1)+1):=lt_pow_succ_log_self (O:1<X) (p-1);omega⟩,(hS p ps).1⟩) λ_ _ _=>Q).trans (sh (J.1 q).1)).trans ?_
 rw[<-mul_sum];nlinarith[hk k,(Q:(0:R)<=H^k)]
noncomputable def pretDistSq (f g : ℕ → ℂ) (X : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo X, (1 - (f p * star (g p)).re) / (p : ℝ)
lemma one_sub_re_mul_star_nonneg {a b:ℂ}(ha:‖a‖<=1)(hb:‖b‖<=1):0<=1-(a*star b).re:=by have:=Complex.re_le_norm (a*star b);rw[norm_mul,norm_star] at this;nlinarith[norm_nonneg a,norm_nonneg b]
lemma pretDistSq_nonneg {f g : ℕ → ℂ} {X : ℕ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) : 0 ≤ pretDistSq f g X :=
 sum_nonneg fun p hp => div_nonneg (one_sub_re_mul_star_nonneg (hf p (mem_primesUpTo.mp hp).2) (hg p (mem_primesUpTo.mp hp).2)) (Nat.cast_nonneg p)
lemma pretDistSq_symm (f g : ℕ → ℂ) (X : ℕ) : pretDistSq f g X = pretDistSq g f X :=
 sum_congr rfl fun p _ => by congr 2; rw [<- Complex.conj_re, <- Complex.star_def, star_mul, star_star]
lemma norm_neg_log_one_sub_sub_le {z:ℂ}(hz:‖z‖<=1/2):‖-Complex.log (1-z)-z‖<=‖z‖^2:=by
 have ht:HasSum (λn:ℕ=>z^(n+2)/((n+2:ℕ):ℂ)) (-Complex.log (1-z)-z):=by simpa[sum_range_succ,add_comm,add_left_comm] using (hasSum_nat_add_iff' 2).2 (Complex.hasSum_taylorSeries_neg_log (hz.trans_lt n_))
 have hr:=(summable_geometric_of_lt_one (r:=1/2) n_ n_).mul_left (‖z‖^2/2)
 have hle (n:ℕ):‖z^(n+2)/((n+2:ℕ):ℂ)‖<=(‖z‖^2/2)*(1/2:R)^n:=by rw[norm_div,norm_pow,pow_add,Complex.norm_natCast];have:=d_ (Q:0<=‖z‖^n*‖z‖^2) n_ (c2 (n+2) O);linarith[G (pow_le_pow_left₀ Q hz n) (sq_nonneg ‖z‖)]
 have hn:=V (λ_=>Q) hle hr;exact (ht.tsum_eq▸norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hle hr).trans_eq (by rw[tsum_mul_left,tsum_geometric_of_lt_one n_ n_];ring))
lemma summable_prime_inv_sq:Summable (λp:Nat.Primes=>((p:ℝ)^2)⁻¹):=(Real.summable_nat_pow_inv.2 n_).comp_injective Subtype.val_injective
lemma tsum_prime_inv_sq_le:∑' p:Nat.Primes,((p:ℝ)^2)⁻¹<=1:=by
 let f (n:ℕ):R:=(((n+2:ℕ):R)^2)⁻¹;have h:HasSum f (π^2/6-1):=by simpa[f,sum_range_succ,one_div] using (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
 exact (tsum_congr λp:P=>show ((p:R)^2)⁻¹=f ((p:ℕ)-2) by dsimp[f];congr 2;exact_mod_cast (by have:=p.2.two_le;omega:(p:ℕ)=(p:ℕ)-2+2)).trans_le ((tsum_comp_le_tsum_of_inj h.summable (λ_=>Q) (i:=λp:P=>(p:ℕ)-2) λa b h=>Subtype.ext (by dsimp at h;have:=a.2.two_le;have:=b.2.two_le;omega)).trans (by rw[h.tsum_eq];nlinarith[pi_lt_d2,pi_pos]))
theorem euler_product_log_norm_approx (f:ℕ→*₀ ℂ)(hf:∀n,‖f n‖<=1){σ:ℝ}(hσ:1<σ):
    let F:ℂ:=∑' n:ℕ,f n/(((n:ℝ)^σ:ℝ):ℂ)
    F≠0/\ |log ‖F‖-∑' p:Nat.Primes,(f p).re/(p:ℝ)^σ|<=1:=by
 intro F;let g:ℕ→*₀ ℂ:={toFun:=λn=>f n/(((n:R)^σ:R):ℂ),map_zero':=by simp,map_one':=by simp,map_mul':=λa b=>by rw[map_mul,cast_mul,mul_rpow (Z a) (Z b),Complex.ofReal_mul];ring}
 have rn (n:ℕ):‖(((n:R)^σ:R):ℂ)‖=(n:R)^σ:=by rw[Complex.norm_real,Real.norm_of_nonneg Q]
 have s:Summable λn=>‖g n‖:=V (λ_=>Q) (λn=>by dsimp[g];rw[norm_div,rn,div_eq_mul_inv];exact mul_le_of_le_one_left Q (hf n)) (Real.summable_nat_rpow_inv.2 hσ)
 let w (p:P):ℂ:=-Complex.log (1-g p);have e:Complex.exp (∑' p:P,w p)=F:=EulerProduct.exp_tsum_primes_log_eq_tsum s;refine ⟨e▸Complex.exp_ne_zero _,?_⟩
 have u:Summable λp:P=>g p:=(s.comp_injective Subtype.val_injective).of_norm;have hw:Summable w:=u.clog_one_sub.neg
 have r1:Summable λp:P=>(w p).re:=reCLM.summable hw;have r2:Summable λp:P=>(g p).re:=reCLM.summable u
 rw[<-e,Complex.norm_exp,log_exp,Complex.re_tsum hw,show (∑' p:P,(f p).re/(p:R)^σ)=∑' p:P,(g p).re from tsum_congr λp=>(Complex.div_ofReal_re _ _).symm,<-r1.tsum_sub r2,<-Real.norm_eq_abs]
 have ht (p:P):‖(w p).re-(g p).re‖<=((p:R)^2)⁻¹:=by
  have:=c2 p p.2.two_le;have z:‖g p‖<=1/(p:R):=by dsimp[g];rw[norm_div,rn];exact (D (hf p) Q).trans (d_ n_ C (by simpa using rpow_le_rpow_of_exponent_le (c1 p p.2.one_le) hσ.le))
  rw[Real.norm_eq_abs];exact (aR (w p-g p)).trans ((norm_neg_log_one_sub_sub_le (z.trans (d_ n_ C this))).trans (by rw[<-inv_pow,<-one_div];exact pow_le_pow_left₀ Q z 2))
 let sq:=summable_prime_inv_sq;have ha:=V (λ_=>Q) ht sq;exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum ht sq).trans tsum_prime_inv_sq_le)
theorem euler_product_pretDist_approx (f:ℕ→*₀ ℂ)(hf:∀n,‖f n‖<=1){X:ℕ}(hX:3<=X):
    let σ:ℝ:=1+1/log X
    let F:ℂ:=∑' n:ℕ,f n/(((n:ℝ)^σ:ℝ):ℂ)
    F≠0/\ |log ‖F‖-(log (log X)-pretDistSq f (λ_=>1) X)|<=175:=by
 intro s F;have lX:=lP X;have hs:1<s:=lt_add_of_pos_right 1 Q
 have ⟨hne,h1⟩:=euler_product_log_norm_approx f hf hs;refine ⟨hne,?_⟩
 let h (p:P):R:=(f p).re/(p:R)^s;let U':Finset P:=(Icc 1 X).subtype Nat.Prime;let S2:=∑ p∈U X,(f p).re/p
 have hb (p:P):‖h p‖<=((p:R)^s)⁻¹:=by dsimp[h];rw[abs_div,abs_of_pos (rpow_pos_of_pos (np p p.2.pos) _),<-one_div];exact D ((aR _).trans (hf p)) Q
 have sm:Summable λp:P=>‖h p‖:=V (λ_=>Q) hb ((Real.summable_nat_rpow_inv.2 hs).comp_injective Subtype.val_injective)
 have ts:(∑' p:P,(f p).re/(p:R)^s)=(∑ p∈U X,(f p).re/(p:R)^s)+∑' p:{p:P//p∉U'},h p:=(sm.of_norm.sum_add_tsum_subtype_compl U').symm.trans (congrArg (·+_) (sum_subtype_eq_sum_filter (s:=Icc 1 X) (λn:ℕ=>(f n).re/(n:R)^s)))
 have t:|∑' p:{p:P//p∉U'},h p|<=100:=by
  rw[<-Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (sm.subtype _)).trans (Real.tsum_le_of_sum_le (λ_=>Q) λS=>(K λp _=>hb p.1).trans ((sum_image (f:=λn:ℕ=>((n:R)^s)⁻¹) (g:=λp:{p:P//p∉U'}=>(p.1:ℕ)) λ_ _ _ _ e=>Subtype.ext (Subtype.ext e)).symm.trans_le (sum_prime_tail_rpow_le hX _ λq hq=>by rcases mem_image.1 hq with ⟨⟨p,hp⟩,_,rfl⟩;exact ⟨p.2,lt_of_not_ge λh=>hp (mem_subtype.2 (mem_Icc.2 ⟨p.2.one_le,h⟩))⟩)))
 have d:|(∑ p∈U X,(f p).re/(p:R)^s)-S2|<=15:=by
  dsimp[S2];rw[<-sum_sub_distrib]
  exact ((abs_sum_le_sum_abs _ _).trans (K (s:=U X) (g:=λp:ℕ=>(log p/p)/log X) λp q=>by
    have hr:=(M.1 q).2;have p0:=np p hr.pos;let u:=log p/log X;have hu:=div_nonneg (L (c1 p hr.one_le)) lX.le
    rw[show (f p).re/(p:R)^s-(f p).re/p=(f p).re/p*(exp (-u)-1) by rw[show (p:R)^s=p*exp u by rw[rpow_add p0,rpow_one,rpow_def_of_pos p0,mul_one_div],<-div_div,div_eq_mul_inv _ (exp u),<-exp_neg];ring,abs_mul,abs_div,abs_of_pos p0]
    exact (mul_le_mul (D ((aR _).trans (hf p)) p0.le) (B.2 ⟨by linarith[add_one_le_exp (-u)],by linarith[exp_le_one_iff.2 (neg_nonpos.2 hu)]⟩:|exp (-u)-1|<=u) Q Q).trans_eq (by ring))).trans_eq (sum_div ..).symm |>.trans ((D (by linarith[(B.1 (mertens_first_abs_le X O)).2]:(∑ p∈U X,log p/p)<=log X+10) lX.le).trans ((dL lX).2 (by linarith[l3 X])))
 have h3:=mertens_second_le hX;rw[ts] at h1;rw[show pretDistSq f (λ_=>1) X=(∑ p∈U X,(1:R)/p)-S2 by simp[pretDistSq,S2,sub_div]];rw[B] at h1 t d h3 ⊢;constructor<;>linarith
end EDP.M02a
end
section
open Finset Real
namespace EDP.M02b
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
private abbrev R:=ℝ
private abbrev F:=Finset
private abbrev V:=F ℕ
private abbrev Z:=Nat.Prime
private abbrev φ:=Nat.totient
private abbrev pf:=Nat.primeFactors
private abbrev fc:=Nat.factorization
section
variable {a:Type*} {s t:F a} {p:a->Prop} [DecidablePred p] {f g:a->R} {x:a}
private def O (h:x∈s.filter p):=mem_filter.mp h
private def H (h1:x∈s) (h2:p x):=mem_filter.mpr ⟨h1,h2⟩
private def pw (h:t∈s.powerset):=mem_powerset.mp h
private def pm (h:t⊆s):=mem_powerset.mpr h
private def sc (h:∀ y∈s,f y=g y):=sum_congr rfl h
private def pc (h:∀ y∈s,f y=g y):=prod_congr rfl h
private def sl (h:∀ y∈s,f y<=g y):=sum_le_sum h
private def pl (h0:∀ y∈s,0<=f y) (h:∀ y∈s,f y<=g y):=prod_le_prod h0 h
private def ss (h:s⊆t) (h0:∀ y∈t,y∉s->0<=f y):=sum_le_sum_of_subset_of_nonneg h h0
private def fs:=filter_subset p s
private def co (h:x∈(s:Set a)):=mem_coe.mp h
end
section
variable {m n k:ℕ} {x y z:R}
private def pP (h:n∈pf m):=Nat.prime_of_mem_primeFactors h
private def pD (h:n∈pf m):=Nat.dvd_of_mem_primeFactors h
private def ic (h:k∈Icc m n):=mem_Icc.mp h
private def mi (h1:m<=k) (h2:k<=n):=mem_Icc.mpr ⟨h1,h2⟩
private lemma nn (n:ℕ):(0:R)<=n:=Nat.cast_nonneg n
private lemma np (h:0<n):(0:R)<n:=Nat.cast_pos.mpr h
private lemma tp (h:0<n):(0:R)<φ n:=np (Nat.totient_pos.mpr h)
private lemma mc (h:m<=n):(m:R)<=n:=Nat.cast_le.mpr h
private lemma m2 (h:Z n):(2:R)<=n:=mc h.two_le
private lemma p0 (h:Z n):(n:R)≠0:=(np h.pos).ne'
private lemma p1 (h:Z n):(n:R)-1≠0:=by linarith [m2 h]
private lemma nz (h:m∈Icc 1 n):m≠0:=by have:=(ic h).1;omega
private lemma lp (h:1<n):0<log (n:R):=log_pos (by exact_mod_cast h)
private lemma ih (h:Z n):(n:R)⁻¹<=1/2:=by have:=m2 h;rw [one_div];exact inv_anti₀ (by linarith) (by linarith)
private def ml (h:y<=z) (ha:0<=x):=mul_le_mul_of_nonneg_left h ha
private def mr (h:x<=y) (hc:0<=z):=mul_le_mul_of_nonneg_right h hc
private def ld (hb:0<n) (h:m∣n):=Nat.le_of_dvd hb h
private def e2 (h:m<=n):=Nat.pow_le_pow_right (by norm_num:0<2) h
end
private lemma dp {t:V} (h:∀ p∈t,Z p):0<∏ p∈t,p:=prod_pos fun _ x=>(h _ x).pos
private lemma pd {t:V} (ht:∀ p∈t,Z p) {n:ℕ}:(∏ p∈t,p)∣n↔∀ p∈t,p∣n:=
 ⟨fun d _ h=>(dvd_prod_of_mem _ h).trans d,fun h=>if hn:n=0 then hn ▸ dvd_zero _ else (prod_dvd_prod_of_subset _ _ _ fun p hp=>Nat.mem_primeFactors.mpr ⟨ht p hp,h p hp,hn⟩).trans (Nat.prod_primeFactors_dvd n)⟩
private lemma pu {S a b:V} (hS:∀ p∈S,Z p) (ha:a⊆S):∏ p∈a∪b,p<=(∏ p∈a,p)*∏ p∈b,p:=by
 classical
 exact (Nat.le_mul_of_pos_right _ (dp fun p h=>hS p (ha (mem_inter.mp h).1))).trans (prod_union_inter (s₁:=a) (s₂:=b) (f:=fun p=>p)).le
private lemma sp (S:V) {n:ℕ} (hn:n≠0):
 let a:=∏ p∈(pf n).filter (·∈S),p^fc n p;let b:=∏ p∈(pf n).filter (·∉S),p^fc n p
 a*b=n∧0<a∧0<b∧pf a⊆S∧∀ p∈pf b,p∉S:=by
 intro a b
 have m:a*b=n:=by dsimp [a,b];rw [prod_filter_mul_prod_filter_not];simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
 have f (Q:ℕ->Prop) [DecidablePred Q] p (hp:p∈pf (∏ q∈(pf n).filter Q,q^fc n q)):Q p:=by obtain ⟨q,hq,h⟩:=((pP hp).prime.dvd_finsetProd_iff _).mp (pD hp);rw [(Nat.prime_dvd_prime_iff_eq (pP hp) (pP (O hq).1)).mp ((pP hp).dvd_of_dvd_pow h)];exact (O hq).2
 have h0:0<a*b:=m.symm ▸ Nat.pos_of_ne_zero hn
 exact ⟨m,Nat.pos_of_mul_pos_right h0,Nat.pos_of_mul_pos_left h0,f (·∈S),f (·∉S)⟩
private lemma pfc {S:V} {n:ℕ} (hn:n≠0) (hs:pf n⊆S):(n:R)=∏ p∈S,(p:R)^fc n p:=by
 have h:∏ p∈S,p^fc n p=n:=by rw [<-prod_subset hs fun p _ hp=>by dsimp only [pf] at hp;rw [<-Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hp;simp [hp]];simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
 exact (congrArg Nat.cast h.symm).trans (by push_cast;rfl)
private lemma flc {n p:ℕ} (hn:n≠0) (hp:Z p):fc n p<=n:=
 Nat.lt_two_pow_self.le.trans<|(Nat.pow_le_pow_left hp.two_le _).trans<|ld (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
private lemma sv {p M:ℕ} (hp:Z p):∑ k∈Icc 1 M,((p:R)^k)⁻¹<=1/((p:R)-1):=by
 have:=m2 hp;rw [show ∑ k∈Icc 1 M,((p:R)^k)⁻¹=(1-((p:R)^M)⁻¹)/(p-1) by induction M with | zero=>simp | succ m i=>rw [sum_Icc_succ_top (by omega),i,pow_succ];field_simp [p0 hp,p1 hp];ring];exact div_le_div_of_nonneg_right (by linarith [inv_nonneg.mpr (pow_nonneg (nn p) M)]) (by linarith)
private lemma pi2 (M:ℕ):∑ p∈primesUpTo M,((p:R)^2)⁻¹<=1:=by
 classical
 let f:{p//p∈primesUpTo M}->Nat.Primes:=fun p=>⟨p.1,(mem_primesUpTo.mp p.2).2⟩
 have h:∑ p∈primesUpTo M,((p:R)^2)⁻¹=∑ q∈(primesUpTo M).attach.image f,((q:R)^2)⁻¹:=by rw [sum_image (g:=f) fun _ _ _ _ h=>Subtype.ext (congrArg (fun x:Nat.Primes=>x.1) h),<-sum_attach (primesUpTo M) fun p=>((p:R)^2)⁻¹]
 exact h ▸ (summable_prime_inv_sq.sum_le_tsum _ fun _ _=>inv_nonneg.mpr (sq_nonneg _)).trans tsum_prime_inv_sq_le
private lemma l2:(1:R)/2<=log 2:=by have h:=log_le_sub_one_of_pos (by norm_num:(0:R)<1/2);rw [log_div one_ne_zero (by norm_num),log_one] at h;linarith
private lemma am (a b d:ℕ) (hd:0<d) (S:F (ZMod d)):|(((Ioc a (a+b)).filter (fun n:ℕ=>(n:ZMod d)∈S)).card:R)-S.card*b/d|<=S.card:=by
 have:NeZero d:=⟨by omega⟩;let C k m:=((Ioc k (k+m)).filter (fun n:ℕ=>(n:ZMod d)∈S)).card
 have hb k:C k d=S.card:=by
  let f (r:ZMod d):=k+1+(r-((k+1:ℕ):ZMod d)).val
  have hf r:(f r:ZMod d)=r:=by simp only [f,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val];ring
  exact (card_bij (fun r _=>f r) (fun r h=>H (mem_Ioc.mpr ⟨by dsimp [f];omega,by dsimp [f];have:=ZMod.val_lt (r-((k+1:ℕ):ZMod d));omega⟩) ((hf r).symm ▸ h)) (fun x _ y _ h=>by rw [<-hf x,<-hf y,h]) fun n h=>by have:=mem_Ioc.mp (O h).1;refine ⟨(n:ZMod d),(O h).2,?_⟩;dsimp [f];rw [show (n:ZMod d)-((k+1:ℕ):ZMod d)=((n-(k+1):ℕ):ZMod d) by rw [Nat.cast_sub (by omega)],ZMod.val_natCast_of_lt (by omega)];omega).symm
 have hm q:C a (q*d)=q*S.card:=by
  induction q with | zero=>simp [C] | succ m i=>
   have h1:=hb (a+m*d);dsimp [C] at i h1 ⊢;rw [show Ioc a (a+(m+1)*d)=Ioc a (a+m*d)∪Ioc (a+m*d) (a+m*d+d) by rw [add_mul,one_mul,<-add_assoc,Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _)],filter_union,card_union_of_disjoint (disjoint_filter_filter (disjoint_left.mpr fun _ x y=>by simp only [mem_Ioc] at x y;omega)),i,h1];ring
 let q:=b/d;have hR:=np hd;have hl:b<=(q+1)*d:=by rw [add_mul,one_mul];exact (Nat.lt_div_mul_add hd).le
 have hq:q*d<=b:=Nat.div_mul_le_self b d
 have hle {x y} (h:x<=y):C a x<=C a y:=card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left h a)))
 have h1:(q:R)*S.card<=C a b:=by exact_mod_cast (hm q).symm.le.trans (hle hq)
 have h2:(C a b:R)<=(q+1)*S.card:=by exact_mod_cast (hle hl).trans (hm (q+1)).le
 have h3:(q:R)<=b/d:=(le_div_iff₀ hR).mpr (by exact_mod_cast hq)
 have h4:(b:R)/d<=q+1:=(div_le_iff₀ hR).mpr (by exact_mod_cast hl)
 change |(C a b:R)-S.card*b/d|<=S.card;rw [abs_le,mul_div_assoc,mul_comm (S.card:R)];constructor<;>nlinarith only [h1,h2,h3,h4,nn S.card]
lemma sum_prod_factorization_le_prod_sum {S A : Finset ℕ} {M : ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 M)
    (hA_pf : ∀ n ∈ A, n.primeFactors ⊆ S)
    (K : ℕ → Finset ℕ) (hK : ∀ n ∈ A, ∀ p ∈ S, n.factorization p ∈ K p)
    (w : ℕ → ℕ → ℝ) (hw : ∀ p ∈ S, ∀ k ∈ K p, 0 ≤ w p k) :
    ∑ n ∈ A, (∏ p ∈ S, w p (n.factorization p)) ≤
      ∏ p ∈ S, ∑ k ∈ K p, w p k := by
 classical
 rw [prod_sum];let g:ℕ->∀ p∈S,ℕ:=fun n p _=>fc n p
 refine (le_of_eq (by rw [sum_image (g:=g) fun a ha b hb h=>by
   have hf:a.factorization=b.factorization:=Finsupp.ext fun p=>if hp:p∈S then congrFun (congrFun h p) hp else by have f0 {x} (hx:x∈A):x.factorization p=0:=Finsupp.notMem_support_iff.mp fun u=>hp (hA_pf x hx (Nat.support_factorization x ▸ u));rw [f0 (co ha),f0 (co hb)]
   rw [<-Nat.prod_factorization_pow_eq_self (nz (hA_sub (co ha))),<-Nat.prod_factorization_pow_eq_self (nz (hA_sub (co hb))),hf]];exact sc fun _ _=>(prod_attach S _).symm)).trans (ss (s:=A.image g) (fun f hf=>by rcases mem_image.mp hf with ⟨n,hn,rfl⟩;exact mem_pi.mpr fun p hp=>hK n hn p hp) fun f hf _=>prod_nonneg fun x _=>hw x.1 x.2 _ (mem_pi.mp hf x.1 x.2))
private def sf:=@sum_prod_factorization_le_prod_sum
private lemma i0 (n:ℕ):Icc 0 n=insert 0 (Icc 1 n):=by ext;simp;omega
private lemma lg {T S:V} (hT:∀ p∈T,Z p) (hS:∀ p∈S,Z p) {z:ℕ} (hz:1<=z) (hTS:∀ p,p<=z->Z p->p∉T->p∈S):
 log (z:R)<=(∏ p∈T,(1-(p:R)⁻¹)⁻¹)*∑ t∈S.powerset.filter (∏ p∈·,p<=z),∏ p∈t,(1:R)/(p-1):=by
 let A:=(Icc 1 z).filter (pf ·⊆T);let B:=(Icc 1 z).filter (pf ·⊆S);let D:=S.powerset.filter (∏ p∈·,p<=z);let w (p k:ℕ):=((p:R)^k)⁻¹
 have w0 p k:0<=w p k:=inv_nonneg.mpr (pow_nonneg (nn p) k)
 have hA:∑ a∈A,(a:R)⁻¹<=∏ p∈T,(1-(p:R)⁻¹)⁻¹:=by
  rw [sc fun a h=>by rw [pfc (nz (O h).1) (O h).2,<-prod_inv_distrib]]
  refine (sf fs (fun _ h=>(O h).2) (fun _=>Icc 0 z) (fun _ h p hp=>mi (Nat.zero_le _) ((flc (nz (O h).1) (hT p hp)).trans (ic (O h).1).2)) w fun _ _ _ _=>w0 _ _).trans<|pl (fun _ _=>sum_nonneg fun _ _=>w0 _ _) fun p hp=>?_
  rw [i0,sum_insert (by simp)];dsimp [w];rw [pow_zero,inv_one]
  linarith [sv (M:=z) (hT p hp),show 1+1/((p:R)-1)=(1-(p:R)⁻¹)⁻¹ by field_simp [p0 (hT p hp),p1 (hT p hp)];ring]
 have hB:∑ b∈B,(b:R)⁻¹<=∑ t∈D,∏ p∈t,(1:R)/(p-1):=by
  rw [<-sum_fiberwise_of_maps_to (g:=pf) (t:=D) fun n h=>H (pm (O h).2) ((ld (ic (O h).1).1 (Nat.prod_primeFactors_dvd n)).trans (ic (O h).1).2)]
  refine sl fun t ht=>?_
  rw [sc fun n h=>by rw [pfc (nz (O (O h).1).1) (by rw [(O h).2]),<-prod_inv_distrib]]
  exact (sf (A:=B.filter (pf ·=t)) (fs.trans fs) (fun _ h=>le_of_eq (O h).2) (fun _=>Icc 1 z) (fun n h p hp=>mi (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization];change p∈pf n;rw [(O h).2];exact hp))) ((flc (nz (O (O h).1).1) (hS p (pw (O ht).1 hp))).trans (ic (O (O h).1).1).2)) w fun _ _ _ _=>w0 _ _).trans (pl (fun _ _=>sum_nonneg fun _ _=>w0 _ _) fun p hp=>sv (hS p (pw (O ht).1 hp)))
 refine ((log_le_log (np (by omega)) (by linarith:(z:R)<=z+1)).trans (by simpa [one_div] using sum_inv_Icc_ge_log (a:=1) (b:=z) le_rfl hz)).trans<|le_trans ?_ (mul_le_mul hA hB (sum_nonneg fun _ _=>by positivity) (prod_nonneg fun p h=>inv_nonneg.mpr (by linarith [ih (hT p h)])))
 rw [show (∑ a∈A,(a:R)⁻¹)*∑ b∈B,(b:R)⁻¹=∑ x∈A×ˢB,((x.1*x.2:ℕ):R)⁻¹ by rw [sum_product,sum_mul];exact sc fun _ _=>by rw [mul_sum];exact sc fun _ _=>by push_cast;rw [mul_inv,mul_comm]]
 let j n:=(∏ p∈(pf n).filter (·∈T),p^fc n p,∏ p∈(pf n).filter (·∉T),p^fc n p)
 refine (le_of_eq (by rw [sum_image (g:=j) fun a ha b hb h=>by rw [<-(sp T (nz (co ha))).1,<-(sp T (nz (co hb))).1];exact congrArg₂ (·*·) (congrArg Prod.fst h) (congrArg Prod.snd h)];exact sc fun _ h=>by rw [(sp T (nz h)).1])).trans (ss (s:=(Icc 1 z).image j) (fun x hx=>by rcases mem_image.mp hx with ⟨n,hn,rfl⟩;have ⟨m,ha,hb,h1,h2⟩:=sp T (nz hn);have b2:(j n).2<=z:=(ld (ic hn).1 ⟨_,by rw [mul_comm];exact m.symm⟩).trans (ic hn).2;exact mem_product.mpr ⟨H (mi ha ((ld (ic hn).1 ⟨_,m.symm⟩).trans (ic hn).2)) h1,H (mi hb b2) fun p hp=>hTS p ((ld hb (pD hp)).trans b2) (pP hp) (h2 p hp)⟩) fun _ _ _=>by positivity)
private lemma sb (A S:V) (f:ℕ->ℕ) (hS:∀ p∈S,Z p)
 (o:ℕ->R) (o1:∀ p∈S,1<=o p) (op:∀ p∈S,o p<p) (X E:R) (z:ℕ) (hz:1<=z)
 (hr:∀ t⊆S,∏ p∈t,p<=z^2->|((A.filter (∏ p∈t,p∣f ·)).card:R)-(∏ p∈t,o p/p)*X|<=E):
 let G:=∑ t∈S.powerset.filter (∏ p∈·,p<=z),∏ p∈t,o p/(p-o p)
 0<G∧((A.filter (fun n=>∀ p∈S,¬p∣f n)).card:R)<=X/G+(z:R)^4*E:=by
 classical
 intro G;let Q:=S.powerset;let q (t:V):=∏ p∈t,p;let D:=Q.filter (q ·<=z);let c (t:V):=((A.filter (q t∣f ·)).card:R)
 let v (t:V):R:=∏ p∈t,o p/p;let g (t:V):R:=∏ p∈t,o p/(p-o p);let u (t:V):R:=(-1:R)^t.card
 have dS {t} (h:t∈D):t⊆S:=pw (O h).1
 have gp t (h:t⊆S):0<g t:=prod_pos fun p x=>div_pos (by linarith [o1 p (h x)]) (by linarith [op p (h x)])
 have vp t (h:t⊆S):0<v t:=prod_pos fun p x=>div_pos (by linarith [o1 p (h x)]) (np (hS p (h x)).pos)
 have e0:∅∈D:=by simp [D,Q,q,hz]
 have hG:0<G:=(gp ∅ (empty_subset _)).trans_le (single_le_sum (fun _ h=>(gp _ (dS h)).le) e0)
 refine ⟨hG,?_⟩
 have iv t (ht:t⊆S):(v t)⁻¹=∑ l∈t.powerset,(g l)⁻¹:=by rw [show (v t)⁻¹=∏ p∈t,(1+(p-o p)/o p) by simp only [v,<-prod_inv_distrib];exact pc fun p h=>by have:=o1 p (ht h);field_simp [show o p≠0 by linarith,p0 (hS p (ht h))];ring,prod_one_add];exact sc fun _ _=>by simp [g]
 have mu {l m:V} (hlm:l⊆m):(∑ t∈m.powerset,if l⊆t then u t else 0)=if m=l then u l else 0:=by
  trans ∏ p∈m,((-1:R)+if p∈l then (0:R) else 1)
  · rw [prod_add];exact sc fun t _=>by
     by_cases h:l⊆t
     · simp [u,h,prod_eq_one fun p hp=>if_neg fun a=>(mem_sdiff.mp hp).2 (h a)]
     · obtain ⟨p,hp,ht⟩:=not_subset.mp h;rw [if_neg h,prod_eq_zero (mem_sdiff.mpr ⟨hlm hp,ht⟩) (by simp [hp]),mul_zero]
  · by_cases h:m=l
    · subst h;simp +contextual [u]
    · obtain ⟨p,hp,hl⟩:=not_subset.mp fun a=>h (Subset.antisymm a hlm);rw [if_neg h];exact prod_eq_zero hp (by simp [hl])
 let w (t:V):=(u t/(v t*G))*∑ m∈D,if t⊆m then g m else 0
 have w0:w ∅=1:=by simp only [w,v,u,prod_empty,card_empty,pow_zero,one_mul,empty_subset,↓reduceIte];exact one_div_mul_cancel hG.ne'
 have hy l:(∑ t∈D,if l⊆t then v t*w t else 0)=if l∈D then u l/G*g l else 0:=calc
  _=∑ t∈D,∑ m∈D,if l⊆t∧t⊆m then g m/G*u t else 0:=sc fun t ht=>by
   split_ifs with h
   · simp only [w,h,true_and];rw [<-mul_assoc,mul_sum];exact sc fun m _=>by split_ifs;field_simp [(vp t (dS ht)).ne',hG.ne'];simp
   · simp [h]
  _=∑ m∈D,if m=l then u l/G*g l else 0:=by
   rw [sum_comm];refine sc fun m hm=>?_
   rw [<-sum_subset (fun t ht=>H (pm ((pw ht).trans (dS hm))) ((ld (dp fun p h=>hS p (dS hm h)) (prod_dvd_prod_of_subset _ _ _ (pw ht))).trans (O hm).2)) fun _ _ ht=>if_neg fun h=>ht (pm h.2),sc fun t ht=>show _=g m/G*if l⊆t then u t else 0 by by_cases h:l⊆t<;>simp [h,pw ht],<-mul_sum]
   by_cases h:l⊆m
   · rw [mu h];split_ifs with e
     · subst e;ring
     · ring
   · rw [if_neg fun (e:m=l)=>h (e ▸ Subset.rfl),sum_eq_zero fun t ht=>if_neg fun a=>h (a.trans (pw ht)),mul_zero]
  _=_:=by
   split_ifs with h
   · rw [sum_eq_single l (fun _ _ e=>if_neg e) (fun e=>absurd h e),if_pos rfl]
   · exact sum_eq_zero fun _ hm=>if_neg fun (e:_=l)=>h (e ▸ hm)
 have hm:∑ a∈D,∑ b∈D,w a*w b*v (a∪b)=G⁻¹:=calc
  _=∑ a∈D,∑ b∈D,∑ l∈Q,if l⊆a∧l⊆b then (g l)⁻¹*(v a*w a)*(v b*w b) else 0:=sc fun a h1=>sc fun b h2=>by
   have hi:a∩b⊆S:=inter_subset_left.trans (dS h1)
   rw [show w a*w b*v (a∪b)=(v a*w a)*(v b*w b)*(v (a∩b))⁻¹ by field_simp [(vp _ hi).ne'];linear_combination w a*w b*prod_union_inter (s₁:=a) (s₂:=b) (f:=fun p=>o p/p),iv _ hi,mul_sum,<-sum_subset (fun _ hl=>pm ((pw hl).trans hi)) fun _ _ hl=>if_neg fun ⟨x,y⟩=>hl (pm (subset_inter x y))]
   exact sc fun l hl=>by rw [if_pos (subset_inter_iff.mp (pw hl))];ring
  _=∑ l∈Q,(g l)⁻¹*(∑ t∈D,if l⊆t then v t*w t else 0)^2:=by rw [sum_comm];simp_rw [sum_comm (s:=D) (t:=Q)];refine sc fun l _=>?_;rw [sq,sum_mul,mul_sum];refine sc fun a _=>?_;rw [mul_sum,mul_sum];exact sc fun b _=>by by_cases h1:l⊆a<;>by_cases h2:l⊆b<;>simp [h1,h2];try ring
  _=∑ l∈D,G⁻¹^2*g l:=by rw [<-sum_subset fs fun l _ h=>by rw [hy l,if_neg h];simp];exact sc fun l hl=>by rw [hy l,if_pos hl,mul_pow,div_pow,show u l^2=1 by dsimp [u];rw [<-pow_mul,mul_comm,pow_mul];norm_num];field_simp [(gp l (dS hl)).ne',hG.ne']
  _=G⁻¹:=by rw [<-mul_sum];change G⁻¹^2*G=G⁻¹;field_simp [hG.ne']
 have wl t (ht:t∈D):|w t|<=z:=by
  have hnp:=vp t (dS ht);have g0 {m} (h:m∈D):0<=g m:=(gp m (dS h)).le
  rw [show |w t|=(v t*G)⁻¹*∑ m∈D,if t⊆m then g m else 0 by simp only [w,abs_mul,abs_div,show |u t|=1 by simp [u],abs_of_pos (mul_pos hnp hG),one_div];rw [abs_of_nonneg (sum_nonneg fun m h=>by split_ifs;exact g0 h;rfl)]]
  refine (ml (sl (s:=D) fun m h=>by split_ifs;rfl;exact g0 h) (inv_nonneg.mpr (mul_pos hnp hG).le)).trans ?_
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ hG.ne',mul_one];simp only [v,prod_div_distrib,inv_div];rw [<-Nat.cast_prod]
  exact (div_le_self (nn _) (by simpa using pl (s:=t) (fun _ _=>zero_le_one) fun p x=>o1 p (dS ht x))).trans (mc (O ht).2)
 have dc:(D.card:R)<=z:=by have h:=card_le_card_of_injOn q (s:=D) (t:=Icc 1 z) (fun _ ht=>mi (dp fun p h=>hS p (dS ht h)) (O ht).2) (fun a ha b hb h=>by dsimp only [q] at h;rw [<-Nat.primeFactors_prod fun _ x=>hS _ (dS (co ha) x),<-Nat.primeFactors_prod fun _ x=>hS _ (dS (co hb) x),h]);rw [Nat.card_Icc,Nat.add_sub_cancel] at h;exact mc h
 have:0<=E:=(abs_nonneg _).trans (hr ∅ (empty_subset _) (by simp;nlinarith))
 have pd' {t} (h:t⊆S) {n}:q t∣n↔∀ p∈t,p∣n:=pd fun _ x=>hS _ (h x)
 calc
  ((A.filter (fun n=>∀ p∈S,¬p∣f n)).card:R)<=∑ n∈A,(∑ t∈D,if q t∣f n then w t else 0)^2:=by
   rw [card_eq_sum_ones,Nat.cast_sum,sum_filter];refine sl fun n _=>by
    split_ifs with h
    · rw [sum_eq_single ∅ (fun t ht ht0=>if_neg fun hd=>by obtain ⟨p,hp⟩:=nonempty_iff_ne_empty.mpr ht0;exact h p (dS ht hp) ((dvd_prod_of_mem _ hp).trans hd)) fun h1=>absurd e0 h1];simp [q,w0]
    · exact sq_nonneg _
  _=∑ a∈D,∑ b∈D,w a*w b*c (a∪b):=by simp_rw [sq,sum_mul,mul_sum,mul_ite,mul_zero,ite_mul,zero_mul,<-ite_and];rw [sum_comm];refine sc fun a h1=>?_;rw [sum_comm];refine sc fun b h2=>?_;rw [sc fun n _=>show (if q b∣f n∧q a∣f n then w a*w b else 0)=if q (a∪b)∣f n then w a*w b else 0 by simp only [pd' (dS h1),pd' (dS h2),pd' (union_subset (dS h1) (dS h2)),mem_union,or_imp,forall_and,and_comm],<-sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  _=X*(∑ a∈D,∑ b∈D,w a*w b*v (a∪b))+∑ a∈D,∑ b∈D,w a*w b*(c (a∪b)-v (a∪b)*X):=by simp_rw [mul_sum,<-sum_add_distrib];exact sc fun _ _=>sc fun _ _=>by ring
  _<=X/G+(z:R)^4*E:=by
   rw [hm,div_eq_mul_inv];gcongr
   calc _<=∑ _∈D,∑ _∈D,(z:R)^2*E:=sl fun a h1=>sl fun b h2=>((le_abs_self _).trans (by rw [abs_mul,abs_mul])).trans (mul_le_mul (by rw [sq];exact mul_le_mul (wl a h1) (wl b h2) (abs_nonneg _) (nn _)) (hr _ (union_subset (dS h1) (dS h2)) ((pu hS (dS h1)).trans (by rw [sq];exact Nat.mul_le_mul (O h1).2 (O h2).2))) (abs_nonneg _) (sq_nonneg _))
    _=(D.card:R)^2*(z:R)^2*E:=by simp [sq];ring
    _<=(z:R)^4*E:=by rw [show (z:R)^4=(z:R)^2*(z:R)^2 by ring];gcongr
private lemma ps {P:ℕ} (hP:2<=P):∏ p∈(Ico 2 P).filter Z,(1-(p:R)⁻¹)⁻¹<=exp 57*log (P:R):=by
 by_cases h:P=2
 · subst h;simp;nlinarith [add_one_le_exp (57:R),l2]
 calc _<=∏ p∈(Ico 2 P).filter Z,exp (1/(p:R)+2*((p:R)^2)⁻¹):=pl (fun _ x=>inv_nonneg.mpr (by linarith [ih (O x).2])) fun p x=>by have:=m2 (O x).2;have:=ih (O x).2;refine (?_:(1-(p:R)⁻¹)⁻¹<=1/(p:R)+2*((p:R)^2)⁻¹+1).trans (add_one_le_exp _);rw [inv_le_comm₀ (by linarith) (by positivity),one_div,<-inv_pow,inv_le_iff_one_le_mul₀ (by positivity)];nlinarith [sq_nonneg (p:R)⁻¹]
  _=exp (∑ p∈(Ico 2 P).filter Z,(1/(p:R)+2*((p:R)^2)⁻¹)):=(exp_sum ..).symm
  _<=exp (log (log (P:R))+57):=exp_le_exp.mpr<|by have:∑ p∈(Ico 2 P).filter Z,(1/(p:R)+2*((p:R)^2)⁻¹)<=∑ p∈primesUpTo P,(1/(p:R))+2*∑ p∈primesUpTo P,((p:R)^2)⁻¹:=(ss (fun p x=>mem_primesUpTo.mpr ⟨(mem_Ico.mp (O x).1).2.le,(O x).2⟩) fun _ _ _=>by positivity).trans (by rw [sum_add_distrib,<-mul_sum]);linarith [(abs_le.mp (mertens_second_le (by omega:3<=P))).2,pi2 P]
  _=exp 57*log (P:R):=by rw [exp_add,exp_log (lp (by omega)),mul_comm]
theorem sieve_rough_Ioc_le {X Y P Q : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQY : Q ^ 3 ≤ Y) :
    (((Finset.Ioc X (X + Y)).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      Real.exp 60 * (Y : ℝ) * Real.log (P : ℝ) / Real.log (Q : ℝ) := by
 have lP:=lp (by omega:1<P);have lQ:=lp (by omega:1<Q)
 by_cases h:Q<P^2
 · have hl:log (Q:R)<=2*log (P:R):=(log_le_log (np (by omega)) (by exact_mod_cast h.le:(Q:R)<=(P:R)^2)).trans (by rw [log_pow];norm_num)
   have hc:(((Ioc X (X+Y)).filter (fun n=>∀ p∈Icc P Q,Z p->¬p∣n)).card:R)<=Y:=mc ((card_filter_le ..).trans (by rw [Nat.card_Ioc];omega))
   rw [le_div_iff₀ lQ];nlinarith [mul_le_mul hc hl lQ.le (nn Y),add_one_le_exp (60:R),mul_nonneg (nn Y) lP.le]
 push Not at h
 let z:=Nat.sqrt Q;have:2<=z:=hP.trans (Nat.le_sqrt.mpr (by simpa [sq] using h))
 have hzq:log (Q:R)/4<=log (z:R):=by have h1:=log_le_log (np (by omega):(0:R)<Q) (by exact_mod_cast ((by simpa [sq] using Nat.lt_succ_sqrt Q:Q<(z+1)^2).le.trans (by rw [show z^4=(z^2)^2 by ring];exact Nat.pow_le_pow_left (by nlinarith) 2)):(Q:R)<=(z:R)^4);rw [log_pow] at h1;norm_num at h1;linarith
 let S:=(Icc P Q).filter Z;have hS:∀ p∈S,Z p:=fun _ x=>(O x).2
 rcases sb (Ioc X (X+Y)) S id hS (fun _=>1) (fun _ _=>le_rfl) (fun p x=>by exact_mod_cast (hS p x).one_lt) (Y:R) 1 z (by omega) fun t ht _=>by
  let d:=∏ p∈t,p
  rw [show (∏ p∈t,(1:R)/p)*Y=(({0}:F (ZMod d)).card:R)*Y/d by rw [prod_div_distrib,prod_const_one,<-Nat.cast_prod];simp [d,div_eq_inv_mul,mul_comm],show (Ioc X (X+Y)).filter (fun n=>d∣id n)=(Ioc X (X+Y)).filter (fun n:ℕ=>(n:ZMod d)∈({0}:F _)) by ext;simp [ZMod.natCast_eq_zero_iff]]
  simpa using am X Y d (dp fun _ x=>hS _ (ht x)) {0} with ⟨hG,hse⟩
 let B:=(Y:R)*log P/log Q
 rw [show exp 60*(Y:R)*log P/log Q=exp 60*B by dsimp [B];ring]
 refine (le_of_eq (by congr 2;ext;simp [S])).trans (hse.trans ((add_le_add (b:=4*exp 57*B) (d:=2*B) ?_ ?_).trans (by
  have:(8:R)<=exp 3:=by have:=add_one_le_exp (1:R);rw [show (3:R)=(3:ℕ)*(1:R) by norm_num,exp_nat_mul];nlinarith [sq_nonneg (exp 1)]
  have ex:4*exp 57+2<=exp 60:=by rw [show (60:R)=57+3 by norm_num,exp_add];nlinarith [one_le_exp (by norm_num:(0:R)<=57)]
  linarith [mr ex (show 0<=B by dsimp [B];positivity)])))
 · have h1:=lg (T:=(Ico 2 P).filter Z) (fun _ x=>(O x).2) hS (by omega:1<=z) fun p hz hp nt=>H (mi (by by_contra c;exact nt (H (mem_Ico.mpr ⟨hp.two_le,by omega⟩) hp)) (hz.trans (Nat.sqrt_le_self Q))) hp
   have h2:=h1.trans (mr (ps hP) hG.le);dsimp [B];rw [<-mul_div_assoc,div_le_div_iff₀ hG lQ];nlinarith only [h2,hzq,nn Y]
 · have hz2:(z:R)^2<=Q:=by exact_mod_cast (by simpa [sq] using Nat.sqrt_le Q:z^2<=Q)
   have hlp:(1:R)/2<=log (P:R):=l2.trans (log_le_log (by norm_num) (mc hP))
   have hqy:((Q:R)^2)*Q<=Y:=by rw [show (Q:R)^2*Q=(Q:R)^3 by ring];exact_mod_cast hQY
   dsimp [B];rw [<-mul_div_assoc,le_div_iff₀ lQ]
   nlinarith only [mul_le_mul (by nlinarith only [hz2,sq_nonneg (z:R)]:(z:R)^4<=(Q:R)^2) ((log_le_sub_one_of_pos (np (by omega:0<Q))).trans (by linarith):log (Q:R)<=Q) lQ.le (sq_nonneg (Q:R)),hlp,hqy,nn Y]
private lemma tr {s:ℕ} (hs:1<=s):(s:R)/φ s=∏ p∈pf s,(1-(p:R)⁻¹)⁻¹:=by
 have hR:(φ s:R)=s*∏ p∈pf s,(1-(p:R)⁻¹):=by simpa [Rat.cast_prod] using congrArg (Rat.cast:ℚ->R) (Nat.totient_eq_mul_prod_factors s)
 have h1:=tp (by omega:0<s);have h2:0<∏ p∈pf s,(1-(p:R)⁻¹):=prod_pos fun p x=>by linarith [ih (pP x)]
 rw [prod_inv_distrib,div_eq_iff h1.ne',hR];field_simp [(np (by omega:0<s)).ne',h2.ne']
private lemma st (M:ℕ):∑ s∈Icc 1 M,((s:R)/φ s)^2<=exp 6*M:=by
 let S:=primesUpTo M;have hS:∀ p∈S,Z p:=fun _ x=>(mem_primesUpTo.mp x).2;let a (p:ℕ):=(2*(p:R)-1)/((p:R)-1)^2
 have ha p (h:p∈S):0<=a p:=div_nonneg (by linarith [m2 (hS p h)]) (sq_nonneg _)
 calc _<=∑ s∈Icc 1 M,∑ t∈S.powerset,if ∏ p∈t,p∣s then ∏ p∈t,a p else 0:=sl fun s hs=>by
       have s1:=(ic hs).1;rw [tr s1,<-prod_pow,pc fun (p:ℕ) hp=>show ((1-(p:R)⁻¹)⁻¹)^2=1+a p by dsimp [a];field_simp [p0 (pP hp),p1 (pP hp)];ring,prod_one_add,<-sum_filter]
       exact ss (fun t ht=>H (pm ((pw ht).trans fun p hp=>mem_primesUpTo.mpr ⟨(ld s1 (pD hp)).trans (ic hs).2,pP hp⟩)) ((prod_dvd_prod_of_subset _ _ _ (pw ht)).trans (Nat.prod_primeFactors_dvd s))) fun t ht _=>prod_nonneg fun p hp=>ha p (pw (O ht).1 hp)
  _=∑ t∈S.powerset,(∏ p∈t,a p)*(((Icc 1 M).filter (∏ p∈t,p∣·)).card:R):=by rw [sum_comm];exact sc fun _ _=>by rw [<-sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  _<=∑ t∈S.powerset,(∏ p∈t,a p)*(M/∏ p∈t,p):=sl fun t ht=>ml (by
   let d:=∏ p∈t,p;have hd:=dp fun _ x=>hS _ (pw ht x)
   have hc:((Icc 1 M).filter (d∣·)).card<=((Icc 1 (M/d)).image (d*·)).card:=card_le_card fun n h=>by rcases O h with ⟨h1,k,rfl⟩;exact mem_image.mpr ⟨k,mi (Nat.pos_of_mul_pos_left (ic h1).1) (Nat.le_div_iff_mul_le hd|>.mpr (by rw [mul_comm];exact (ic h1).2)),rfl⟩
   exact (mc ((hc.trans card_image_le).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel]))).trans ((le_div_iff₀ (np hd)).mpr (by exact_mod_cast Nat.div_mul_le_self M d))) (prod_nonneg fun p x=>ha p (pw ht x))
  _=M*∏ p∈S,(1+a p/p):=by rw [prod_one_add,mul_sum];exact sc fun _ _=>by rw [prod_div_distrib (f:=a) (g:=fun p:ℕ=>(p:R)),<-Nat.cast_prod];ring
  _<=M*∏ p∈S,exp (6*((p:R)^2)⁻¹):=ml (pl (fun p x=>add_nonneg zero_le_one (div_nonneg (ha p x) (nn _))) fun p x=>by
   have:=m2 (hS p x);have:a p/p<=6*((p:R)^2)⁻¹:=by dsimp [a];rw [div_div,<-one_div,mul_one_div,div_le_div_iff₀ (by nlinarith only [this]) (by nlinarith only [this])];nlinarith only [this]
   exact (by linarith:1+a p/p<=6*((p:R)^2)⁻¹+1).trans (add_one_le_exp _)) (nn M)
  _<=exp 6*M:=by rw [<-exp_sum,<-mul_sum,mul_comm];gcongr;linarith [pi2 M]
private lemma cr {s:ℕ} (t:V) (ht:∀ p∈t,Z p):∀ [NeZero (∏ p∈t,p)],(univ.filter (fun x:ZMod (∏ p∈t,p)=>x*(x-s)=0)).card=∏ p∈t,(if p∣s then 1 else 2):=by
 classical
 induction t using Finset.induction_on with
 | empty=>rw [prod_empty,prod_empty];intro _;rw [filter_true_of_mem fun _ _=>Subsingleton.elim _ 0,card_univ,ZMod.card]
 | @insert p u hpu i=>
  have hp:=ht p (mem_insert_self ..);have hu:∀ q∈u,Z q:=fun _ x=>ht _ (mem_insert_of_mem x)
  have hc:p.Coprime (∏ q∈u,q):=Nat.Coprime.prod_right fun q x=>(Nat.coprime_primes hp (hu q x)).mpr fun h=>hpu (h ▸ x)
  have:NeZero p:=⟨hp.ne_zero⟩;have:NeZero (∏ q∈u,q):=⟨(dp hu).ne'⟩
  rw [prod_insert hpu,prod_insert hpu];intro _;let e:=ZMod.chineseRemainder hc
  trans (univ.filter (fun x:ZMod p=>x*(x-s)=0)).card*(univ.filter (fun x:ZMod (∏ q∈u,q)=>x*(x-s)=0)).card
  · rw [<-card_product];exact card_bij (fun x _=>e x) (fun x hx=>by have h1:=congrArg e (O hx).2;simp [Prod.ext_iff] at h1;exact mem_product.mpr ⟨H (mem_univ _) h1.1,H (mem_univ _) h1.2⟩) (fun _ _ _ _ h=>e.injective h) fun y hy=>by simp only [mem_product,mem_filter,mem_univ,true_and] at hy;exact ⟨e.symm y,H (mem_univ _) (e.injective (by rw [map_mul,map_sub,map_natCast,map_zero,e.apply_symm_apply];exact Prod.ext hy.1 hy.2)),e.apply_symm_apply y⟩
  · rw [i hu];congr 1;have:Fact (Z p):=⟨hp⟩;rw [show univ.filter (fun x:ZMod p=>x*(x-s)=0)={0,(s:ZMod p)} by ext;simp [sub_eq_zero]]
    by_cases h:p∣s
    · simp [h,(ZMod.natCast_eq_zero_iff s p).mpr h]
    · rw [if_neg h,card_pair (Ne.symm fun e=>h ((ZMod.natCast_eq_zero_iff s p).mp e))]
private lemma g2 {s W:ℕ} (hs:1<=s) (hW:4<=W):
 ((φ s:R)/(4*s))*(log (W:R))^2<=∑ t∈((Icc 3 (W^2)).filter Z).powerset.filter (∏ p∈·,p<=W^2),∏ p∈t,(if p∣s then (1:R) else 2)/(p-if p∣s then 1 else 2):=by
 classical
 let z:=W^2;let S:=(Icc 3 z).filter Z;let U:=S.filter (¬·∣s);have hS:∀ p∈S,Z p:=fun _ x=>(O x).2
 let D:=S.powerset.filter (∏ p∈·,p<=z);let A:=S.powerset.filter (∏ p∈·,p<=W);let B:=U.powerset.filter (∏ p∈·,p<=W);let g (t:V):R:=∏ p∈t,(1:R)/(p-1)
 have g0 t (h:t⊆S):0<=g t:=prod_nonneg fun p x=>div_nonneg zero_le_one (by linarith [m2 (hS p (h x))])
 have G1:log (W:R)/2<=∑ t∈A,g t:=by
  have h:=lg (T:={2}) (fun p x=>by rw [mem_singleton.mp x];exact Nat.prime_two) hS (by omega:1<=W) fun p hpW hp h2=>H (mi (by have:=hp.two_le;simp at h2;omega) (hpW.trans (by dsimp [z];nlinarith))) hp
  linarith [show log (W:R)<=2*∑ t∈A,g t by convert h using 1;dsimp [A,g];rw [prod_singleton];norm_num]
 have G2:((φ s:R)/(2*s))*log (W:R)<=∑ t∈B,g t:=by
  have h1:=lg (T:=pf (2*s)) (fun _ x=>pP x) (fun _ x=>hS _ (O x).1) (by omega:1<=W) fun p hpW hp nt=>by have nd:¬p∣2*s:=fun h=>nt (Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩);exact H (H (mi (by have:=hp.two_le;have:p≠2:=fun h=>nd (h ▸ dvd_mul_right 2 s);omega) (hpW.trans (by dsimp [z];nlinarith))) hp) fun h=>nd (dvd_mul_of_dvd_right h 2)
  rw [<-tr (by omega:1<=2*s)] at h1;have:=mc (ld (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_left s 2)))
  have h2:log (W:R)<=2*s/φ s*∑ t∈B,g t:=(show log (W:R)<=((2*s:ℕ):R)/φ (2*s)*∑ t∈B,g t by convert h1).trans (mr (by push_cast;gcongr) (sum_nonneg fun _ x=>g0 _ ((pw (O x).1).trans fs)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (tp (by omega))] at h2
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos zero_lt_two (np (by omega)))];linarith
 have hm:(∑ a∈A,g a)*(∑ b∈B,g b)<=∑ t∈D,∏ p∈t,(if p∣s then (1:R) else 2)/(p-if p∣s then 1 else 2):=by
  rw [show (∑ a∈A,g a)*∑ b∈B,g b=∑ x∈A×ˢB,g x.1*g x.2 by rw [sum_product,sum_mul];exact sc fun _ _=>mul_sum ..,<-sum_fiberwise_of_maps_to (g:=fun x:V×V=>x.1∪x.2) (t:=D) fun x hx=>by rcases mem_product.mp hx with ⟨h1,h2⟩;have aS:=pw (O h1).1;exact H (pm (union_subset aS ((pw (O h2).1).trans fs))) ((pu hS aS).trans (by dsimp [z];rw [sq];exact Nat.mul_le_mul (O h1).2 (O h2).2))]
  refine sl fun t ht=>?_
  have hT:=pw (O ht).1;let u:=t.filter (¬·∣s);let E:=(A×ˢB).filter (fun x=>x.1∪x.2=t);let j (x:V×V):Σ _:V,V:=⟨x.2,x.1∩x.2⟩
  have hp3 {p} (h:p∈u):(3:R)<=p:=mc (ic (O (hT (O h).1)).1).1
  refine (show ∑ x∈E,g x.1*g x.2<=∑ y∈u.powerset.sigma powerset,g t*g y.2 by
   rw [show ∑ x∈E,g x.1*g x.2=∑ y∈E.image j,g t*g y.2 by rw [sum_image (g:=j) fun a ha b hb h=>by have e1:a.2=b.2:=congrArg Sigma.fst h;have e2:a.1∩a.2=b.1∩b.2:=congrArg Sigma.snd h;exact Prod.ext (by rw [<-sdiff_union_inter a.1 a.2,<-sdiff_union_inter b.1 b.2,<-union_sdiff_right a.1 a.2,<-union_sdiff_right b.1 b.2,(O (co ha)).2,(O (co hb)).2,e2,e1]) e1];exact sc fun x hx=>by dsimp [g,j];rw [<-prod_union_inter,(O hx).2]]
   exact ss (fun y hy=>by rcases mem_image.mp hy with ⟨x,hx,rfl⟩;exact mem_sigma.mpr ⟨pm fun p hp=>H ((O hx).2 ▸ mem_union_right _ hp) (O (pw (O (mem_product.mp (O hx).1).2).1 hp)).2,pm inter_subset_right⟩) fun y hy _=>mul_nonneg (g0 t hT) (g0 y.2 (((pw (mem_sigma.mp hy).2).trans (pw (mem_sigma.mp hy).1)).trans (fs.trans hT)))
  ).trans ?_
  rw [sum_sigma,sc fun _ _=>(mul_sum ..).symm,<-mul_sum];dsimp only [g];rw [sc fun _ _=>(prod_one_add _).symm,<-prod_one_add,<-prod_filter_mul_prod_filter_not t (·∣s),mul_assoc];dsimp only [u];rw [<-prod_mul_distrib,<-prod_filter_mul_prod_filter_not t (·∣s)]
  refine (ml (pl (fun p hp=>by have h1:0<=(1:R)/(p-1):=div_nonneg zero_le_one (by linarith [hp3 hp]);exact mul_nonneg h1 (by linarith)) fun p hp=>by have:=hp3 hp;rw [show (1/((p:R)-1))*(1+(1+1/((p:R)-1)))=(2*p-1)/(p-1)^2 by field_simp [show (p:R)-1≠0 by linarith];ring,div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)];nlinarith only [this] : _<=∏ p∈u,(2:R)/(p-2)) (prod_nonneg fun p hp=>div_nonneg zero_le_one (by linarith [m2 (hS p (hT (O hp).1))]))).trans (le_of_eq (by congr 1<;>exact pc fun p h=>by simp [(O h).2]))
 linarith [mul_le_mul G1 G2 (mul_nonneg (div_nonneg (nn _) (mul_nonneg zero_le_two (nn _))) (lp (by omega:1<W)).le) (sum_nonneg fun _ x=>g0 _ (pw (O x).1)),show (log (W:R)/2)*(((φ s:R)/(2*s))*log (W:R))=((φ s:R)/(4*s))*(log (W:R))^2 by ring]
private lemma sr {M s:ℕ} (hM:4<=M) (hs:1<=s):
 let P:=(Ioc (M/4) M).filter Z
 (((P×ˢP).filter (fun q=>q.1+q.2=s)).card:R)<=(10^6:R)*((s:R)/φ s)*M/(log (M:R))^2:=by
 intro P;let l:=log (M:R);have l0:0<l:=lp (by omega)
 have hs1:(1:R)<=(s:R)/φ s:=(one_le_div (tp (by omega))).mpr (mc (Nat.totient_le s))
 by_cases h:M<2^32
 · have:l<=32:=(log_le_log (np (by omega)) (by exact_mod_cast h.le:(M:R)<=(2:R)^32)).trans (by rw [log_pow];have:=log_le_sub_one_of_pos (by norm_num:(0:R)<2);norm_num;linarith)
   rw [le_div_iff₀ (sq_pos_of_pos l0)];nlinarith [mul_le_mul (mc ((card_le_card_of_injOn Prod.fst (t:=Ioc (M/4) M) (fun _ x=>(O (mem_product.mp (O x).1).1).1) fun _ a _ b e=>by simp only [mem_coe,mem_filter] at a b;exact Prod.ext e (by omega)).trans (by rw [Nat.card_Ioc];omega)):(((P×ˢP).filter (fun q=>q.1+q.2=s)).card:R)<=M) (by nlinarith:l^2<=1024) (sq_nonneg l) (nn M),nn M]
 push Not at h
 let k:=Nat.log 2 M/16;have hk:2<=k:=by have:=Nat.le_log_of_pow_le (by norm_num:1<2) h;omega
 let W:=2^k;let z:=W^2;have W4:4<=W:=e2 hk
 have Ml:2^(16*k)<=M:=(e2 (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
 have Mh:M<=2^(24*k):=(Nat.lt_pow_succ_log_self (by norm_num:1<2) M).le.trans (e2 (by omega))
 have:4*z<=M:=(by dsimp [z,W];rw [show 4=2^2 by rfl,<-pow_mul,<-pow_add];exact e2 (by omega):4*z<=2^(16*k)).trans Ml
 have lW:l/24<=log (W:R):=by have h1:=log_le_log (by positivity:(0:R)<M) (by exact_mod_cast (by simpa [W,<-pow_mul,mul_comm] using Mh:M<=W^24):(M:R)<=(W:R)^24);rw [log_pow] at h1;norm_num at h1;linarith
 let L:=min M s;let S:=(Icc 3 z).filter Z;have hS:∀ p∈S,Z p:=fun _ x=>(O x).2
 rcases sb (Ioc 0 L) S (fun n=>n*(s-n)) hS (fun p=>if p∣s then 1 else 2) (fun _ _=>by split_ifs<;>norm_num) (fun p x=>by have:(3:R)<=p:=mc (ic (O x).1).1;split_ifs<;>linarith) (L:R) ((z:R)^2) z (by dsimp [z];nlinarith) fun t ht htz=>by
  let d:=∏ p∈t,p;have hd:=dp fun _ x=>hS _ (ht x);have:NeZero d:=⟨hd.ne'⟩;let T:=univ.filter (fun x:ZMod d=>x*(x-(s:ZMod d))=0)
  rw [show (Ioc 0 L).filter (fun n=>d∣n*(s-n))=(Ioc 0 L).filter (fun n:ℕ=>(n:ZMod d)∈T) from filter_congr fun n hn=>by have ns:n<=s:=(mem_Ioc.mp hn).2.trans (min_le_right M s);simp only [T,mem_filter,mem_univ,true_and,<-ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_sub ns];rw [show (n:ZMod d)*((s:ZMod d)-n)=-((n:ZMod d)*(n-s)) by ring,neg_eq_zero],prod_div_distrib,<-show (T.card:R)=∏ p∈t,(if p∣s then (1:R) else 2) by rw [cr t fun _ x=>hS _ (ht x),Nat.cast_prod];exact pc fun _ _=>by split_ifs<;>norm_num,<-Nat.cast_prod,div_mul_eq_mul_div]
  have h1:=am 0 L d hd T;simp only [zero_add] at h1;exact h1.trans (by exact_mod_cast (by simpa [ZMod.card] using card_filter_le (univ:F (ZMod d)) _:T.card<=d).trans htz) with ⟨_,hse⟩
 have ql:(((P×ˢP).filter (fun q=>q.1+q.2=s)).card:R)<=(((Ioc 0 L).filter (fun n=>∀ p∈S,¬p∣n*(s-n))).card:R):=mc<|card_le_card_of_injOn Prod.fst (fun q x=>by
  simp only [mem_coe,P,mem_filter,mem_product,mem_Ioc] at x;refine H (mem_Ioc.mpr ⟨by omega,le_min x.1.1.1.2 (by omega)⟩) fun r hr hrd=>?_
  have:=(ic (O hr).1).2;have rp:=(O hr).2;rw [show s-q.1=q.2 by omega] at hrd
  rcases rp.dvd_mul.mp hrd with h1|h2
  · have:=(Nat.prime_dvd_prime_iff_eq rp x.1.1.2).mp h1;omega
  · have:=(Nat.prime_dvd_prime_iff_eq rp x.1.2.2).mp h2;omega) fun _ a _ b e=>by simp only [mem_coe,mem_filter] at a b;exact Prod.ext e (by omega)
 let B:=((s:R)/φ s)*M/l^2
 rw [show (10^6:R)*((s:R)/φ s)*M/l^2=10^6*B by dsimp [B];ring]
 refine (ql.trans hse).trans ((add_le_add (b:=2304*B) (d:=576*B) ?_ ?_).trans (by have:0<=B:=(by dsimp [B];positivity);linarith))
 · have hG:=(show ((φ s:R)/(2304*s))*l^2<=((φ s:R)/(4*s))*(log (W:R))^2 by linarith [ml (pow_le_pow_left₀ (by positivity) lW 2) (by positivity:(0:R)<=φ s/(4*s)),show ((φ s:R)/(2304*s))*l^2=((φ s:R)/(4*s))*(l/24)^2 by ring]).trans (g2 hs W4)
   have d0:0<((φ s:R)/(2304*s))*l^2:=mul_pos (div_pos (tp (by omega)) (by positivity)) (sq_pos_of_pos l0)
   exact ((div_le_div_of_nonneg_left (nn L) d0 hG).trans (div_le_div_of_nonneg_right (mc (min_le_left M s)) d0.le)).trans (le_of_eq (by dsimp [B];field_simp [(tp (by omega:0<s)).ne',l0.ne']))
 · have hls:l^2<=576*(W:R)^2:=by nlinarith only [lW,l0,log_le_sub_one_of_pos (np (by omega:0<W))]
   have hzm:(z:R)^6*(W:R)^2<=M:=by exact_mod_cast ((by simp only [z,W,<-pow_mul,<-pow_add];exact e2 (by omega):z^6*W^2<=2^(16*k)).trans Ml)
   dsimp [B];rw [<-mul_div_assoc,le_div_iff₀ (sq_pos_of_pos l0)]
   nlinarith only [ml hls (pow_nonneg (nn z) 6),show (z:R)^4*(z:R)^2*l^2=(z:R)^6*l^2 by ring,hzm,hs1,nn M]
theorem card_four_primes_linear_eq_le {M : ℕ} (hM : 4 ≤ M) (n : ℤ) :
    let P_M := (Finset.Ioc (M / 4) M).filter Nat.Prime
    (((P_M ×ˢ P_M ×ˢ P_M ×ˢ P_M).filter
        (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = n)).card : ℝ) ≤
      2 * (10 ^ 12 : ℝ) * Real.exp 6 * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 4 := by
 intro P
 let Q:=(P×ˢP×ˢP×ˢP).filter (fun q=>(q.1:ℤ)+q.2.1-q.2.2.1-q.2.2.2=n)
 let G (s:ℤ):=(P×ˢP).filter (fun q=>(q.1:ℤ)+q.2=s);let r (s:ℤ):=((G s).card:R);let J:=Icc 1 (2*M)
 have hc:(Q.card:R)<=∑ s∈J,r s*r (s-n):=by
  have h1:Q.card<=(J.sigma fun s=>G s×ˢG (s-n)).card:=card_le_card_of_injOn (fun q=>⟨q.1+q.2.1,((q.1,q.2.1),(q.2.2.1,q.2.2.2))⟩) (fun ⟨a,b,c,d⟩ h=>by simp only [mem_coe,Q,P,G,J,mem_sigma,mem_filter,mem_product,mem_Ioc,mem_Icc] at h ⊢;have:=h.1.1.2.pos;have:=h.1.2.1.2.pos;exact ⟨by omega,⟨⟨⟨h.1.1,h.1.2.1⟩,by omega⟩,⟨⟨h.1.2.2.1,h.1.2.2.2⟩,by omega⟩⟩⟩) fun ⟨_,_,_,_⟩ _ ⟨_,_,_,_⟩ _ e=>by simp only [Sigma.mk.injEq,Prod.mk.injEq,heq_eq_eq] at e;simp [e]
  rw [card_sigma] at h1;exact (mc h1).trans (le_of_eq (by rw [Nat.cast_sum];exact sc fun _ _=>by rw [card_product,Nat.cast_mul]))
 have:∑ s∈J,r ((s:ℤ)-n)^2<=∑ s∈J,r s^2:=by
  let T:=J.filter (fun s:ℕ=>1<=(s:ℤ)-n∧(s:ℤ)-n<=2*M)
  rw [(sum_subset (show T⊆J from fs) fun s hs ns=>by have:G ((s:ℤ)-n)=∅:=filter_eq_empty_iff.mpr fun q hq e=>(by simp only [mem_product,P,mem_filter,mem_Ioc] at hq;have:=hq.1.2.pos;have:=hq.2.2.pos;exact ns (H hs (by omega)));simp [r,this]).symm,show ∑ s∈T,r ((s:ℤ)-n)^2=∑ u∈T.image (fun s:ℕ=>((s:ℤ)-n).toNat),r u^2 by rw [sum_image fun _ a _ b h=>by have:=O a;have:=O b;omega];exact sc fun s hs=>by have:=O hs;congr 2;exact (Int.toNat_of_nonneg (by omega)).symm]
  exact ss (fun u hu=>by rcases mem_image.mp hu with ⟨s,hs,rfl⟩;have:=O hs;exact mi (by omega) (by omega)) fun _ _ _=>sq_nonneg _
 calc (Q.card:R)<=∑ s∈J,r s^2:=by have:=hc.trans (sl fun s _=>by nlinarith [sq_nonneg (r s-r (s-n))]:∑ s∈J,r s*r (s-n)<=∑ s∈J,(r s^2+r (s-n)^2)/2);rw [<-sum_div,sum_add_distrib] at this;linarith
  _<=∑ s∈J,((10^6:R)*((s:R)/φ s)*M/(log (M:R))^2)^2:=sl fun s hs=>pow_le_pow_left₀ (nn _) (by rw [show G s=(P×ˢP).filter (fun q=>q.1+q.2=s) from filter_congr fun _ _=>by omega];exact sr hM (ic hs).1) 2
  _<=2*(10^12:R)*exp 6*(M:R)^3/(log (M:R))^4:=(le_of_eq (by rw [mul_sum];exact sc fun _ _=>by ring : _=((10^12:R)*(M:R)^2/(log (M:R))^4)*∑ s∈J,((s:R)/φ s)^2)).trans ((ml (st (2*M)) (by positivity)).trans (le_of_eq (by push_cast;ring)))
noncomputable def gRestr (Y₁ n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, if Y₁ ≤ p ∧ p ≤ 2 * Y₁ then ((n.factorization p + 1 : ℕ) : ℝ) else 1
theorem sum_div_sq_restricted_le {Y₁ M : ℕ} (hY₁ : 2 ≤ Y₁) :
    ∑ n ∈ Finset.Icc 1 M, (gRestr Y₁ n) ^ 2 ≤ Real.exp 120 * (M : ℝ) := by
 let I:=(Icc Y₁ (2*Y₁)).filter Z;have hI:∀ p∈I,Z p:=fun _ x=>(O x).2
 let A:=(Icc 1 M).filter (pf ·⊆I);let a n:=∏ p∈(pf n).filter (·∈I),p^fc n p;let b n:=∏ p∈(pf n).filter (·∉I),p^fc n p
 let G d:=∏ p∈I,((fc d p+1:ℕ):R)^2;let u (p k:ℕ):=((k+1:ℕ):R)^2/(p:R)^k;let j n:Σ _:ℕ,ℕ:=⟨a n,b n⟩
 have u0 p k:0<=u p k:=div_nonneg (sq_nonneg _) (pow_nonneg (nn p) k)
 have hg n (hn:n∈Icc 1 M):gRestr Y₁ n^2<=G (a n):=by
  have a0:a n≠0:=(sp I (nz hn)).2.1.ne'
  dsimp [G];rw [prod_pow];refine pow_le_pow_left₀ (prod_nonneg fun _ _=>by split_ifs<;>positivity) ?_ 2
  rw [(prod_subset fs fun p hp h=>if_neg fun hr=>h (H hp (H (mi hr.1 hr.2) (pP hp)))).symm,pc fun p hp=>show (if Y₁<=p∧p<=2*Y₁ then ((fc n p+1:ℕ):R) else 1)=if p∈pf n then ((fc n p+1:ℕ):R) else 1 by rw [if_pos (ic (O (O hp).2).1),if_pos (O hp).1],prod_subset (s₂:=I) (fun _ hp=>(O hp).2) fun _ _ h=>if_neg fun x=>h (H x (by assumption))]
  refine pl (fun _ _=>by split_ifs<;>positivity) fun p hp=>?_
  split_ifs with h
  · exact mc (Nat.add_le_add_right (((hI p hp).pow_dvd_iff_le_factorization a0).mp (dvd_prod_of_mem _ (H h hp))) 1)
  · exact_mod_cast Nat.le_add_left 1 _
 have ht p (hp:p∈I):∑ k∈Icc 1 M,u p k<=24/p:=by
  have:=m2 (hI p hp);let q (m:ℕ):=(2*(m:R)^2+12*m+24)/(p:R)^(m+1)
  have hq K:∑ k∈Icc 1 K,u p k<=24/p-q K:=by
   induction K with | zero=>simp [q] | succ m i=>
    rw [sum_Icc_succ_top (by omega)]
    have:u p (m+1)+q (m+1)<=q m:=by dsimp [u,q];push_cast;rw [pow_succ' (p:R) (m+1),<-div_div,<-add_div,div_le_div_iff_of_pos_right (pow_pos (by linarith) _),<-le_sub_iff_add_le',div_le_iff₀ (by linarith)];nlinarith [sq_nonneg (m:R),nn m]
    linarith
  linarith [hq M,show 0<=q M by dsimp [q];positivity]
 have:∑ p∈I,(1:R)/p<=2:=by
  have:(2:R)<=Y₁:=(by exact_mod_cast hY₁);have:(I.card:R)<=Y₁+1:=by exact_mod_cast (card_filter_le ..).trans (by rw [Nat.card_Icc];omega)
  have h1:=(sl fun p x=>one_div_le_one_div_of_le (by linarith) (mc (ic (O x).1).1):∑ p∈I,(1:R)/p<=∑ _∈I,(1:R)/Y₁)
  rw [sum_const,nsmul_eq_mul,mul_one_div] at h1;exact h1.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
 calc _<=∑ x∈A.sigma (fun d=>Icc 1 (M/d)),G x.1:=((sl hg).trans (sum_image (f:=fun x:Σ _:ℕ,ℕ=>G x.1) (s:=Icc 1 M) (g:=j) fun x h1 y h2 h=>by rw [<-(sp I (nz (co h1))).1,<-(sp I (nz (co h2))).1];exact congrArg₂ (·*·) (congrArg Sigma.fst h) (congrArg Sigma.snd h)).symm.le).trans (ss (s:=(Icc 1 M).image j) (fun x hx=>by rcases mem_image.mp hx with ⟨n,hn,rfl⟩;have ⟨m,ha,hb,h1,_⟩:=sp I (nz hn);exact mem_sigma.mpr ⟨H (mi ha ((ld (ic hn).1 ⟨_,m.symm⟩).trans (ic hn).2)) h1,mi hb (Nat.le_div_iff_mul_le ha|>.mpr (by rw [mul_comm,m];exact (ic hn).2))⟩) fun _ _ _=>prod_nonneg fun _ _=>sq_nonneg _)
  _<=∑ d∈A,((M:R)/d)*G d:=by rw [sum_sigma];exact sl fun d hd=>by dsimp only;rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];exact mr ((le_div_iff₀ (np (ic (O hd).1).1)).mpr (by exact_mod_cast Nat.div_mul_le_self M d)) (prod_nonneg fun _ _=>sq_nonneg _)
  _=M*∑ d∈A,∏ p∈I,u p (fc d p):=by rw [mul_sum];exact sc fun d hd=>by dsimp [G,u];rw [prod_div_distrib,<-pfc (nz (O hd).1) (O hd).2];ring
  _<=M*∏ p∈I,exp (24/(p:R)):=ml ((sf fs (fun _ x=>(O x).2) (fun _=>Icc 0 M) (fun _ hd p hp=>mi (Nat.zero_le _) ((flc (nz (O hd).1) (hI p hp)).trans (ic (O hd).1).2)) u fun _ _ _ _=>u0 _ _).trans (pl (fun _ _=>sum_nonneg fun _ _=>u0 _ _) fun p hp=>by rw [i0,sum_insert (by simp),show u p 0=1 by dsimp [u];norm_num];exact (by linarith [ht p hp]:1+∑ k∈Icc 1 M,u p k<=24/(p:R)+1).trans (add_one_le_exp _))) (nn M)
  _<=exp 120*M:=by rw [<-exp_sum,show ∑ p∈I,24/(p:R)=24*∑ p∈I,(1:R)/p by simp only [div_eq_mul_inv,one_mul,<-mul_sum],mul_comm];gcongr;linarith
end EDP.M02b
end
section
namespace EDP.M03a
noncomputable def eChar (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
lemma norm_eChar (θ : ℝ) : ‖eChar θ‖ = 1 := by rw[eChar];convert Complex.norm_exp_ofReal_mul_I (2*Real.pi*θ) using 2;push_cast;ring
lemma eChar_add (a b : ℝ) : eChar (a + b) = eChar a * eChar b := by dsimp[eChar];rw[<-Complex.exp_add];congr 1;push_cast;ring
lemma eChar_int (n : ℤ) : eChar (n : ℝ) = 1 := by rw[eChar];convert Complex.exp_int_mul_two_pi_mul_I n using 1;push_cast;ring
lemma eChar_neg (θ : ℝ) : eChar (-θ) = star (eChar θ) := by simp[eChar,<-Complex.exp_conj,map_ofNat]
def powVec (k : ℕ) (x : ℤ) (j : Fin k) : ℤ := x ^ (j.1 + 1)
def JCount (s k : ℕ) (A : Finset ℤ) (h : Fin k → ℤ) : ℕ := ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ Fintype.piFinset (fun _ : Fin s => A)).filter (fun p => ∀ j : Fin k, ∑ i : Fin s, powVec k (p.1 i) j - ∑ i : Fin s, powVec k (p.2 i) j = h j)).card
def J (s k N : ℕ) : ℕ := JCount s k (Finset.Ico (0 : ℤ) (N : ℤ)) 0
open Finset Real
noncomputable section
namespace H_
abbrev R:=ℝ
abbrev A:=ℤ
abbrev Z (p:ℕ):=ZMod p
abbrev S:=Finset
abbrev V (n:ℕ):=Fin n->A
abbrev Z_ (n p:ℕ):=Fin n->Z p
abbrev i0 (n:ℕ):=Ico (0:A) n
abbrev U (s:ℕ)(a:S A):=Fintype.piFinset λ_:Fin s=>a
abbrev Pp (p:ℕ):=Fact p.Prime
abbrev zc {q:ℕ}[NeZero q]:=ZMod.stdAddChar (N:=q)
variable {a b c d:R}
abbrev L (h:a<=b)(hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_left h hc
abbrev mR (h:a<=b)(hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_right h hc
abbrev mM (h1:a<=b)(h2:c<=d)(hc:0<=c:=by positivity)(hb:0<=b:=by positivity):=mul_le_mul h1 h2 hc hb
abbrev pL (h:a<=b)(n:ℕ)(ha:0<=a:=by positivity):=pow_le_pow_left₀ ha h n
abbrev rE (h:b<=c)(ha:1<=a:=by norm_num):=rpow_le_rpow_of_exponent_le ha h
abbrev rN:=@rpow_natCast
abbrev rA:=@rpow_add
abbrev rM:=@rpow_mul
abbrev eL:=@exp_le_exp
abbrev eN:=@exp_nat_mul
abbrev lN:=@log_nonneg
abbrev F:=@mem_filter
abbrev P:=@Fintype.mem_piFinset
abbrev I:=@mem_Ico
abbrev mU:=@mem_univ
abbrev mi:=@mem_image
abbrev mo:=@mem_image_of_mem
abbrev mb:=@mem_biUnion
abbrev pc:=@mem_powersetCard
abbrev fs:=@filter_subset
abbrev sL:=@sum_le_sum
abbrev ci:=@card_le_card_of_injOn
abbrev cI:=@card_image_of_injOn
abbrev sT:=@Fintype.sum_sum_type
abbrev nZ:=@Nat.cast_ne_zero
abbrev D:=@congrFun
abbrev cA:=@congrArg
abbrev zD:=@ZMod.intCast_zmod_eq_zero_iff_dvd
abbrev sZ:=@sub_eq_zero
abbrev mA:=@mul_assoc
abbrev mC:=@mul_comm
abbrev sS:=@sum_sub_distrib
abbrev T:=@mul_sum
abbrev pa:=@pow_add
abbrev pm:=@pow_mul
abbrev me:=@Int.mul_ediv_add_emod
abbrev fI:=@Function.Injective
abbrev ml:=@mul_left_cancel₀
abbrev mn:=@Nat.mul_le_mul_right
abbrev ea:=@AddChar.map_add_eq_mul
abbrev W {u v}[AddCommMonoid v]{s:S u}{f g:u->v}(h:∀x∈s,f x=g x):=sum_congr rfl h
abbrev fc {p:ℕ}(a:S A)(b:Z p):=a.filter λz:A=>(z:Z p)=b
abbrev T2 (k:ℕ):R:=((k*(k+1):ℕ):R)/2
abbrev Kf (k:ℕ):R:=k.factorial
abbrev Y (s k:ℕ)(x:V s)(j:Fin k):A:=∑ i,powVec k (x i) j
abbrev K (k r:ℕ):=k^2+2*k+k*r
abbrev Dm (k r:ℕ):R:=((1:R)-1/k)^r*T2 k
lemma Q {q:Prop}(h:q:=by positivity):q:=h
lemma O {q:Prop}(h:q:=by omega):q:=h
lemma B {q:Prop}(h:q:=by linarith):q:=h
lemma G {q:Prop}(h:q:=by norm_num):q:=h
lemma E {q:Prop}(h:q:=by ring):q:=h
lemma M {a b:ℕ}(h:a<=b:=by omega):(a:R)<=b:=Nat.cast_le.2 h
lemma ec {a b:ℕ}(h:(a:R)<=b):a<=b:=Nat.cast_le.1 h
lemma m1 {a:ℕ}(h:1<=a:=by omega):(1:R)<=a:=by exact_mod_cast h
lemma H {a:ℕ}(h:1<=a:=by omega):(0:R)<a:=Nat.cast_pos.2 h
lemma e4 (n:ℕ):(2:R)^n<=exp n:=by simpa[<-eN] using pL (by linarith[add_one_le_exp (1:R)]:(2:R)<=exp 1) n
variable {p k m s r N q:ℕ}
lemma s0:k^2+2*k<=K k r:=Nat.le_add_right _ _
lemma sk:(k:R)^2<=K k r:=by simpa using M ((O:k^2<=k^2+2*k).trans (s0 (r:=r)))
lemma pp [Pp p]:p.Prime:=Fact.out
lemma nz [Pp p]{n:ℕ}(a:0<n)(b:n<p):(n:Z p)≠0:=λh=>Nat.not_dvd_of_pos_of_lt a b ((ZMod.natCast_eq_zero_iff ..).1 h)
lemma zq {x y:A}(a:x∈i0 p)(b:y∈i0 p)(h:(x:Z p)=(y:Z p)):x=y:=by have:=(ZMod.intCast_eq_intCast_iff' ..).1 h;rwa[Int.emod_eq_of_lt (I.1 a).1 (I.1 a).2,Int.emod_eq_of_lt (I.1 b).1 (I.1 b).2] at this
lemma cf {u v}[DecidableEq v](a:S u)(b:S v)(f:u->v)(h1:∀x∈a,f x∈b){n:ℕ}(h2:∀y∈b,(a.filter (f ·=y)).card<=n):a.card<=b.card*n:=by rw[card_eq_sum_ones,<-sum_fiberwise_of_maps_to h1];exact (sL λy h=>by simpa using h2 y h).trans (by simp)
open Polynomial in
lemma cp [Pp p](hp:k<p)(c:Z_ k p)(s:S (Z_ k p))(hs:∀x∈s,fI x/\∀j:Fin k,∑ i,x i^(j.1+1)=c j):s.card<=k.factorial:=by
 classical
 rcases s.eq_empty_or_nonempty with h|⟨z,hz⟩;. simp[h]
 let e:=MvPolynomial.esymm (Fin k) (Z p);let a (u:Z_ k p):=MvPolynomial.aeval (R:=Z p) u;have im x (hx:x∈s) i:∃j,z j=x i:=(by
  have es:∀n,n<=k->a x (e n)=a z (e n):=λn=>by induction n using Nat.strong_induction_on with | h n ih=>intro b;cases n with | zero=>simp[e] | succ n=>have ev u:=cA (a u) (MvPolynomial.mul_esymm_eq_sum _ _ (n+1));simp only[map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at ev;refine ml (nz O (lt_of_le_of_lt b hp)) ((ev x).trans ((cA _ (W λt h=>?_)).trans (ev z).symm));have ⟨u,v⟩:=F.1 h;have:=mem_antidiagonal.1 u;rw[ih t.1 O O];congr 1;simp[MvPolynomial.psum,a];exact (O:t.2=t.2-1+1) ▸ ((hs _ hx).2 ⟨t.2-1,O⟩).trans ((hs _ hz).2 ⟨t.2-1,O⟩).symm
  have pe u:∏ i:Fin k,(X-C (u i))=∑ j∈range (k+1),(-1)^j*(C (a u (e j))*X^(k-j)):=(by simpa[prod_eq_multiset_prod,Multiset.map_map,Function.comp_def,e,a,MvPolynomial.aeval_esymm_eq_multiset_esymm] using Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map u));have q:=cA (·.eval (x i)) ((pe x).trans ((W λj h=>by rw[es j (Nat.lt_succ_iff.1 (mem_range.1 h))]).trans (pe z).symm));simp[eval_prod] at q;have ⟨j,_,eq⟩:=prod_eq_zero_iff.1 (q.symm.trans (prod_eq_zero (mU i) (sub_self _)));exact ⟨j,(sZ.1 eq).symm⟩);choose f hf using im;let h1 (x:s) i:=hf x.1 x.2 i;simpa[Fintype.card_perm] using Fintype.card_le_of_injective (λx:s=>Equiv.ofBijective (f x.1 x.2) (Finite.injective_iff_bijective.1 λi j h=>(hs _ x.2).1 (by rw[<-h1 x i,<-h1 x j,h]))) λx y eq=>Subtype.ext (funext λi=>by rw[<-h1 x i,<-h1 y i,show f x.1 x.2 i=f y.1 y.2 i from cA (· i) eq])
open Polynomial in
lemma ch [Pp p](hp:k<p)(h1:1<=m)(h2:m<k)(r:V k)(hr:fI λi=>(r i:Z p))(c:V k)(s:S (V k))(hs:∀t∈s,t∈U k (i0 p)/\∀j:Fin k,m<=j.1->(p:A)^(m+1)∣∑ i,(r i+(p:A)^m*t i)^(j.1+1)-c j):s.card<=p^m:=by
 classical
 let q:A:=(p:A)^m;let rz i:Z p:=r i;have bm (a b:A)(d:ℕ):(p:A)^(m+1)∣(a+q*b)^(d+1)-a^(d+1)-(d+1:A)*q*a^d*b:=(by induction d with | zero=>simp | succ d ih=>have ⟨w,e⟩:=dvd_add (ih.mul_left (a+q*b)) (dvd_mul_of_dvd_right (by dsimp[q];rw[<-pm];exact pow_dvd_pow _ O:(p:A)^(m+1)∣q^2) ((d+1:A)*a^d*b^2));exact ⟨w,by rw[<-e];push_cast;ring⟩);obtain ⟨u,us,uc⟩:=exists_subset_card_eq (s:=univ.filter (rz ·≠0)) (n:=k-m) (by have:=card_le_one (s:=univ.filter (rz ·=0)).2 λi hi j hj=>hr ((F.1 hi).2.trans (F.1 hj).2.symm);have:=card_filter_add_card_filter_not (s:=(univ:S (Fin k))) (rz ·≠0);simp at *;omega);let v:S (Fin k):=univ\u
 simpa[Fintype.card_piFinset,Int.card_Ico,v,card_sdiff,uc,(O:k-(k-m)=m)] using ci (λ(t:V k)(i:v)=>t i.1) (t:=Fintype.piFinset λ_:v=>i0 p) (λt h=>P.2 λi=>P.1 (hs _ h).1 i.1) λa ha b hb eq=>by
  let d i:Z p:=(a i:Z p)-b i;have dv i (h:i∉u):d i=0:=(by simp[d,D eq ⟨i,mem_sdiff.2 ⟨mU i,h⟩⟩]);have s0 l (hl:l<k-m):∑ i∈u,rz i^(m+l)*d i=0:=(by have e2:(p:A)^(m+1)∣q*(((m+l+1:ℕ):A)*∑ i,r i^(m+l)*(a i-b i)):=(by have ⟨w,e⟩:=dvd_sub (dvd_sub ((hs _ ha).2 ⟨m+l,O⟩ (Nat.le_add_right m l)) ((hs _ hb).2 ⟨m+l,O⟩ (Nat.le_add_right m l))) (dvd_sum (s:=univ) λi _=>dvd_sub (bm (r i) (a i) (m+l)) (bm (r i) (b i) (m+l)));refine ⟨w,?_⟩;rw[T,T,<-e,sub_sub_sub_cancel_right,<-sS,<-sS];exact W λi _=>by push_cast;ring);have z:((m+l+1:ℕ):Z p)*∑ i,rz i^(m+l)*d i=0:=(by have h:=(zD _ p).2 ((mul_dvd_mul_iff_left (pow_ne_zero m (nZ.2 pp.ne_zero))).1 (pow_succ (p:A) m ▸ e2));push_cast at h ⊢;exact h);rw[sum_subset (subset_univ u) λi _ h=>by rw[dv i h,mul_zero]];exact ml (nz O (lt_of_le_of_lt (O:m+l+1<=k) hp)) (z.trans (mul_zero _).symm));refine funext λi=>zq (P.1 (hs _ ha).1 i) (P.1 (hs _ hb).1 i) (sZ.1 (if hi:i∈u then ?_ else dv i hi));let g:Polynomial (Z p):=∏ j∈u.erase i,(X-C (rz j));have hg:g.natDegree<k-m:=(natDegree_prod_le _ _).trans_lt (by simpa[natDegree_X_sub_C,card_erase_of_mem hi,uc] using (O:k-m-1<k-m));exact ml (pow_ne_zero m (F.1 (us hi)).2) (ml (by simp[g,eval_prod,prod_eq_zero_iff,sub_eq_zero];exact λj h _ e=>h (hr e.symm):g.eval (rz i)≠0) (by rw[mul_zero,mul_zero];exact (sum_eq_single (s:=u) (f:=λj=>g.eval (rz j)*(rz j^m*d j)) i (λj hj e=>by rw[eval_prod,prod_eq_zero (mem_erase.2 ⟨e,hj⟩) (by simp),zero_mul]) (absurd hi)).symm.trans (by simp_rw[eval_eq_sum_range' hg,sum_mul];rw[sum_comm];exact sum_eq_zero λl h=>(W (g:=λj=>g.coeff l*(rz j^(m+l)*d j)) λj _=>by rw[pa];ring).trans (by rw[<-T,s0 l (mem_range.1 h),mul_zero]))))
lemma cc [Pp p](hp:k<p)(hk:1<=k)(hN:N<=p^k)(a:A)(c:V k)(t:S (V k))(ht:∀x∈t,x∈U k (i0 N)/\fI (λi=>(x i:Z p))/\∀j:Fin k,(p:A)^(j.1+1)∣∑ i,(x i-a)^(j.1+1)-c j):t.card<=k.factorial*p^(k*(k-1)/2):=by
 classical
 let s n:=(U k (i0 (p^n))).filter λx=>fI (λi=>(x i:Z p))/\∀j:Fin k,(p:A)^min (j.1+1) n∣∑ i,(x i-a)^(j.1+1)-c j;have sh {x y:A}(h:((x-a:A):Z p)=((y-a:A):Z p)):(x:Z p)=(y:Z p):=sub_left_injective (by push_cast at h;exact h)
 have hs n (hn:1<=n):n<=k->(s n).card<=k.factorial*p^(n*(n-1)/2):=by
  induction n,hn using Nat.le_induction with
  | base=>intro _;simp only[s,pow_one,Nat.sub_self,mul_zero,Nat.zero_div,pow_zero,mul_one];refine (cI (f:=λ(x:V k) i=>((x i-a:A):Z p)) λx u y v e=>funext λi=>zq (P.1 (F.1 u).1 i) (P.1 (F.1 v).1 i) (sh (D e i))).symm.trans_le (cp hp (λj=>(c j:Z p)) _ λy h=>?_);obtain ⟨x,g,rfl⟩:=mi.1 h;have ⟨_,i,d⟩:=F.1 g;refine ⟨λ_ _ h=>i (sh h),λj=>?_⟩;have w:=d j;rw[min_eq_right O,pow_one] at w;simpa[sZ] using (zD _ p).2 w
  | succ n hn ih=>
   intro b;let q:A:=(p:A)^n;have p0:0<q:=pow_pos (Nat.cast_pos.2 pp.pos) n;have hm (z:A):((z%q:A):Z p)=(z:Z p):=sZ.1 (by rw[<-Int.cast_sub];exact (zD _ p).2 ((dvd_pow_self (p:A) (O:n≠0)).trans ⟨-(z/q),by linarith[me z q]⟩))
   refine ((cf (s (n+1)) (s n) (λx i=>x i%q) (λx h=>?_) λy hy=>?_).trans (mn _ (ih O))).trans_eq (by rw[mA,<-pa,show (n+1)*(n+1-1)=n*(n-1)+2*n by cases n;omega;simp;ring,Nat.add_mul_div_left _ _ G])
   . have ⟨i,j,d⟩:=F.1 h;refine F.2 ⟨P.2 λl=>I.2 ⟨Int.emod_nonneg _ p0.ne',by push_cast;exact Int.emod_lt_of_pos _ p0⟩,λ_ _ h=>j ((hm _).symm.trans (h.trans (hm _))),λl=>?_⟩;have ⟨u,e⟩:=dvd_add (dvd_sum (s:=univ) λi _=>(pow_dvd_pow (p:A) (min_le_right _ _)).trans (dvd_trans ⟨-(x i/q),by linarith[me (x i) q]⟩ (sub_dvd_pow_sub_pow (x i%q-a) (x i-a) (l.1+1)))) ((pow_dvd_pow (p:A) (O:min (l.1+1) n<=min (l.1+1) (n+1))).trans (d l));exact ⟨u,by rw[sS] at e;linarith⟩
   . refine (cI (f:=λ(x:V k) i=>x i/q) λx u z v e=>funext λi=>Int.ext_ediv_emod (D e i) ((D (F.1 u).2 i:x i%q=y i).trans (D (F.1 v).2 i).symm)).symm.trans_le (ch hp hn O (λi=>y i-a) (λ_ _ h=>(F.1 hy).2.1 (sh h)) c _ λw h=>?_);obtain ⟨x,g,rfl⟩:=mi.1 h;have ⟨g,e⟩:=F.1 g;have ⟨i,_,d⟩:=F.1 g;have hx l:y l-a+(p:A)^n*(x l/q)=x l-a:=(by rw[<-D e l];dsimp[q];linarith[me (x l) q]);exact ⟨P.2 λl=>I.2 ⟨Int.ediv_nonneg (I.1 (P.1 i l)).1 p0.le,Int.ediv_lt_of_lt_mul p0 (by simpa[q,pow_succ'] using (I.1 (P.1 i l)).2)⟩,λl _=>by simpa[min_eq_right O,hx] using d l⟩
 refine (card_le_card λx h=>?_).trans (hs k hk le_rfl);have ⟨u,v,d⟩:=ht x h;exact F.2 ⟨P.2 λi=>I.2 ⟨(I.1 (P.1 u i)).1,(I.1 (P.1 u i)).2.trans_le (by exact_mod_cast hN)⟩,v,λj=>by rw[min_eq_left O];exact d j⟩
abbrev X:=@mem_product
abbrev C {u v}[DecidableEq v](s:S u)(f:u->v):ℕ:=((s×ˢs).filter λp=>f p.1=f p.2).card
lemma eqe {u v w}[DecidableEq w]{a:S u}{b:S v}{f:u->w}{g:v->w}(e:u->v)(h1:∀x∈a,e x∈b)(h2:Set.InjOn e a)(h3:∀x∈a,∀y∈a,f x=f y->g (e x)=g (e y)):C a f<=C b g:=ci (λt=>(e t.1,e t.2)) (λt h=>by have ⟨h,q⟩:=F.1 h;have ⟨i,j⟩:=X.1 h;exact F.2 ⟨X.2 ⟨h1 _ i,h1 _ j⟩,h3 _ i _ j q⟩) λ_ i _ j q=>Prod.ext (h2 (X.1 (F.1 i).1).1 (X.1 (F.1 j).1).1 (cA Prod.fst q)) (h2 (X.1 (F.1 i).1).2 (X.1 (F.1 j).1).2 (cA Prod.snd q))
lemma eS {u}[DecidableEq u][NeZero q](s:S u)(f:u->Z q):zc (∑ i∈s,f i)=∏ i∈s,zc (f i):=by induction s using Finset.induction_on with | empty=>simp | insert _ _ h ih=>rw[sum_insert h,prod_insert h,ea,ih]
lemma cb {u v}[DecidableEq v][AddCommGroup v](a:S u)(b:S v)(f:u->v)(hv:∀x∈a,f x∈b)(g:v):((a×ˢa).filter λw=>f w.1-f w.2=g).card=∑ y∈b,(a.filter (f ·=y)).card*(a.filter (f ·=y-g)).card:=by
 classical
 rw[card_eq_sum_ones,<-sum_fiberwise_of_maps_to (g:=λw:u×u=>f w.1) (t:=b) λw h=>hv w.1 (X.1 (F.1 h).1).1];exact W λy _=>by rw[<-card_eq_sum_ones,<-card_product];congr 1;ext w;simp only[F,X];exact ⟨λ⟨⟨i,e⟩,h⟩=>⟨⟨i.1,h⟩,i.2,by rw[<-h,<-e];abel⟩,λ⟨⟨i,h⟩,j,d⟩=>⟨⟨⟨i,j⟩,by rw[h,d];abel⟩,h⟩⟩
lemma c2 {u v}[DecidableEq v][AddCommGroup v](a:S u)(b:S v)(f:u->v)(hv:∀x∈a,f x∈b):C a f=∑ y∈b,(a.filter (f ·=y)).card^2:=by simpa[C,sZ,sq] using cb a b f hv 0
lemma jc (s k:ℕ)(a:S A)(h:V k):JCount s k a h=((U s a×ˢU s a).filter λw=>Y s k w.1-Y s k w.2=h).card:=by dsimp[JCount,U,Y];congr 1;ext w;simp[funext_iff]
lemma j0 (s k:ℕ)(a:S A):JCount s k a 0=C (U s a) (Y s k):=by rw[jc];congr 1;ext w;simp[sZ]
lemma pf {u v}[Fintype u][CommRing v](a d:v)(x y:u->v)(h:∀j:Fin k,∑ i,x i^(j.1+1)=∑ i,y i^(j.1+1))(j:Fin k):∑ i,(a+d*x i)^(j.1+1)=∑ i,(a+d*y i)^(j.1+1):=by simp_rw[add_comm a,mC d,add_pow,mul_pow,mA];rw[sum_comm,sum_comm (s:=univ)];exact W λr hr=>by rw[<-sum_mul,<-sum_mul];cases r with | zero=>simp | succ r=>have:=mem_range.1 hr;rw[h ⟨r,O⟩]
end H_
open H_
lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (I : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ I, 0 ≤ f i) {m : ℕ} (hm : 1 ≤ m) : (∑ i ∈ I, f i) ^ m ≤ (I.card : ℝ) ^ (m - 1) * ∑ i ∈ I, (f i) ^ m := by have h:=rpow_sum_le_const_mul_sum_rpow_of_nonneg (s:=I) (p:=(m:R)) (m1 hm) hf;rw[show (m:R)-1=((m-1:ℕ):R) by rw[Nat.cast_sub hm,Nat.cast_one]] at h;simpa[rN] using h
lemma JCount_le_zero (s k : ℕ) (A : Finset ℤ) (h : Fin k → ℤ) : JCount s k A h ≤ JCount s k A 0 := by
 classical
 let x:=U s A;let f:=Y s k;let v:=x.image f;let g y:R:=((x.filter (f ·=y)).card:R);have c u:(JCount s k A u:R)=∑ y∈v,g y*g (y-u):=(by rw[jc];dsimp[g];exact_mod_cast cb x v f (λ_ a=>mo f a) u);have t:∑ y∈v,g (y-h)^2<=∑ y∈v,g y^2:=(by rw[(sum_subset (fs (·-h∈v) v) λy a b=>by simp[g,filter_eq_empty_iff.2 λw u e=>b (F.2 ⟨a,mi.2 ⟨w,u,e⟩⟩)]).symm,<-sum_image (f:=λu=>g u^2) λ_ _ _ _ e=>sub_left_injective e];exact sum_le_sum_of_subset_of_nonneg (λu a=>by have ⟨y,b,e⟩:=mi.1 a;exact e ▸ (F.1 b).2) λ_ _ _=>sq_nonneg _);have b:2*∑ y∈v,g y*g (y-h)<=∑ y∈v,g y^2+∑ y∈v,g (y-h)^2:=(by rw[T,<-sum_add_distrib];exact sL λy _=>by nlinarith[sq_nonneg (g y-g (y-h))]);exact ec (by simp only[c h,c 0,sub_zero,<-sq];linarith)
lemma JCount_affine_eq (s k : ℕ) (A : Finset ℤ) (a : ℤ) {d : ℤ} (hd : d ≠ 0) : JCount s k (A.image (fun z => a + d * z)) 0 = JCount s k A 0 := by
 classical
 rw[j0,j0];let h1 {u v:V s}(e:(λi=>a+d*u i)=(λi=>a+d*v i)):u=v:=funext λi=>ml hd (add_left_cancel (D e i));refine (card_nbij (λu=>(λi=>a+d*u.1 i,λi=>a+d*u.2 i)) (λ⟨x,y⟩ h=>by have ⟨u,e⟩:=F.1 h;exact F.2 ⟨X.2 ⟨P.2 λi=>mo _ (P.1 (X.1 u).1 i),P.2 λi=>mo _ (P.1 (X.1 u).2 i)⟩,funext (pf a d x y (D e))⟩) (λ_ _ _ _ e=>Prod.ext (h1 (cA Prod.fst e)) (h1 (cA Prod.snd e))) ?_).symm;rintro ⟨x,y⟩ h;have ⟨u,e⟩:=F.1 h;choose f hf using λi=>mi.1 (P.1 (X.1 u).1 i);choose g hg using λi=>mi.1 (P.1 (X.1 u).2 i);refine ⟨(f,g),F.2 ⟨X.2 ⟨P.2 λi=>(hf i).1,P.2 λi=>(hg i).1⟩,funext λj=>Int.cast_injective (α:=ℚ) ?_⟩,Prod.ext (funext λi=>(hf i).2) (funext λi=>(hg i).2)⟩;have q {z w:ℤ}(h:a+d*z=w):-(a:ℚ)/d+(d:ℚ)⁻¹*(w:ℚ)=(z:ℚ):=(by rw[<-h];push_cast;field_simp[Int.cast_ne_zero.2 hd];ring);simpa[Y,powVec,λi=>q (hf i).2,λi=>q (hg i).2] using pf (-(a:ℚ)/d) (d:ℚ)⁻¹ (λi=>(x i:ℚ)) (λi=>(y i:ℚ)) (λj=>by exact_mod_cast D e j) j
namespace H_
variable {p k m s r N:ℕ}
lemma cq {u v w}[DecidableEq u][DecidableEq v][AddCommGroup v](x y:S u)(i:S w)(f:w->S u)(g:u->v)(hy:y⊆i.biUnion f)(hf:∀j∈i,f j⊆x){b:R}(hb:∀j∈i,(C (f j) g:R)<=b):∑ z∈x.image g,((y.filter (g ·=z)).card:R)^2<=(i.card:R)^2*b:=by have c z:((y.filter (g ·=z)).card:R)<=∑ j∈i,(((f j).filter (g ·=z)).card:R):=(by exact_mod_cast (card_le_card λa h=>by have ⟨j,e,d⟩:=mb.1 (hy (F.1 h).1);exact mb.2 ⟨j,e,F.2 ⟨d,(F.1 h).2⟩⟩).trans card_biUnion_le);refine ((sL λz _=>by simpa using (pL (c z) 2).trans (pow_sum_le_card_mul_sum_pow i _ (λ_ _=>Q) O)).trans_eq ?_).trans ((L (sL hb) (Nat.cast_nonneg i.card)).trans_eq (by simp[sq,mA]));rw[<-T,sum_comm];congr 1;exact W λj h=>by exact_mod_cast (c2 (f j) (x.image g) g λa d=>mo g (hf j h d)).symm
lemma fb {u}{b:ℕ}(h1:1<=b)(i:S (Z p))(a:S A)(x:S u)(g:u->V k)(h2:∀z∈a,(z:Z p)∈i):let f (w:u×V b) j:A:=g w.1 j+Y b k w.2 j;(C (x×ˢU b a) f:R)<=(i.card:R)^(2*b-1)*∑ j∈i,(C (x×ˢU b (fc a j)) f:R):=by
 classical
 intro f;let t:=x×ˢU b a;let m (w:((u×V b)×(u×V b))×Fin k):=(f w.1.1 w.2-f w.1.2 w.2).natAbs;obtain ⟨q,_,hq⟩:∃q:ℕ,0<q/\∀w∈t×ˢt,∀j,|f w.1 j-f w.2 j|<(q:A):=⟨((t×ˢt)×ˢuniv).sup m+1,O,λw h j=>by rw[Int.abs_eq_natAbs];exact_mod_cast Nat.lt_succ_of_le (le_sup (f:=m) (b:=(w,j)) (X.2 ⟨h,mU j⟩))⟩;have:NeZero q:=⟨O⟩;let c1 (z:Z_ k q):=∑ w∈x,zc (∑ j,z j*(g w j:Z q));let c2 d (z:Z_ k q):=∑ w∈d,zc (∑ j,z j*(powVec k w j:Z q))
 have h d (hd:d⊆a):(C (x×ˢU b d) f:R)=((q:R)^k)⁻¹*∑ z:Z_ k q,‖c1 z‖^2*‖c2 d z‖^(2*b):=by
  let s:=x×ˢU b d;have m:s⊆t:=product_subset_product_right λw h=>P.2 λj=>hd (P.1 h j)
  have hf z:∑ w∈s,zc (∑ j,z j*(f w j:Z q))=c1 z*(c2 d z)^b:=(by rw[sum_product,sum_pow',sum_mul];exact W λw _=>by rw[T];exact W λy _=>by rw[<-eS,<-ea,sum_comm (s:=univ),<-sum_add_distrib];congr 1;exact W λj _=>by dsimp[f,Y];rw[<-T];push_cast;ring)
  refine Complex.ofReal_injective ?_;push_cast;rw[W (g:=λz=>∑ w∈s×ˢs,zc (∑ j,z j*((f w.1 j-f w.2 j:A):Z q))) λz _=>by rw[show (‖c1 z‖:ℂ)^2*(‖c2 d z‖:ℂ)^(2*b)=‖∑ w∈s,zc (∑ j,z j*(f w j:Z q))‖^2 by rw[hf,norm_mul,norm_pow];push_cast;rw[mul_pow,<-pm,mC b 2],<-Complex.mul_conj',map_sum,sum_mul,sum_product (s:=s)];exact W λw _=>by rw[T];exact W λy _=>by rw[AddChar.starComp_apply (by rw[ZMod.ringChar_zmod_n];exact NeZero.pos q),AddChar.inv_apply,<-ea,<-sum_neg_distrib,<-sum_add_distrib];congr 1;exact W λj _=>by push_cast;ring,sum_comm]
  rw[W (g:=λw=>if f w.1=f w.2 then (q:ℂ)^k else 0) λw hw=>by
   simp_rw[eS];rw[<-Fintype.prod_sum λj o=>zc (o*((f w.1 j-f w.2 j:A):Z q))];simp_rw[AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)];by_cases z:f w.1=f w.2
   . rw[z];simp[ZMod.card]
   . rw[if_neg z];obtain ⟨j,hj⟩:=Function.ne_iff.1 z;exact prod_eq_zero (mU j) (by rw[if_neg λe=>hj (sZ.1 (Int.eq_zero_of_abs_lt_dvd ((zD _ q).1 e) (hq w (X.2 ⟨m (X.1 hw).1,m (X.1 hw).2⟩) j)))];simp),<-sum_filter,sum_const,nsmul_eq_mul,mC (C s f:ℂ)]
  exact (inv_mul_cancel_left₀ (pow_ne_zero k (nZ.2 (NeZero.ne q))) _).symm
 rw[h a subset_rfl];refine (L (sL λz _=>?_)).trans_eq (by rw[<-T,<-mA,mC (((q:R)^k)⁻¹),mA,sum_comm,T];congr 1;exact W λj _=>(h _ (fs _ _)).symm);let c3 (j:Z p):=c2 (fc a j) z;rw[show c2 a z=∑ j∈i,c3 j from (sum_fiberwise_of_maps_to h2 _).symm,<-T];simpa[mA,mC (‖c1 z‖^2)] using L ((pL (norm_sum_le i c3) (2*b)).trans (pow_sum_le_card_mul_sum_pow i _ (λ_ _=>norm_nonneg _) O)) (sq_nonneg ‖c1 z‖)
lemma ks [Pp p](hk:2<=k)(hs:k+1<=s)(hp:k<p)(h2:N<=p^k):(J s k N:R)<=2*(p:R)^(2*k)*(k:R)^(2*s)*(J s k (N/p+1):R)+2*(s:R)^(2*k)*Kf k*(N:R)^k*(p:R)^(2*s-2*k+k*(k-1)/2)*(J (s-k) k (N/p+1):R):=by
 classical
 let a:=i0 N;let x:=U s a;let f:=Y s k;let v:=x.image f;let m:=N/p+1;have hp0:0<p:=pp.pos;let im (w:V s):=univ.image λi:Fin s=>(w i:Z p);let g w:=k<=(im w).card;let u:=x.filter g;let d:=x.filter (¬g ·);let c (w:S (V s)) y:R:=((w.filter (f ·=y)).card:R);have cl n (b:Z p):JCount n k (fc a b) 0<=J n k m:=(by dsimp[J];rw[<-JCount_affine_eq n k (i0 m) b.val (d:=p) (nZ.2 hp0.ne'),j0,j0];refine eqe id (λw h=>P.2 λi=>?_) (Set.injOn_id _) λ_ _ _ _=>id;have ⟨u1,v1⟩:=F.1 (P.1 h i);have ⟨_,_⟩:=I.1 u1;have ⟨q,e⟩:=(zD (w i-b.val) p).1 (by push_cast;simp[v1]);have:=ZMod.val_lt b;have:=Nat.lt_mul_div_succ N hp0;exact mi.2 ⟨q,I.2 ⟨by nlinarith,by dsimp[m];nlinarith⟩,by dsimp;linarith⟩)
 refine le_trans (b:=2*∑ y∈v,c d y^2+2*∑ y∈v,c u y^2) ?_ (add_le_add ?_ ?_)
 . rw[show (J s k N:R)=∑ y∈v,c x y^2 by dsimp[J,c];rw[j0];exact_mod_cast c2 x v f λw h=>mo f h,T,T,<-sum_add_distrib];refine sL λy _=>?_;rw[show c x y=c u y+c d y by dsimp[c,u,d];exact_mod_cast (card_filter_add_card_filter_not (s:=x.filter (f ·=y)) g).symm.trans (by simp only[filter_filter,and_comm])];nlinarith[sq_nonneg (c u y-c d y)]
 . rw[mA,mA];refine L ?_;let t:=(univ:S (Z p)).powersetCard (k-1);let q (w:S (Z p)):=a.filter λz:A=>(z:Z p)∈w;refine ((cq x d t (λw=>U s (q w)) f (λw h=>by have ⟨i,j⟩:=F.1 h;obtain ⟨o,e,l⟩:=exists_superset_card_eq (by dsimp[g] at j;omega:(im w).card<=k-1) (by simp;omega);exact mb.2 ⟨o,pc.2 ⟨subset_univ o,l⟩,P.2 λl=>F.2 ⟨P.1 i l,e (mo _ (mU l))⟩⟩) (λw _ z h=>P.2 λl=>(F.1 (P.1 h l)).1) (b:=(k:R)^(2*s)*(J s k m:R)) λw hw=>?_).trans (mR (pL (by simpa[t] using M ((Nat.choose_le_pow p (k-1)).trans (Nat.pow_le_pow_right hp0 O)):(t.card:R)<=(p:R)^k) 2))).trans_eq (by rw[<-pm,mC k 2]);refine ((M (eqe ((),·) (λz h=>X.2 ⟨mU _,h⟩) (λ_ _ _ _=>cA Prod.snd) λ_ _ _ _ e=>funext λj=>by simp;exact D e j)).trans ((fb (b:=s) (k:=k) O w (q w) (univ:S Unit) 0 λz h=>(F.1 h).2).trans (L (sL (g:=λ_=>(J s k m:R)) λb _=>M ((eqe (g:=f) (b:=U s (fc a b)) Prod.snd (λz h=>P.2 λi=>F.2 ⟨(F.1 (F.1 (P.1 (X.1 h).2 i)).1).1,(F.1 (P.1 (X.1 h).2 i)).2⟩) (λ_ _ _ _=>Prod.ext rfl) λ_ _ _ _ e=>funext λj=>by simpa using D e j).trans (j0 s k _ ▸ cl s b)))))).trans ?_;simp[(pc.1 hw).2];rw[<-mA,<-pow_succ,(O:2*s-1+1=2*s)];exact mR (pL (M O) (2*s))
 . rw[mA,mA,mA,mA];refine L ?_;let t:=(univ:S (Fin s)).powersetCard k;let w (i:S (Fin s)):=x.filter λz=>Set.InjOn (λl=>(z l:Z p)) i;let y:=(U k a).filter λz=>fI λi=>(z i:Z p);let f2 (z:V k×V (s-k)) j:A:=Y k k z.1 j+Y (s-k) k z.2 j
   refine ((cq x u t w f (λz h=>by have ⟨i,j⟩:=F.1 h;obtain ⟨o,e,l⟩:=exists_subset_card_eq j;have:Nonempty (Fin s):=⟨⟨0,O⟩⟩;let gi:=Function.invFun λl:Fin s=>(z l:Z p);have q {b}(hb:b∈o):(z (gi b):Z p)=b:=Function.invFun_eq (let ⟨l,_,eq⟩:=mi.1 (e hb);⟨l,eq⟩);exact mb.2 ⟨o.image gi,pc.2 ⟨subset_univ _,by rw[cI (λ_ h1 _ h2 eq=>by rw[<-q h1,<-q h2,eq]),l]⟩,F.2 ⟨i,λ_ h1 _ h2 eq=>by obtain ⟨_,ha,rfl⟩:=mi.1 h1;obtain ⟨_,hb,rfl⟩:=mi.1 h2;exact cA gi ((q ha).symm.trans (eq.trans (q hb)))⟩⟩) (λi _=>fs _ _) (b:=(C (y×ˢU (s-k) a) f2:R)) λi hi=>?_).trans (mM (pL (by simpa[t] using M (Nat.choose_le_pow s k):(t.card:R)<=(s:R)^k) 2) ?_)).trans_eq (by rw[<-pm,mC k 2])
   . norm_cast;let e1:Fin k≃i:=(Fintype.equivFinOfCardEq (by simp[(pc.1 hi).2])).symm;let e2:Fin (s-k)≃{z:Fin s//z∉i}:=(Fintype.equivFinOfCardEq (by simp[Fintype.card_subtype_compl,(pc.1 hi).2])).symm;let e:=(e1.sumCongr e2).trans (Equiv.sumCompl (·∈i));let sp (z:V s):=(λl=>z (e (Sum.inl l)),λl=>z (e (Sum.inr l)));exact eqe sp (λz h=>by have ⟨i1,j1⟩:=F.1 h;exact X.2 ⟨F.2 ⟨P.2 λl=>P.1 i1 _,λ_ _ h=>e1.injective (Subtype.ext (j1 (e1 _).2 (e1 _).2 h))⟩,P.2 λl=>P.1 i1 _⟩) (λ_ _ _ _ h=>funext λl=>by rw[<-e.apply_symm_apply l];cases e.symm l with | inl j=>exact D (cA Prod.fst h) j | inr j=>exact D (cA Prod.snd h) j) λ_ _ _ _ h=>funext λj=>by have q o:f2 (sp o) j=f o j:=(sT _).symm.trans (Fintype.sum_equiv e _ (λl=>powVec k (o l) j) λ_=>rfl);rw[q,q,D h j]
   . refine (fb (b:=s-k) (k:=k) O (univ:S (Z p)) a y (Y k k) λ_ _=>mU _).trans ((L (sL (g:=λ_=>Kf k*(N:R)^k*(p:R)^(k*(k-1)/2)*(J (s-k) k m:R)) λb _=>?_)).trans_eq ?_)
     . let b1:A:=b.val;let b0:=fc a b;let w0:=y×ˢU (s-k) b0;let s0:=(w0×ˢw0).filter λe=>f2 e.1=f2 e.2;let q0 (z:V k)(j:Fin k):A:=∑ i,(z i-b1)^(j.1+1);let g0:=(y×ˢy).filter λe=>∀j:Fin k,(p:A)^(j.1+1)∣q0 e.1 j-q0 e.2 j
       refine (M ((cf (n:=J (s-k) k m) s0 g0 (λe=>(e.1.1,e.2.1)) ?_ ?_).trans (mn _ ((cf g0 y Prod.snd (λe h=>(X.1 (F.1 h).1).2) λz _=>(cI (f:=Prod.fst) λ_ h1 _ h2 e=>Prod.ext e ((F.1 h1).2.trans (F.1 h2).2.symm)).symm.trans_le (cc hp O h2 b1 (q0 z) _ λo h=>by obtain ⟨⟨_,_⟩,g1,rfl⟩:=mi.1 h;obtain ⟨g2,rfl⟩:=F.1 g1;have ⟨u1,d1⟩:=F.1 g2;have ⟨a1,b1⟩:=F.1 (X.1 u1).1;exact ⟨a1,b1,d1⟩)).trans (mn _ ((card_filter_le ..).trans_eq (by simp[a,Int.card_Ico]:_=N^k))))))).trans_eq (by dsimp[Kf];push_cast;ring)
       . rintro ⟨⟨x1,u1⟩,y1,v1⟩ h;simp only[s0,w0,F,X] at h;refine F.2 ⟨X.2 ⟨h.1.1.1,h.1.2.1⟩,λj=>?_⟩;have e:=pf (-b1) 1 (Sum.elim x1 u1) (Sum.elim y1 v1) (λj'=>by simpa[sT,f2,Y,powVec] using D h.2 j') j;simp[neg_add_eq_sub] at e;have d1 {o}(ho:o∈U (s-k) b0) i:=pow_dvd_pow_of_dvd ((zD (o i-b1) p).1 (by dsimp[b1];push_cast;simp[(F.1 (P.1 ho i)).2])) (j.1+1);have ⟨z1,hz⟩:=dvd_sum (s:=univ) λi _=>dvd_sub (d1 h.1.2.2 i) (d1 h.1.1.2 i);exact ⟨z1,by dsimp[q0];rw[<-hz,sS];linarith⟩
       . rintro ⟨x1,y1⟩ _;let h0:=Y k k y1-Y k k x1;refine le_trans ?_ ((JCount_le_zero _ _ _ h0).trans (cl _ b));rw[jc];refine ci (λe=>(e.1.2,e.2.2)) ?_ ?_
         . rintro ⟨⟨_,u1⟩,_,v1⟩ h;simp only[mem_coe,s0,w0,F,X,Prod.mk.injEq] at h;rcases h with ⟨⟨⟨⟨_,u1⟩,_,v1⟩,e⟩,rfl,rfl⟩;exact F.2 ⟨X.2 ⟨u1,v1⟩,funext λj=>by have:=D e j;dsimp[f2,h0] at *;linarith⟩
         . rintro ⟨⟨_,_⟩,_,_⟩ h1 ⟨⟨_,_⟩,_,_⟩ h2 e;obtain ⟨_,u1⟩:=F.1 h1;obtain ⟨_,v1⟩:=F.1 h2;cases u1.trans v1.symm;cases e;rfl
     . simp;rw[show 2*s-2*k+k*(k-1)/2=2*(s-k)-1+1+k*(k-1)/2 from O,pa,pow_succ];ring
lemma vm (hk:2<=k)(r z:ℕ)(hN:1<=N)(hz:K k r<=z):(J (K k r) k N:R)<=exp (8*((r:R)+k)*(z:R)*(log z+1))*(N:R)^((2*K k r:R)-T2 k+Dm k r):=by
 let t:R:=k;have k0:0<t:=H;have k2:2<=t:=M hk;have hm:(0:R)<=1-1/t:=(by linarith[div_le_one_of_le₀ (B:1<=t) k0.le]);have kk:T2 k<=t^2:=(by dsimp[T2,t];push_cast;nlinarith only[k2]);have tv n m:(J n k m:R)<=(m:R)^(2*n):=(by exact_mod_cast (card_le_card (fs _ _)).trans_eq (by simp[Int.card_Ico,<-pa,two_mul]))
 induction r generalizing N with
 | zero=>have:1<=z:=(O:1<=k^2+2*k).trans (s0.trans hz);have:0<=log z:=lN (m1 this);rw[Dm,pow_zero,one_mul,sub_add_cancel,<-Nat.cast_ofNat (n:=2),<-Nat.cast_mul,rN];exact (tv _ N).trans ((one_mul _).symm.trans_le (mR (one_le_exp Q)))
 | succ r ih=>
  induction N using Nat.strong_induction_on with | h N iN=>
  let s:=K k (r+1);let s':=K k r;let d:=Dm k (r+1);let d':=Dm k r;let y:R:=N;let a:=(2*s:R)-T2 k+d;let a':=(2*s':R)-T2 k+d';let c:=exp (8*(((r+1:ℕ):R)+k)*(z:R)*(log z+1));let c':=exp (8*((r:R)+k)*(z:R)*(log z+1));have a0:k^2+2*k<=s:=s0;have z1:1<=z:=(O:1<=s).trans hz;have z2:(k:R)^2<=z:=(sk (r:=r+1)).trans (M hz);have l0:0<=log z:=lN (m1 z1);have y0:0<y:=H;have y1:1<=y:=m1 hN;have d0:0<=d:=mul_nonneg (pow_nonneg hm _) Q;have d0':0<=d':=mul_nonneg (pow_nonneg hm _) Q;have d1:d'<=T2 k:=mul_le_of_le_one_left Q (pow_le_one₀ hm (by linarith[div_pos one_pos k0]))
  by_cases hs:N<(16*k^2)^k
  . have l:log y<=t*(4+log z):=(log_le_log y0 ((by dsimp[y,t];exact_mod_cast hs.le:y<=(16*t^2)^k).trans (pL (mM ((G:(16:R)=2^4).trans_le (e4 4)) z2) k))).trans_eq (by rw[log_pow,log_mul (exp_pos _).ne' (H z1).ne',log_exp];push_cast;rfl);refine (tv s N).trans (((by rw[<-rN];exact rE (by dsimp[a];push_cast;linarith) y1:y^(2*s)<=y^(T2 k+a)).trans_eq (rA y0 ..)).trans (mR ?_));rw[rpow_def_of_pos y0];exact eL.2 ((mM l kk).trans ((E:_=t^3*(4+log z)).trans_le ((mM ((E:t^3=t*t^2).trans_le (mM (le_add_of_nonneg_left Q:t<=((r+1:ℕ):R)+t) z2)) (by linarith:4+log z<=8*(log z+1))).trans_eq E)))
  . push Not at hs;let q:=y^(1/t);let n:=Nat.ceil q;have qk:q^k=y:=(rN q k).symm.trans ((rM y0.le ..).symm.trans (by rw[one_div_mul_cancel k0.ne',rpow_one]));have nq:(16*t^2:R)<=q:=le_of_pow_le_pow_left₀ (O:k≠0) Q (by rw[qk];dsimp[y,t];exact_mod_cast hs);have hn:16*k^2<=n:=ec (by dsimp[n,t] at *;push_cast;exact nq.trans (Nat.le_ceil _));obtain ⟨p,hp,p1,p2⟩:=Nat.exists_prime_lt_and_le_two_mul n (by nlinarith only[hk,hn]);have:Pp p:=⟨hp⟩;have p6:16*k^2<=p:=hn.trans p1.le;have p3:2*k<=p:=(by nlinarith only[hk,p6]);let m:=N/p+1;let e:=2*s'+k*(k-1)/2;let u:R:=p;let w:R:=m;have u0:0<u:=H hp.pos;have np:N<=p^k:=ec (by push_cast;change y<=u^k;rw[<-qk];exact pL ((Nat.le_ceil q).trans (M p1.le)) k);have p4:u<=4*q:=(by have:=Nat.ceil_lt_add_one (Q:0<=q);have h:=M p2;push_cast at h;nlinarith only[this,h,k2,nq]);have pn:p<=N:=ec (by change u<=y;rw[<-qk];have:4<=q:=(by nlinarith only[k2,nq]);exact (p4.trans (by nlinarith only[this]:4*q<=q^2)).trans (pow_le_pow_right₀ (B:1<=q) hk));have dm:=Nat.div_mul_le_self N p;have lt:m<N:=(by dsimp[m];nlinarith only[dm,(O:3<=p),pn]);have w2:w<=2*y/u:=(le_div_iff₀ u0).2 (by dsimp[w,u,y];exact_mod_cast (by dsimp[m];nlinarith only[dm,pn]:m*p<=2*N));have st:=ks (s:=s) hk O O np;have j1:s-k=s':=(by dsimp[s,s',K];rw[Nat.mul_succ];omega);have j2:2*s-2*k=2*s':=O;rw[j1,j2] at st
    refine st.trans ((add_le_add (b:=(1/2:R)*(c*y^a)) (d:=(1/2:R)*(c*y^a)) ?_ ?_).trans_eq E)
    . have ha:(s:R)+2*t<=a:=(by have:t^2+2*t<=s:=(by dsimp[t];exact_mod_cast a0);dsimp[a];linarith);have nr:w^a<=(2/u)^(s+2*k)*y^a:=((rpow_le_rpow Q w2 (by linarith[(Q:(0:R)<=(s:R)+2*t)])).trans_eq (by rw[<-div_mul_eq_mul_div,mul_rpow Q y0.le])).trans (mR (by rw[<-rN];exact rpow_le_rpow_of_exponent_ge (div_pos G u0) ((div_le_one u0).2 (M hp.two_le)) (by dsimp[t] at ha;push_cast;linarith)));have f:4*t^2/u<=1/4:=(div_le_div_iff₀ u0 G).2 (by have h:=M p6;dsimp[t,u];push_cast at h;linarith);have co:2*u^(2*k)*t^(2*s)*(2/u)^(s+2*k)<=1/2:=((by simp only[pa,div_pow];field_simp[u0.ne']:_=2*(2:R)^(2*k)*(t^(2*s)*(2/u)^s)).trans_le (mR (L (pow_le_pow_right₀ G (O:2*k<=s))))).trans ((by rw[pm,<-mul_pow,mA (2:R),<-mul_pow];congr 2;ring:_=2*(4*t^2/u)^s).trans_le ((L ((pL f s).trans (pow_le_pow_of_le_one G G (m:=1) O))).trans_eq G));exact (L ((iN m lt (Nat.succ_pos _)).trans (L nr))).trans ((E:_=(2*u^(2*k)*t^(2*s)*(2/u)^(s+2*k))*(c*y^a)).trans_le (mR co))
    . let b0:=2*(s:R)^(2*k)*Kf k;let b1:=(2:R)^(2*s');let b2:=(4:R)^(k^2);have z3:s'<=z:=(by rw[<-j1];exact Nat.sub_le s k:s'<=s).trans hz;have zk:k<=z:=(O:k<=s).trans hz;change b0*y^k*u^e*(J s' k m:R)<=(1/2:R)*(c*y^a);have nr:w^a'<=b1*y^a'*u^(-a'):=(by have h1:=rpow_le_rpow Q w2 (by have:=sk (k:=k) (r:=r);dsimp[a',s',t] at *;linarith:0<=a');rw[mul_div_assoc,mul_rpow G Q,div_rpow y0.le Q,div_eq_mul_inv,<-rpow_neg Q] at h1;exact h1.trans ((mR ((rE (by dsimp[a'];push_cast;linarith)).trans_eq (rN 2 (2*s')))).trans_eq E));have pe:(e:R)-a'=t^2-d':=(by have h1:=Nat.cast_div (K:=R) (Even.two_dvd (Nat.even_mul_pred_self k)) G;dsimp[e,a',T2,t];rw[Nat.cast_add,h1,Nat.cast_mul k,Nat.cast_sub O];push_cast;ring);have pb:u^e*u^(-a')<=b2*y^(t-d'/t):=(by rw[<-rN,<-rA u0,<-sub_eq_add_neg,pe];have h1:=rpow_le_rpow Q p4 (by linarith:(0:R)<=t^2-d');rw[mul_rpow G Q,<-rM y0.le,show 1/t*(t^2-d')=t-d'/t by field_simp[k0.ne']] at h1;exact h1.trans (mR ((rE (by push_cast;linarith)).trans_eq (rN 4 (k^2)))));have ne:y^k*y^a'*y^(t-d'/t)=y^a:=(by rw[<-rN,<-rA y0,<-rA y0];congr 1;have h1:(s:R)=s'+t:=(by dsimp[t,s,s',K];push_cast;ring);have h2:d=(1-1/t)*d':=(by dsimp[d,d',Dm];rw[pow_succ'];ring);dsimp[a,a'];rw[h1,h2];field_simp[k0.ne'];ring)
      have hc:2*b0*b1*b2*c'<=c:=by
       refine ((by dsimp[b0];ring:_=((s:R)^(2*k)*Kf k)*(4*b1*b2)*c').trans_le (mR (mM (b:=exp ((3*k:ℕ)*log z)) (d:=exp ((2+2*s'+2*k^2:ℕ):R)) ?_ ?_))).trans ?_
       . exact (mM (pL (M hz) (2*k)) ((by dsimp[Kf,t];exact_mod_cast Nat.factorial_le_pow k:Kf k<=t^k).trans (pL (M zk) k))).trans_eq (by rw[<-pa,show 2*k+k=3*k from O,eN,exp_log (H z1)])
       . exact ((by dsimp[b1,b2];rw[(G:(4:R)=2^2),<-pm,<-pa,<-pa]:_=(2:R)^(2+2*s'+2*k^2)).trans_le (e4 _))
       . rw[<-exp_add,<-exp_add];refine eL.2 ?_;push_cast;linarith only[mR (L (M zk) (c:=3)) l0,z2,(Q:0<=(z:R)*log z),m1 z1,M z3,(E:8*((r:R)+1+k)*z*(log z+1)=8*((r:R)+k)*z*(log z+1)+8*z*log z+8*z)]
      exact (L ((ih (Nat.succ_pos _) z3:(J s' k m:R)<=c'*w^a').trans (L nr))).trans ((E:_=(b0*c'*b1*y^k*y^a')*(u^e*u^(-a'))).trans_le ((L pb).trans ((E:_=(1/2:R)*((2*b0*b1*b2*c')*(y^k*y^a'*y^(t-d'/t)))).trans_le (L (by rw[ne];exact mR hc)))))
end H_
theorem vinogradov_mvt_delta_one {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) : let r : ℕ := Nat.ceil (2 * (k : ℝ) * Real.log (k : ℝ)); let s : ℕ := k ^ 2 + 2 * k + k * r; (s : ℝ) ≤ 4 * (k : ℝ) ^ 2 * (Real.log (k : ℝ) + 2) ∧ (J s k N : ℝ) ≤ Real.exp (500 * (k : ℝ) ^ 3 * (Real.log (k : ℝ) + 4) ^ 3) * (N : ℝ) ^ ((2 * s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 + 1) := by
 intro r s;let t:R:=k;have a:0<t:=H;have b:2<=t:=M hk;have c:0<=log t:=lN B;have a0:k^2+2*k<=s:=s0;have d:2*t*log t<=r:=Nat.le_ceil _;have e:(r:R)<=2*t*log t+1:=(Nat.ceil_lt_add_one Q).le;have f:(s:R)<=4*t^2*(log t+2):=(by dsimp[s,t];push_cast;nlinarith only[e,b,c]);refine ⟨f,?_⟩;have g:Dm k r<=1:=(mM (((pL (by linarith[add_one_le_exp (-(1/t))]:(1:R)-1/t<=exp (-(1/t))) r (by linarith[div_le_one_of_le₀ (B:1<=t) a.le])).trans_eq (by rw[<-eN];congr 1;ring)).trans ((eL.2 (neg_le_neg (show 2*log t<=(r:R)/t from (le_div_iff₀ a).2 B))).trans_eq (by rw[exp_neg,(G:(2:R)=((2:ℕ):R)),<-log_pow,exp_log Q]))) (by dsimp[T2,t];push_cast;nlinarith only[b]:T2 k<=t^2)).trans_eq (inv_mul_cancel₀ Q);have l:log s+1<=3*(log t+4):=(by have h1:=(log_le_log (H O) (f.trans ((L (by linarith[log_le_sub_one_of_pos a]:log t+2<=2*t)).trans ((E:_=t^3*8).trans_le (L ((G:(8:R)=2^3).trans_le (e4 3))))))).trans_eq (by rw[log_mul Q (exp_pos _).ne',log_pow,log_exp]);push_cast at h1;linarith);exact (vm hk r s hN le_rfl).trans (mM (eL.2 (by have h1:=mM (mM (by nlinarith only[e,b]:(r:R)+t<=2*t*(log t+4)) (by nlinarith only[f,b]:(s:R)<=4*t^2*(log t+4))) l (by linarith[lN (m1 (O:1<=s))]);nlinarith only[h1,(Q:0<=t^3*(log t+4)^3)])) (rE (by dsimp[T2,s,Dm] at *;linarith) (m1 hN)))
end
end EDP.M03a
end
section
open Finset Real MeasureTheory Filter intervalIntegral
open EDP.M03a (eChar norm_eChar eChar_add eChar_int eChar_neg powVec JCount J pow_sum_le_card_mul_sum_pow JCount_le_zero JCount_affine_eq vinogradov_mvt_delta_one)
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
open _root_.Nat hiding log mul_le_mul add_le_add div_pos log_pow div_le_self zero_le card_univ mul_pos pow_pos
open Complex hiding exp log log_exp sin exp_add exp_neg exp_nat_mul log_mul
namespace EDP.M03b
noncomputable section
namespace B_
abbrev R:=ℝ
abbrev K:=ℂ
abbrev A:=eChar
abbrev uC:=@Set.uIcc_of_le
abbrev uO:=@Set.uIoc_of_le
abbrev CO:=@ContinuousOn
abbrev cE:=Complex.exp
abbrev D:=@Finset.range
abbrev N (M:ℕ):Finset ℤ:=Icc (-(M:ℤ)) M
abbrev gs (M:ℕ)(x:R):=‖∑ l∈N M,A (x*l)‖
abbrev bs (M:ℕ)(b:R):=∑ u∈N M,gs M (b*u)
abbrev bS {k:ℕ}(U:ℕ)(b:Fin k->R):=∑ u∈Ico (0:ℤ) U,∑ v∈Ico (0:ℤ) U,A (∑ j,b j*(u:R)^(j.1+1)*(v:R)^(j.1+1))
abbrev vkF (t z:R)(i:ℕ):=(-1:R)^(i+1)*t/(2*π*((i+1:ℕ):R)*z^(i+1))
abbrev vS (k U:ℕ)(t z:R):=bS U (λj:Fin k=>vkF t z j.1)
abbrev ip (x t:R):=(x:K)^(-(I*t))
abbrev pt (s t:R):=(s:K)+I*t
abbrev F (m:ℕ)(a:R)(s:K):=(((m:R)+a:R):K)^(-s)
abbrev B2 (x:R):=(((x^2-x)/2:R):K)
abbrev tI (a:R)(M n:ℕ)(s:K):=∫ x in (0:R)..1,B2 x*((((M+n:ℕ):R)+a+x:R):K)^(-(s+2))
abbrev tl (a:R)(M:ℕ)(s:K):=(((M:R)+a:R):K)^(1-s)/(s-1)+(1/2:K)*F M a s-s*(s+1)*∑' n,tI a M n s
abbrev W {α β}[AddCommMonoid β]{s:Finset α}{f g:α->β}(h:∀x∈s,f x=g x):=sum_congr rfl h
abbrev sL:=@sum_le_sum
abbrev Z:=@le_trans
abbrev P:=@le_of_le_of_eq
abbrev tL:=@le_of_eq_of_le
abbrev n0:=@norm_nonneg
abbrev nM:=@norm_mul
abbrev nA:=@norm_add_le
abbrev nE:=@norm_eq_abs
abbrev lL:=@log_le_log
abbrev l0:=@log_nonneg
abbrev eL:=@exp_le_exp
abbrev eP:=@exp_pos
abbrev e1:=@one_le_exp
abbrev eA:=@exp_add
abbrev aE:=@add_one_le_exp
abbrev rN:=@rpow_nonneg
abbrev rP:=@rpow_pos_of_pos
abbrev rD:=@rpow_def_of_pos
abbrev rA:=@rpow_le_rpow_of_nonpos
abbrev rM:=@rpow_mul
abbrev rT:=@rpow_natCast
abbrev r1:=@rpow_one
abbrev rG:=@rpow_neg
abbrev rI':=@rpow_neg_one
abbrev eM:=@exp_nat_mul
abbrev mP:=@mul_pow
abbrev pM:=@pow_mul
abbrev mA:=@mul_assoc
abbrev mK:=@mul_comm
abbrev mL':=@mul_left_comm
abbrev m1:=@mul_one
abbrev T:=@mul_sum
abbrev dL:=@div_le_iff₀
abbrev lD:=@le_div_iff₀
abbrev aN:=@abs_of_nonneg
abbrev aP:=@abs_of_pos
abbrev a_:=@abs_neg
abbrev aM:=@abs_mul
abbrev aL:=@abs_le
abbrev oN:=@ofReal_ne_zero
abbrev oN_:=@ofReal_natCast
abbrev cA:=@congrArg
abbrev mI:=@mem_Icc
abbrev mF:=@mem_filter
abbrev mN:=@mem_range
abbrev mO:=@mem_Ioc
abbrev cL:=@ceil_lt_add_one
abbrev lM:=@le_mul_of_one_le_left
abbrev sS:=@sum_range_succ
abbrev pO:=@le_of_pow_le_pow_left₀
abbrev S_:=@Summable.of_nonneg_of_le
abbrev tC:=@tendsto_const_nhds
abbrev hI:=@hasDerivAt_id
abbrev mC:=@mul_cpow_ofReal_nonneg
abbrev a2:=@add_le_add
abbrev nS:=@norm_sum_le
abbrev nB:=@norm_sub_le
section
variable {q:Prop}{m n k s U:ℕ}{a b c d p x y t L:R}
abbrev V (h:a<=b)(hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_left h hc
abbrev Y (h:a<=b)(hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_right h hc
abbrev B (h1:a<=b)(h2:c<=d)(hc:0<=c:=by positivity)(hb:0<=b:=by positivity):=mul_le_mul h1 h2 hc hb
abbrev X (h:a<=b)(ha:0<=a:=by positivity):=pow_le_pow_left₀ ha h n
abbrev Rp (h:a<=b)(ha:0<=a:=by positivity)(hp:0<=p:=by positivity):=rpow_le_rpow ha h hp
abbrev Re (a b:R)(hx:1<=x)(h:a<=b:=by norm_num):=rpow_le_rpow_of_exponent_le hx h
abbrev R1 (a:R)(hx:1<=x)(h:0<=a:=by norm_num):=one_le_rpow hx h
abbrev R0 (a:R)(hx:1<=x)(h:a<=0:=by norm_num):=rpow_le_one_of_one_le_of_nonpos hx h
abbrev np:=@norm_cpow_eq_rpow_re_of_pos
lemma Q (h:q:=by positivity):q:=h
lemma O (h:q:=by omega):q:=h
lemma C (h:q:=by linarith):q:=h
lemma G (h:q:=by norm_num):q:=h
lemma E (h:q:=by ring):q:=h
lemma ER (h:q:=by push_cast;ring):q:=h
lemma CR (h:q:=by push_cast;linarith):q:=h
lemma SC (h:q:=by simp;linarith):q:=h
lemma cN (n:ℕ):(0:R)<=n:=cast_nonneg n
abbrev L0:=exp 4000
abbrev C0:=2*exp (1.5*L0)+120
lemma CL (h:q:=by linarith[aE (4000:R)]):q:=h
lemma mc (h:m<=n:=by omega):(m:R)<=n:=cast_le.2 h
lemma H (h:1<=n:=by omega):(0:R)<n:=cast_pos.2 h
lemma o (h:1<=n:=by omega):(1:R)<=n:=Nat.one_le_cast.2 h
lemma cl (h:1<=x):1<=ceil x:=one_le_iff_ne_zero.2 (ceil_pos.2 C).ne'
lemma nr (x:R):‖(x:K)‖=|x|:=by rw[norm_real,nE]
lemma nip (hx:0<x)(t:R):‖ip x t‖=1:=by rw[ip,np hx];simp
lemma sK (n:ℕ):(N n).card=2*n+1:=by rw[Int.card_Icc];omega
lemma sI_ {α}{t:Finset α}{f:α->R}(c:R)(h:∀y∈t,f y<=c):∑ y∈t,f y<=t.card*c:=P (sL h) (by rw[sum_const,nsmul_eq_mul])
lemma nl_ {α}{t:Finset α}{u:α->K}(c:R)(h:∀y∈t,‖u y‖<=c):‖∑ y∈t,u y‖<=t.card*c:=Z (nS t u) (sI_ c h)
lemma eCi (x:R):A x=cE (I*((2*π*x:R):K)):=by dsimp[A,eChar];congr 1;exact ER
lemma e2 (n:ℕ):(2:R)^n<=exp n:=P (X (by linarith[aE (1:R)]:(2:R)<=exp 1)) (by rw[<-eM,m1])
lemma e3 (n:ℕ):exp n<=(3:R)^n:=tL (by rw[<-eM,m1]) (X (by linarith[exp_one_lt_d9]:exp 1<=3))
lemma l2 (h:10<=x:=by linarith):2<=log x:=log_exp 2▸lL (eP 2) (Z (e3 2) C)
lemma Pa (hx:0<x)(c:R)(h:a+b=c:=by norm_num):x^a*x^b=x^c:=by rw[<-rpow_add hx,h]
lemma Pn (hx:0<=x)(c:R)(h:a*n=c:=by norm_num):(x^a)^n=x^c:=by rw[<-rT,<-rM hx,h]
lemma ld (hL:L0<=L)(c a b:R)(h:0.01<=b-a:=by norm_num)(hc:c<=10^10:=by norm_num):c*L^a<=L^b:=by have p:0<L:=CL;exact P (Y (Z (Z hc G) (Z (e2 34) (Z (P (eL.2 (CR:(34:R)<=4000*(b-a))) (exp_mul 4000 (b-a))) (Rp hL CL C))))) (by rw[<-rpow_add p,sub_add_cancel])
lemma lr (hx:0<x)(ha:0<a:=by norm_num):log x<=x^a/a:=(lD ha).2 (by have:=log_le_sub_one_of_pos (rP hx a);rw[log_rpow hx] at this;linarith)
lemma sP {x y z:ℕ}(h1:x<=y)(h2:y<=z)(f:ℕ->K):∑ m∈Ioc x z,f m=∑ m∈Ioc x y,f m+∑ m∈Ioc y z,f m:=by rw[<-Ioc_union_Ioc_eq_Ioc h1 h2,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
lemma sR (a b:ℕ)(f:ℕ->K):∑ m∈Ioc a b,f m=∑ k∈D (b-a),f (a+1+k):=by rw[show Ioc a b=(D (b-a)).image (λk=>a+1+k) by ext m;simp;exact ⟨λ⟨h1,h2⟩=>⟨m-a-1,O,O⟩,λ⟨k,h1,h2⟩=>O⟩,sum_image (by simp)]
lemma eS {ι}(t:Finset ι)(f:ι->R):A (∑ i∈t,f i)=∏ i∈t,A (f i):=by simp[A,eChar,T,Complex.exp_sum]
lemma gL (M:ℕ)(x:R):gs M x<=2*M+1/\(0 < |x-round x|->gs M x<=1/(2*|x-round x|)):=by
 refine ⟨P (nl_ 1 λ_ _=>(norm_eChar _).le) (by rw[sK];exact ER),λhd=>?_⟩;let d:=x-round x;let S:=∑ k∈D (2*M+1),(A d)^k
 have hS:gs M x=‖S‖:=by rw[gs,<-one_mul ‖_‖,<-norm_eChar (d*M),<-nM,T,show N M=(D (2*M+1)).image (λk:ℕ=>(k:ℤ)-M) by ext m;simp[N];exact ⟨λ⟨h1,h2⟩=>⟨(m+M).toNat,O,O⟩,λ⟨k,h1,h2⟩=>O⟩,sum_image (by simp)];exact cA norm (W λk _=>by rw[<-eChar_add,show d*M+x*((k:ℤ)-M:ℤ)=d*k+((round x*((k:ℤ)-M):ℤ):R) by dsimp[d];exact ER,eChar_add,eChar_int,m1];dsimp[A,eChar];rw[<-Complex.exp_nat_mul];congr 1;exact ER)
 have hs:4*|d|<=‖A d-1‖:=by rw[eCi,norm_exp_I_mul_ofReal_sub_one,(E:2*π*d/2=π*d),nM,nE,nE,aP (G:0<(2:R))];have:=mul_abs_le_abs_sin (x:=π*d) (by rw[aM,aP pi_pos];nlinarith[abs_sub_round x,pi_pos]);rw[aM,aP pi_pos,(by rw[<-mA,div_mul_cancel₀ _ pi_ne_zero]:2/π*(π*|d|)=2*|d|)] at this;linarith
 have hg:=cA norm (geom_sum_mul (A d) (2*M+1));rw[nM] at hg;have ht:=nB ((A d)^(2*M+1)) 1;simp[norm_eChar] at ht;rw[hS,lD Q];nlinarith[n0 S]
lemma bL {M:ℕ}(M1:1<=M)(b0:0 < |b|)(b1:|b|<=1/2):bs M b<=24*(M^2*|b|+M*(log (1/|b|)+2)+(log (1/|b|)+2)/|b|):=by
 wlog bp:0<=b generalizing b
 . rw[show bs M b=bs M (-b) from W λ_ _=>by dsimp[gs];simp_rw[neg_mul,eChar_neg,<-star_sum,norm_star],<-a_ b];rw[<-a_ b] at b0 b1;exact this (b:=-b) b0 b1 C
 rw[aN bp] at b0 b1 ⊢
 classical
 set v:R:=(M:R);set a:=log (1/b)+2;let q:=ceil (v*b);let U:=ceil (1/b);let f (j:ℤ):=if j=0 then 2*v+1 else 1/(|(j:R)| * b);have hm:∀u∈N M,round (b*u)∈N q:=λu hu=>mI.2 (by have ⟨h1,h2⟩:=mI.1 hu;have:=aL.1 (abs_sub_round (b*u));have:=le_ceil (v*b);have:-(v:R)<=u/\(u:R)<=v:=(by dsimp[v];exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩);have hZ:=abs_lt.1 (by exact_mod_cast (abs_lt.2 ⟨by nlinarith,by nlinarith⟩:|(round (b*u):R)|<q+1):|round (b*u)|<(q:ℤ)+1);exact ⟨O,O⟩)
 have b2:1<=1/b:=(lD b0).2 C;have u1:=cl b2;have lu:=P (lL (H u1) (by nlinarith[cL (Q:0<=1/b),aE (1:R),b2]:(U:R)<=(1/b)*exp 1)) (by rw[log_mul Q (eP 1).ne',log_exp]);have fs (n:ℕ):∑ j∈N n,f j<=2*v+1+2/b*∑ d∈Icc 1 n,(1:R)/d:=by induction n with|zero=>simp[N,f]|succ n ih=>rw[show N (n+1)=insert (n+1:ℤ) (insert (-(n+1:ℤ)) (N n)) by ext;simp[N];omega,sum_insert (by simp[N];omega),sum_insert (by simp[N]),sum_Icc_succ_top O,mul_add];have:f (n+1)+f (-(n+1:ℤ))=2/b*(1/(n+1:ℕ)):=(by dsimp[f];rw[if_neg O,if_neg O,Int.cast_neg,a_];push_cast;rw[aN Q];field_simp;ring);linarith
 have fd:∑ j∈N U,f j<=3*v+2*(a/b):=by have hl:=sum_inv_Icc_le_log le_rfl u1;rw[cast_one,div_one] at hl;linarith[fs U,o M1,V (Z hl C:∑ d∈Icc 1 U,(1:R)/d<=a) (Q:0<=2/b),(E:2*(a/b)=2/b*a)]
 have ha:2<=a:=(by dsimp[a];linarith[l0 b2]);refine Z ?_ (Z (Y (by rw[sK];have:=cL (Q:0<=v*b);exact CR:((N q).card:R)<=2*(v*b+2)) (Q:0<=3*v+2*(a/b))) (by nlinarith only[ha,cN M,(Q:0<=v^2*b),(Q:0<=a/b),(by rw[mA,mul_div_cancel₀ _ b0.ne']:v*b*(a/b)=v*a)]))
 rw[bs,<-sum_fiberwise_of_maps_to hm];refine sI_ _ λk _=>?_;let p:=round ((k:R)/b)
 have hp:|(k:R)-b*p|<=b/2:=by have:=V (abs_sub_round ((k:R)/b)) (abs_nonneg b);rw[<-aM,mul_sub,mul_div_cancel₀ _ b0.ne',aP b0] at this;linarith
 have bj (u:ℤ):b*(u-p:ℤ)=(b*u-k)+(k-b*p):=ER;refine Z (sL (g:=λu=>f (u-p)) λu hu=>by have hk:=(mF.1 hu).2;dsimp[f];split_ifs with h0;exact (gL M _).1;set r:=|((u-p:ℤ):R)|;have hr:1<=r:=(by dsimp[r];exact_mod_cast Int.one_le_abs h0);have h2:=abs_sub_abs_le_abs_sub (b*(u-p:ℤ)) ((k:R)-b*p);rw[aM,aP b0,bj,add_sub_cancel_right] at h2;have h3:b*r/2<=|b*u-round (b*u)|:=(by rw[hk];nlinarith only[h2,hp,hr,b0]);exact Z ((gL M _).2 (by nlinarith only[h3,hr,b0])) (one_div_le_one_div_of_le (mul_pos C b0) C)) ?_
 rw[<-sum_image (f:=f) (g:=λu=>u-p) (λ_ _ _ _=>sub_left_inj.1)];exact Z (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 λu hu=>by have:=abs_sub_round (b*u);rw[(mF.1 hu).2] at this;have h3:=aL.1 (Z ((lD b0).2 (by rw[mK,<-aP b0,<-aM,bj];linarith[abs_add_le (b*u-k) ((k:R)-b*p)])) (le_ceil (1/b)));exact mI.2 ⟨by exact_mod_cast h3.1,by exact_mod_cast h3.2⟩) λ_ _ _=>by dsimp[f];split_ifs<;>exact Q) fd
lemma BL (hs:1<=s)(hU:1<=U)(b:Fin k->R):‖bS U b‖^(4*s^2)<=(U:R)^(8*s^2-4*s)*(J s k U:R)^2*∏ j,bs (s*U^(j.1+1)) (b j):=by
 classical
 let a:=Ico (0:ℤ) U;have ac:a.card=U:=(by simp[a]);let p (c:Fin k->R)(z:ℤ):=∑ j,c j*(z:R)^(j.1+1);let L:=Fintype.piFinset (λ_:Fin s=>a);let y:=L ×ˢ L;let f (x:Fin s->ℤ)(j:Fin k):=∑ i,powVec k (x i) j;let d (w:(Fin s->ℤ)×(Fin s->ℤ))(j:Fin k):=f w.1 j-f w.2 j;let M:=Fintype.piFinset λj:Fin k=>N (s*U^(j.1+1));let mp:=@Fintype.mem_piFinset;have hd:∀w∈y,d w∈M:=λw hw=>by have hb {x}(hx:x∈L)(j:Fin k):0<=f x j/\f x j<=((s*U^(j.1+1):ℕ):ℤ):=(by let h i:=mem_Ico.1 (mp.1 hx i);exact ⟨sum_nonneg λi _=>pow_nonneg (h i).1 _,Z (sum_le_sum λi _=>pow_le_pow_left₀ (h i).1 (h i).2.le _) (by simp)⟩);exact mp.2 λj=>mI.2 (by have:=hb (mem_product.1 hw).1 j;have:=hb (mem_product.1 hw).2 j;exact ⟨C,C⟩)
 have fb (g:(Fin k->ℤ)->R)(hg:∀z,0<=g z):∑ w∈y,g (d w)<=(J s k U:R)*∑ z∈M,g z:=(by rw[<-sum_fiberwise_of_maps_to hd,T];exact sL λz _=>by rw[W λw hw=>cA g (mF.1 hw).2,sum_const,nsmul_eq_mul];exact Y (mc (by rw[show (y.filter (λw=>d w=z)).card=JCount s k a z by dsimp[JCount,y,L,d,f];congr 1;ext;simp only[mF,funext_iff]];exact JCount_le_zero s k a z)) (hg z))
 have sw {ι}(I:Finset ι)(c:ι->Fin k->R):∑ i∈I,‖∑ z∈a,A (p (c i) z)‖^(2*s)<=∑ w∈y,‖∑ i∈I,A (∑ j,c i j*d w j)‖:=by
  have he (c:Fin k->R):‖∑ z∈a,A (p c z)‖^(2*s)=(∑ w∈y,A (∑ j,c j*d w j)).re:=by
   let S:=∑ z∈a,A (p c z);rw[<-ofReal_re (‖S‖^(2*s))];congr 1;rw[pM,ofReal_pow,ofReal_pow,<-mul_conj',mP,<-star_def,<-star_pow,show S^s=∑ x∈L,A (∑ j,c j*f x j) by rw[sum_pow'];exact W λx _=>by rw[<-eS,sum_comm];congr 1;exact W λj _=>by simp[f,powVec,T],star_sum,sum_mul,sum_product (s:=L) (t:=L)]
   exact W λx _=>by simp_rw[T,<-eChar_neg,<-eChar_add,<-sum_neg_distrib,<-sum_add_distrib];exact W λz _=>cA A (W λj _=>by dsimp[d];exact ER)
  rw[W λi _=>he (c i),<-re_sum,sum_comm,re_sum];exact sL λw _=>re_le_norm _
 let g (z:Fin k->ℤ):=‖∑ x∈a,A (p (λj=>b j*z j) x)‖;let q {ι}(S:Finset ι)(v:ι->K):=pow_sum_le_card_mul_sum_pow S (λi=>‖v i‖) (λ_ _=>n0 _) (O:1<=2*s);have h1:‖bS U b‖^(2*s)<=(U:R)^(2*s-1)*∑ w∈y,g (d w):=Z (Z (X (n:=2*s) (nS a _)) (P (q a _) (by rw[ac]))) (V (P (sw a (λx j=>b j*(x:R)^(j.1+1))) (W λw _=>cA norm (W λx _=>cA A (W λj _=>E)))));have h3:∑ l∈M,(g l)^(2*s)<=(J s k U:R)*∏ j,bs (s*U^(j.1+1)) (b j):=Z (sw M (λl j=>b j*l j)) (P (fb (λq=>‖∑ l∈M,A (∑ j,b j*l j*q j)‖) λ_=>n0 _) (by dsimp[bs];rw[prod_univ_sum];exact cA _ (W λq _=>by dsimp[gs];rw[<-norm_prod,prod_univ_sum];congr 1;exact W λl _=>by rw[eS];exact prod_congr rfl λj _=>cA A E)))
 have hu:((U:R)^(2*s-1))^(2*s)*((U^(2*s):ℕ):R)^(2*s-1)=(U:R)^(8*s^2-4*s):=by push_cast;rw[<-pM,<-pM,<-pow_add];congr 1;zify[(O:1<=2*s),(by nlinarith:4*s<=8*s^2)];ring
 exact Z (Z (Z (tL (by rw[<-pM];congr 1;ring) (X (n:=2*s) h1)) (by rw[mP];exact P (V (q y _)) (by rw[show y.card=U^(2*s) by dsimp[y,L];rw[card_product,Fintype.card_piFinset_const,ac,<-pow_add,<-two_mul],<-mA,hu]))) (P (V (fb (λz=>(g z)^(2*s)) λ_=>Q)) (mA _ _ _).symm)) (P (V h3) E)
lemma vB {v z:R}(ht:10<=t)(hl:L0<=log t)(v1:1<=v)(lv:0<log v)(mv:v<=t^(1.5:R))(z1:v<=z)(z2:z<=3*v)(k6:6*(log t/log v)+128<=k)(kL:(k:R)<=(log t)^(0.21:R))(l4:log k+4<=(log t)^(0.06:R))(u1:1<=U)(u4:v^(0.4:R)<=U)(ul:(U:R)^2<=v)(ug:v*t^(-1/(k:R))/4<=U^2):‖vS k U t z‖<=(U:R)^2*exp (-((log t)^(0.2:R))):=by
 set u:R:=(U:R);set y:R:=(k:R);set L:=log t;have t0:0<t:=C;have t1:1<=t:=C;have Lp:0<L:=CL;have L1:1<=L:=CL;have vp:0<v:=C;set r:=L/log v;have r0:0<=r:=Q;have kg:128<=y:=C;have k2:2<=k:=cast_le.1 (C:(2:R)<=y);have k0:0<y:=C;have U0:=H u1;let s:=k^2+2*k+k*ceil (2*y*log y);set S:R:=(s:R);have hs:1<=s:=(by dsimp[s];omega);have ⟨sl,Jl⟩:=vinogradov_mvt_delta_one k2 u1;have mu:z<=12*u^2*t^(1/y):=by have h:=Y ug (rN t0.le (1/y));rw[div_mul_eq_mul_div,mA,Pa t0 0 E,rpow_zero,m1] at h;linarith only[h,z2]
 have s2:S^2<=y*L^(0.76:R):=by have h1:=X (n:=2) (Z sl (V (C:log y+2<=L^(0.06:R))));rw[mP,mP,<-pM,Pn Lp.le 0.12] at h1;nlinarith only[h1,P (Y (V (P (X (n:=3) kL) (Pn Lp.le 0.63)) k0.le) (rN Lp.le 0.12)) (by rw[mA,Pa Lp 0.75]),ld hl 16 0.75 0.76,k0,(E:y^4=y*y^3)]
 let J1:Finset (Fin k):=univ.filter λj=>max 2 (ceil (2*r))<=j.1+1/\j.1+1<=k/2;let q (j:Fin k):=s*U^(j.1+1);let f (j:Fin k):=72*(q j:R)^2;let g (j:Fin k):=bs (q j) (vkF t z j.1);have qp j:1<=q j:=Nat.mul_pos hs (Nat.pow_pos u1);have mr (c:R):v^(c*r)=t^c:=by rw[rD vp,rD t0];congr 1;dsimp[r,L];field_simp[lv.ne']
 have gd (j:Fin k)(hj:j∈J1):g j<=t^(-0.4:R)*f j:=by
  have h:=(mF.1 hj).2;let d:=j.1+1;have d1:1<=d:=O;have dl:=Z (le_ceil (2*r)) (mc (Z (le_max_right _ _) h.1));have zp:=vp.trans_le z1;have Md:=((mr 2).trans (rT t 2))▸Z (Re _ _ v1 dl) ((rT v d)▸X z1);have Mj:t^(0.8:R)<=q j:=by dsimp[q];push_cast;exact Z (tL (by rw[<-mr 0.8,<-rM vp.le,(E:0.4*(2*r)=0.8*r)]) (Rp (p:=2*r) u4)) (Z (P (Re _ _ (o u1) dl) (rT _ _)) (lM Q (o hs)))
  let b:=|vkF t z j.1|;have be:b=t/(2*π*(d:R)*z^d):=by dsimp[b,vkF,d];simp[abs_div,aP t0,aP pi_pos,aP zp,aN (Q:(0:R)<=j.1+1)]
  have b0:0<b:=by rw[be];exact Q
  have bi:b<=t⁻¹:=by rw[be,dL Q];exact tL (by field_simp[t0.ne']) (V (Z Md (lM Q (by nlinarith only[o d1,pi_gt_three]))))
  have dm:10000*(d:R)<=L:=Z (V (Z (mc (O:d<=k)) kL)) (P (ld hl 10000 0.21 1) (r1 L));let a:=log (1/b)+2;have h4:2*π*d*12^d<=t^(0.05:R):=by rw[rD t0];exact Z (P (B (B (by linarith[pi_lt_four]:2*π<=(2:R)^3) (by exact_mod_cast d.lt_two_pow_self.le:(d:R)<=(2:R)^d)) (P (X (G:(12:R)<=2^4)) (pM 2 4 d).symm)) (by rw[<-pow_add,<-pow_add])) (Z (e2 _) (eL.2 (by push_cast;linarith only[dm,o d1])))
  have iM:1/b<=(q j:R)^2*t^(-0.45:R):=by rw[be,one_div_div,dL t0];have hq:(u^2)^d<=(q j:R)^2:=(by rw[<-pM,mK 2 d,pM];exact X (by dsimp[q];push_cast;exact lM Q (o hs)));have hd:(t^(1/y))^d<=t^(0.5:R):=(by rw[<-rT,<-rM t0.le];exact Re _ _ t1 (by rw[one_div_mul_eq_div,dL k0];have:=mc (O:2*d<=k);push_cast at this;linarith only[this]));exact Z (P (V (X (n:=d) mu)) (by rw[mP,mP];ring)) (P (B (B h4 hq) hd) (by rw[mul_right_comm,Pa t0 0.55,mK (t^(0.55:R)),mA,<-rpow_add_one t0.ne'];norm_num))
  have lA:a<=t^(0.05:R):=by have h1:=P (lL Q (Z (by rw[be,one_div_div];exact div_le_self Q t1:1/b<=2*π*d*z^d) (Z (P (V (X (by linarith[rN t0.le 1.5]:z<=12*t^(1.5:R)))) (by rw[mP];ring)) (Z (B h4 (Pn t0.le (1.5*d)).le) (tL (Pa t0 (0.05+1.5*d) rfl) (Re _ (2*(d:R)) t1 (by linarith[o d1]))))))) (log_rpow t0 _);have h2:=X (n:=2) (by linarith[aE (0.025*L)]:0.025*L<=exp (0.025*L));rw[<-eM,(ER:(2:ℕ)*(0.025*L)=L*0.05)] at h2;rw[rD t0];nlinarith only[h1,h2,dm,o d1,Lp]
  exact Z (bL (qp j) b0 (Z bi ((inv_le_comm₀ t0 G).2 C))) (by dsimp[f];nlinarith only[Z (rI' t▸bi) (Re (-1) (-0.4) t1),Z lA (Z (Re 0.05 0.4 t1) (Pa t0 0.4 (a:=0.8) (b:=-0.4)▸Y Mj)),(mul_one_div a b)▸P (B lA iM) (by rw[mL',Pa t0 (-0.4)]),sq_nonneg (q j:R),cN (q j)])
 have jc:y/6<=J1.card:=by let lo:=max 2 (ceil (2*r));have hc:=card_bij (s:=J1) (t:=Icc lo (k/2)) (λj _=>j.1+1) (λ_ h=>mI.2 (mF.1 h).2) (λ_ _ _ _ _=>Fin.ext O) (λn h=>by have:=mI.1 h;exact ⟨⟨n-1,O⟩,mF.2 ⟨mem_univ _,by dsimp;omega⟩,by dsimp;omega⟩);have h0':(lo:R)<=2*r+2:=(by simp[lo];exact ⟨C,by linarith[cL (Q:0<=2*r)]⟩);have h0:=mc (O:k<=2*(k/2+1-lo+lo));rw[<-card_Icc,<-hc] at h0;push_cast at h0;linarith only[h0,h0',k6]
 set e:=exp (-(0.4/6)*y*L);set s7:=(72*S^2)^k;have pr:∏ j,g j<=e*s7*u^(k*(k+1)):=by
  have Us (n:ℕ):∑ i∈D n,2*(i+1)=n*(n+1):=by induction n with|zero=>simp|succ n ih=>rw[sS,ih];ring
  refine Z (prod_le_prod (g:=λj:Fin k=>(if j∈J1 then t^(-0.4:R) else 1)*f j) (λ_ _=>sum_nonneg λ_ _=>n0 _) λj _=>by split_ifs with h;exact gd j h;rw[one_mul];exact Z (sI_ (2*(q j:R)+1) λ_ _=>(gL (q j) _).1) (by rw[sK];push_cast;dsimp[f];nlinarith only[o (qp j)])) ?_
  rw[prod_mul_distrib,prod_ite,prod_const_one,m1,prod_const,filter_mem_eq_inter,univ_inter,prod_congr rfl (g:=λj:Fin k=>(72*S^2)*u^(2*(j.1+1))) λj _=>by dsimp[f,q];push_cast;rw[mP,<-pM,mK (j.1+1) 2];ring,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (λi=>2*(i+1)),Us];exact P (Y (by rw[<-rT,<-rM t0.le];exact P (Re _ (-0.4*(y/6)) t1 (by nlinarith only[jc])) (by rw[rD t0];congr 1;ring):_<=e)) (by ring)
 set e0:=exp (500*y^3*(log y+4)^3);set uj:=u^((2*S:R)-((k*(k+1):ℕ):R)/2+1);have uc:u^(8*s^2-4*s)*uj^2*u^(k*(k+1))=(u^2)^(4*s^2)*u^2:=by dsimp[uj,S];rw[<-rT u (8*s^2-4*s),<-rT _ 2,<-rM U0.le,<-rpow_add U0,<-rT u (k*(k+1)),<-rpow_add U0,<-pM,<-pow_add,<-rT];congr 1;rw[cast_sub (by nlinarith only[hs]:4*s<=8*s^2)];exact ER
 have tt:‖vS k U t z‖^(4*s^2)<=(u^2)^(4*s^2)*exp (-0.02*y*L):=by
  have cv:e0^2<=exp (0.01*y*L):=by dsimp[e0];rw[<-eM];exact eL.2 (by push_cast;nlinarith only[P (B (P (X (n:=2) kL) (Pn Lp.le 0.42)) (P (X (n:=3) l4 (by linarith only[l0 (o (O:1<=k))])) (Pn Lp.le 0.18))) (Pa Lp 0.6),r1 L▸ld hl 1e5 0.6 1,k0])
  have s9:s7<=exp (0.01*y*L):=P (X (by linarith[V (P (Z s2 (Y kL (rN Lp.le 0.76))) (Pa Lp 0.97)) (c:=72),r1 L▸ld hl 7200 0.97 1,aE (0.01*L)]:72*S^2<=exp (0.01*L))) (by rw[<-eM];congr 1;ring);refine Z (Z (BL hs u1 _) (P (B (V (X Jl)) pr (prod_nonneg λ_ _=>sum_nonneg λ_ _=>n0 _)) (by rw[mP,(λa b c d e f:R=>(E:a*(b*c)*(d*e*f)=(a*c*f)*(b*e*d))),uc];simp only[mA]))) (V (Z (Y (B (B (P (Z ul mv) (by rw[rD t0,mK])) cv) s9) (Q:0<=e)) (by dsimp[e];simp_rw[<-eA];exact eL.2 (by nlinarith only[kg,Lp]))))
 exact pO (by nlinarith only[hs]:4*s^2≠0) Q (Z tt (by rw[mP,<-eM];exact V (eL.2 (by have h1:=P (Y s2 (rN Lp.le 0.2)) (by rw[mA,Pa Lp 0.96]);dsimp[S] at h1;push_cast;nlinarith only[h1,r1 L▸ld hl 200 0.96 1,k0]))))
lemma vE {e:R}(ht:10<=|t|)(hl:L0<=log |t|)(a0:0<=e)(a1:e<=1){a b:ℕ}(Nl:exp ((log |t|)^(0.8:R))<=a)(Nh:(a:R)<=|t|^(1.5:R))(ab:a<=b)(bh:b<=2*a):‖∑ m∈Ioc a b,ip (m+e) t‖<=5*a*exp (-((log |t|)^(0.2:R))):=by
 wlog tp:0<=t generalizing t
 . rw[<-norm_star,star_sum,W λ(m:ℕ) h=>show star (ip (m+e) t)=ip (m+e) (-t) by have p:0<(m:R)+e:=(by have:=(mO.1 h).1;linarith[H (O:1<=m)]);dsimp[ip];simp_rw[cpow_def_of_ne_zero (oN.2 p.ne')];rw[<-exp_conj,map_mul,<-ofReal_log p.le,conj_ofReal];congr 1;simp,<-a_ t]
   rw[<-a_ t] at ht hl Nl Nh;exact this (t:=-t) ht hl Nl Nh C
 rw[aN tp] at ht hl Nl Nh ⊢;set c:R:=(a:R);set L:=log t;have t0:0<t:=C;have Lp:0<L:=CL;have L1:1<=L:=CL;have N0:=(eP _).trans_le Nl;have N1:=Z (e1 Q) Nl;have lN:L^(0.8:R)<=log c:=tL (log_exp _).symm (lL (eP _) Nl);have ln:=lt_of_lt_of_le (rP Lp (0.8:R)) lN;set r:=L/log c;set k:=ceil (6*r)+128;set y:R:=(k:R);have k0:0<y:=H (O:1<=k);have k6:6*r+128<=y:=by dsimp[y,k];have:=le_ceil (6*r);exact CR
 have kL:y<=L^(0.21:R):=Z (by have rh:=(dL ln).2 (by have h:=V lN (rN Lp.le 0.2);rwa[Pa Lp 1,r1] at h:L<=L^(0.2:R)*log c);dsimp[y,k];have:=cL (Q:0<=6*r);have:=R1 0.2 L1;exact CR:y<=135*L^(0.2:R)) (ld hl 135 0.2 0.21)
 have l4:log y+4<=L^(0.06:R):=Z (by have:=P (lL k0 kL) (log_rpow Lp _);have:=lr Lp (a:=0.05);linarith[R1 0.05 L1,(E:L^(0.05:R)/0.05=20*L^(0.05:R))]:log y+4<=9*L^(0.05:R)) (ld hl 9 0.05 0.06);set p:=t^(-1/y);set g:=exp (-(L^(0.2:R)));let q:=(c*p)^(1/2:R);let U:=floor q;set u:R:=(U:R);have Us:q^2=c*p:=(Pn Q (a:=1/2) (n:=2) 1).trans (r1 _);have u0:2*c^(0.4:R)<=q:=pO (n:=2) G Q (by rw[Us,mP,Pn N0.le 0.8];have hLy:L/y<=log c/6:=(dL k0).2 (by have:=mul_div_cancel₀ L ln.ne';dsimp[r] at k6;nlinarith only[this,k6,ln]);exact Z (Y (e2 2)) (by dsimp[p];rw[rD N0,rD t0,<-eA];nth_rw 2 [<-exp_log N0];rw[<-eA];exact eL.2 (by linarith[hLy,lN,rpow_zero L▸ld hl 67 0 0.8,(E:L*(-1/y)=-(L/y))])))
 have Uh:q/2<=u:=(by linarith only[R1 0.4 N1,u0,lt_floor_add_one q]);have U4:c^(0.4:R)<=u:=C;have U1:1<=U:=Nat.one_le_cast.1 (Z (R1 0.4 N1) U4);have Ul:u^2<=c*p:=Us▸X (floor_le Q);have Ug:c*p/4<=u^2:=by rw[<-Us];nlinarith only[Uh,(Q:0<=q)]
 have pg:p<=g:=by dsimp[p,g];rw[rD t0];exact eL.2 (by have:=(lD k0).2 (Z (P (V kL (rN Lp.le 0.2)) (Pa Lp 0.41)) (P (Re 0.41 1 L1) (r1 _)));linarith[(E:L*(-1/y)=-(L/y))])
 have ph:p<=1/2:=Z pg (Z (eL.2 (by linarith[R1 0.2 L1]:-L^(0.2:R)<=-1)) (by rw[exp_neg,inv_le_comm₀ (eP 1) G];linarith[aE (1:R)]));let S:=D U;have qB {n:ℕ->ℕ->K}{M:R}(h:∀x∈S,∀v∈S,‖n x v‖<=M):‖∑ x∈S,∑ v∈S,n x v‖<=u^2*M:=P (nl_ (u*M) λx hx=>P (nl_ M λv hv=>h x hx v hv) (by simp[S,u])) (by simp[S,u];ring);let f (m:ℕ):=ip (m+e) t;let M' (x y:ℕ):=∑ m∈Ioc x y,f m;let n (m:ℕ):=∑ x∈S,∑ v∈S,f (m+x*v);have rI (f:ℤ->K):∑ x∈Ico (0:ℤ) U,f x=∑ x∈S,f x:=by rw[show Ico (0:ℤ) U=S.image (Nat.cast:ℕ->ℤ) by ext x;simp[S];exact ⟨λ⟨h1,h2⟩=>⟨x.toNat,O,O⟩,λ⟨i,h1,h2⟩=>O⟩,sum_image (by simp)]
 have Tm (m:ℕ)(hm:m∈Ioc a b):‖n m‖<=3*u^2*g:=by
  have hm0:=mO.1 hm;set z:=(m:R)+e;have z1:c<=z:=(by linarith[mc hm0.1.le]);have z2:z<=3*c:=by have:(m:R)<=2*c:=(by dsimp[c];exact_mod_cast Z hm0.2 bh);linarith
  have zp:=N0.trans_le z1;have Sb:‖vS k U t z‖<=u^2*g:=vB ht hl N1 ln Nh z1 z2 k6 kL l4 U1 U4 (Z Ul (mul_le_of_le_one_right N0.le C)) Ug;have ds:‖n m-ip z t*vS k U t z‖<=2*u^2*p:=by
   dsimp[n,vS,bS];simp_rw[rI,Int.cast_natCast,T,<-sum_sub_distrib];refine P (qB (M:=2*p) λx hx v hv=>?_) (by ring)
   let w:=(x:R)*v/z;have w0:0<=w:=Q;have w1:0<1+w:=C;have wl:w<=p:=(dL zp).2 (Z (P (B (mc (mN.1 hx).le) (mc (mN.1 hv).le)) (sq _).symm) (by linarith only[Ul,Y z1 (Q:0<=p)]));let s0:=∑ i∈D k,(-w)^(i+1)/((i:R)+1);let s1:=∑ j:Fin k,vkF t z j.1*(x:R)^(j.1+1)*(v:R)^(j.1+1);let x0:=-t*log (1+w);let y0:=t*s0;have hf:2*π*s1=y0:=by dsimp[s1,y0,s0,w];rw[Fin.sum_univ_eq_sum_range (λi=>vkF t z i*(x:R)^(i+1)*(v:R)^(i+1)),T,T];exact W λi _=>by dsimp[vkF];rw[(E:-((x:R)*v/z)=(-1)*((x:R)*v/z)),mP,div_pow,mP];push_cast;field_simp[pi_ne_zero,(Q:0<(i:R)+1).ne',(pow_pos zp _).ne']
   rw[show f (m+x*v)=ip z t*cE (I*x0) by have hs:((m+x*v:ℕ):R)+e=z*(1+w):=(by dsimp[w];field_simp[zp.ne'];dsimp[z];push_cast;ring);dsimp[f,ip,x0];rw[hs,ofReal_mul,mC zp.le w1.le,cpow_def_of_ne_zero (oN.2 w1.ne'),<-ofReal_log w1.le];congr 2;exact ER,eCi s1,hf,<-mul_sub,nM,nip zp,one_mul,show cE (I*x0)-cE (I*y0)=cE (I*y0)*(cE (I*((x0-y0:R):K))-1) by rw[mul_sub,m1,<-Complex.exp_add];congr 2;exact ER,nM,mK I,norm_exp_ofReal_mul_I,one_mul]
   refine Z norm_exp_I_mul_ofReal_sub_one_le ?_;rw[nE,(by dsimp[x0,y0];ring:x0-y0=-(t*(s0+log (1- -w)))),a_,aM,aP t0]
   have hl':=abs_log_sub_add_sum_range_le (by rw[a_,aN w0];linarith only[wl,ph]:|-w|<1) k;rw[a_,aN w0] at hl';have h2:w^(k+1)/(1-w)<=2*p^(k+1):=(dL C).2 (by nlinarith only[X (n:=k+1) wl,wl,ph,pow_nonneg w0 (k+1)]);exact P (V (Z hl' h2)) (by dsimp[p,y];rw[<-rT,<-rM t0.le,mL',mK t,<-rpow_add_one t0.ne'];congr 2;push_cast;field_simp[(H (O:1<=k)).ne'];ring)
  have ht':=norm_le_norm_sub_add (n m) (ip z t*vS k U t z);rw[nM,nip zp,one_mul] at ht';linarith only[ht',Sb,ds,V pg (sq_nonneg u)]
 have nm:u^2*‖M' a b‖<=u^2*(2*u^2)+c*(3*u^2*g):=by
  rw[show u^2*‖M' a b‖=‖(u^2:K)*M' a b‖ by rw[nM,norm_pow,nr,aN (cN U)],show (u^2:K)*M' a b=(∑ x∈S,∑ v∈S,(M' a b-∑ m∈Ioc a b,f (m+x*v)))+∑ m∈Ioc a b,n m by simp_rw[n,sum_sub_distrib,sum_comm (s:=S) (t:=Ioc a b),sub_add_cancel];simp[S];dsimp[u];exact ER]
  refine Z (nA _ _) (a2 (qB λx hx v hv=>?_) (Z (nl_ (3*u^2*g) Tm) (by rw[card_Ioc];exact Y (mc (O:b-a<=a)))))
  let d:=x*v;have dl:(d:R)<=u^2:=by dsimp[d];push_cast;exact P (B (mc (mN.1 hx).le) (mc (mN.1 hv).le)) (sq _).symm
  have bd (i:ℕ):‖M' i (i+d)‖<=d:=P (nl_ 1 λm h=>(nip (by have:=(mO.1 h).1;linarith[H (O:1<=m)]) t).le) (by simp);rw[show ∑ m∈Ioc a b,f (m+d)=M' (a+d) (b+d) by dsimp[M'];rw[sR,sR,Nat.add_sub_add_right];exact W λ_ _=>cA f O,show M' a b-M' (a+d) (b+d)=M' a (a+d)-M' b (b+d) by dsimp[M'];linear_combination sP (le_add_right a d) (Nat.add_le_add_right ab d) f-sP ab (le_add_right b d) f];linarith only[dl,nB (M' a (a+d)) (M' b (b+d)),bd a,bd b]
 nlinarith only[nm,Z Ul (V pg N0.le),sq_pos_of_pos (H U1),(Q:0<=c*g)]
lemma pC:CO B2 (Set.uIcc 0 1):=by fun_prop
lemma cd (ha:0<a)(w:K)(hx:x∈Set.uIcc (0:R) 1):HasDerivAt (λu:R=>(((a+u:R):K)^w)) (w*(((a+x:R):K)^(w-1))) x:=by rw[uC G] at hx;simpa[ofReal_add] using (((hI (x:K)).const_add (a:K)).cpow_const (Or.inl (by simp;linarith[hx.1]))).comp_ofReal
lemma cc (ha:0<a)(w:K):CO (λu:R=>(((a+u:R):K)^w)) (Set.uIcc (0:R) 1):=λ_ hx=>(cd ha w hx).continuousAt.continuousWithinAt
lemma e2s (ha:0<a){s:K}(hs1:s≠1):(1/2:K)*((a:K)^(-s)+((a+1:R):K)^(-s))=(((a+1:R):K)^(1-s)-(a:K)^(1-s))/(1-s)-s*(s+1)*∫ x in (0:R)..1,B2 x*(((a+x:R):K)^(-(s+2))):=by
 let p (u:R)(w:K):=(((a+u:R):K)^w);have hi:=integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (f:=λu=>-p u (1-s)/(1-s)+((u-1/2:R):K)*p u (-s)+B2 u*(s*p u (-(s+1)))) (f':=λx=>-(s*(s+1))*(B2 x*p x (-(s+2)))) (λx hx=>(((((cd ha (1-s) hx).neg).div_const (1-s)).add ((((hI x).sub_const (1/2:R)).ofReal_comp).mul (cd ha (-s) hx))).add (((((hasDerivAt_pow 2 x).sub (hI x)).div_const 2).congr_deriv (E:_=x-1/2)).ofReal_comp.mul ((cd ha (-(s+1)) hx).const_mul s))).congr_deriv (by dsimp[p,B2];rw[(E:(1-s)-1=-s),(E:-s-1=-(s+1)),(E:-(s+1)-1=-(s+2))];push_cast;field_simp[sub_ne_zero.2 hs1.symm];ring)) (continuousOn_const.mul (pC.mul (cc ha (-(s+2))))).intervalIntegrable;rw[intervalIntegral.integral_const_mul] at hi;dsimp[p,B2] at hi;rw[add_zero,(G:((1-1/2:R):K)=1/2),(G:((0-1/2:R):K)=-(1/2)),(G:(((1^2-1)/2:R):K)=0),(G:(((0^2-0)/2:R):K)=0)] at hi;linear_combination -hi+sub_div _ _ (1-s)
lemma aD {e s t c:R}(he:0<=e)(hs:0<=s)(c0:0<=c){m n:ℕ}(hm:1<=m)(hb:∀L∈Icc m n,‖∑ i∈Ioc m L,ip (i+e) t‖<=c):‖∑ i∈Ioc m n,F i e (pt s t)‖<=(m:R)^(-s)*c:=by
 by_cases h:m<n
 . set k:=n-m-1;let f (j:ℕ):=((m+1+j:ℕ):R)+e;let a (j:ℕ):=(f j)^(-s);let b (j:ℕ):=ip (f j) t
   have S (j:ℕ)(hj:j<=k):‖∑ i∈D (j+1),b i‖<=c:=by rw[show ∑ i∈D (j+1),b i=∑ i∈Ioc m (m+1+j),ip (i+e) t by rw[sR,(O:m+1+j-m=j+1)]];exact hb _ (mI.2 ⟨O,O⟩)
   rw[show ∑ i∈Ioc m n,F i e (pt s t)=∑ j∈D (k+1),a j•b j by rw[sR,(O:n-m=k+1)];exact W λj _=>by dsimp[F,pt,a,b,ip,f];have p:0<((m+1+j:ℕ):R)+e:=Q;rw[(ER:-((s:K)+I*t)=((-s:R):K)+-(I*t)),cpow_add _ _ (oN.2 p.ne'),ofReal_cpow p.le],sum_range_by_parts];simp only[Nat.add_sub_cancel];refine Z (Z (nB _ _) (a2 le_rfl (nS _ _))) (Z (a2 (tL (by rw[norm_smul,nE,aN (rN Q _)]) (V (S k le_rfl))) (sL λj hj=>by have hd:a (j+1)-a j<=0:=sub_nonpos.2 (rA Q (by dsimp[f];exact CR) C);exact tL (by rw[norm_smul,nE,abs_of_nonpos hd]) (V (S j (by have:=mN.1 hj;omega)) C))) ?_)
   rw[<-sum_mul,<-add_mul,show a k+∑ j∈D k,-(a (j+1)-a j)=a 0 by simp_rw[neg_sub,sum_range_sub'];ring];exact Y (rA (H hm) (by dsimp[a,f];exact CR) C)
 rw[Ioc_eq_empty h,sum_empty,norm_zero];exact Q
lemma chi_n {q:ℕ}[NeZero q](c:DirichletCharacter K q)(n:ℕ):‖c n‖<=1:=by
 by_cases h:IsUnit (n:ZMod q);obtain ⟨u,hu⟩:=h;exact pO Fintype.card_ne_zero G (le_of_eq (by rw[<-norm_pow,<-map_pow,<-hu,<-Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one,norm_one,one_pow]))
 rw[MulChar.map_nonunit c h,norm_zero];exact G
end
end B_
open B_
noncomputable def hurwitzEM2 (α : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range N, (((n : ℝ) + α : ℝ) : ℂ) ^ (-s)) +
  (((N : ℝ) + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
  (1 / 2 : ℂ) * (((N : ℝ) + α : ℝ) : ℂ) ^ (-s) -
  s * (s + 1) * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
    (((x ^ 2 - x) / 2 : ℝ) : ℂ) * ((((N + n : ℕ) : ℝ) + α + x : ℝ) : ℂ) ^ (-(s + 2))
lemma norm_em2_tail_term_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖∫ x in (0 : ℝ)..1, (((x ^ 2 - x) / 2 : ℝ) : ℂ) * ((((N + n : ℕ) : ℝ) + α + x : ℝ) : ℂ) ^ (-(s + 2))‖ ≤
      (1 / 8 : ℝ) * ((N + n : ℕ) : ℝ) ^ (-(s.re + 2)) := by
 refine Z (norm_integral_le_of_norm_le_const (C:=(1/8:R)*((N+n:ℕ):R)^(-(s.re+2))) λx hx=>?_) G
 rw[uO G] at hx;rw[nM,nr,np (by linarith[hx.1,H (O:1<=N+n)]),show (-(s+2)).re=-(s.re+2) by simp];exact B (aL.2 ⟨by nlinarith[hx.1,hx.2,sq_nonneg (x-1/2)],by nlinarith[hx.1,hx.2]⟩) (rA (H (O:1<=N+n)) (by linarith[hx.1]) C) (rN (by linarith[hx.1,cN (N+n)]) _)
lemma summable_and_tsum_rpow_tail {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ((N + n : ℕ) : ℝ) ^ (-(σ + 2))) ∧
    ∑' n : ℕ, ((N + n : ℕ) : ℝ) ^ (-(σ + 2)) ≤ 2 * (N : ℝ) ^ (-(σ + 1)) := by
 have hs:Summable (λn:ℕ=>((N+n:ℕ):R)^(-(σ+2))):=((summable_nat_rpow_inv.2 (C:1<σ+2)).comp_injective (add_left_injective N)).congr λn=>by dsimp;rw[rG (cN _),add_comm]
 refine ⟨hs,hs.tsum_le_of_sum_range_le λK1=>?_⟩;rcases K1 with _|K1;simp;exact Q
 refine Z (P (sL (g:=λn=>(N:R)^(-σ)*(((N+n:ℕ):R)^2)⁻¹) λn _=>tL (by rw[<-Pa (H (O:1<=N+n)) (a:=-σ) (b:=-2) (-(σ+2)) E,rG (cN _) (2:R),rpow_two]) (Y (rA (H hN) (mc O) C))) (T _ _ _).symm) ?_
 rw[sum_range_succ',add_zero];have h1:=P (sL λk (_:k∈D K1)=>show (((N+(k+1):ℕ):R)^2)⁻¹<=((N+k:ℕ):R)⁻¹-((N+(k+1):ℕ):R)⁻¹ by have:=H (O:1<=N+k);push_cast;field_simp;nlinarith) (sum_range_sub' (λk=>((N+k:ℕ):R)⁻¹) K1);rw[add_zero] at h1;have h0:((N:R)^2)⁻¹<=(N:R)⁻¹:=(by have:=H hN;have:=o hN;field_simp;nlinarith);exact P (V (by linarith[h1,h0,(Q:(0:R)<=((N+K1:ℕ):R)⁻¹)]:_<=2*(N:R)⁻¹)) (by rw[mL',<-rI',Pa (H hN) (-(σ+1)) E])
namespace B_
abbrev H2:=hurwitzEM2
abbrev nT:=@norm_em2_tail_term_le
abbrev sT:=@summable_and_tsum_rpow_tail
lemma e2t {a:R}(ha:0<a){M:ℕ}(hM:1<=M){s:K}(hs:1<s.re):Summable (λn:ℕ=>F n a s)/\∑' n,F n a s=H2 a M s:=by
 have sm:=(by rw[<-summable_nat_add_iff 1];exact S_ (λ_=>n0 _) (λn=>by dsimp[F];rw[np Q,neg_re,rG Q];exact inv_anti₀ (rP (H (succ_pos n)) _) (Rp C (cN _) C)) ((summable_nat_rpow_inv.2 hs).comp_injective (add_left_injective 1)):Summable (λn:ℕ=>‖F n a s‖)).of_norm
 have st:=(S_ (λ_=>n0 _) (λn=>nT ha hM C n) ((sT hM C).1.mul_left (1/8:R))).of_norm;let z (n:ℕ):R:=(n:R)+a;let g (n:ℕ):=(z n:K)^(1-s);have fn (L:ℕ):∑ n∈D (M+L),F n a s=(∑ n∈D M,F n a s)+(1/2:K)*F M a s-(1/2:K)*F (M+L) a s+(g (M+L)-g M)/(1-s)-s*(s+1)*∑ n∈D L,tI a M n s:=by induction L with|zero=>simp|succ L ih=>rw[<-add_assoc,sS,ih,sS];have h:=e2s (a:=z (M+L)) (s:=s) Q (by rintro rfl;simp at hs);rw[show z (M+L)+1=z (M+L+1) by dsimp[z];exact ER] at h;dsimp[F,tI,g,z] at h ⊢;linear_combination h+(add_div _ _ (1-s)).symm
 have ad:=(tendsto_add_atTop_nat M).congr λL=>add_comm L M;have tz (w:K)(hw:w.re<0):Tendsto (λL:ℕ=>(z (M+L):K)^w) atTop (nhds 0):=by rw[tendsto_zero_iff_norm_tendsto_zero];exact ((tendsto_rpow_neg_atTop (C:0 < -w.re)).comp (tendsto_atTop_add_const_right _ a ((tendsto_natCast_atTop_atTop (R:=R)).comp ad))).congr λL=>by dsimp;rw[np Q,neg_neg]
 exact ⟨sm,(tendsto_nhds_unique (sm.hasSum.tendsto_sum_nat.comp ad) ((((tC.sub (tC.mul (tz (-s) SC))).add (((tz (1-s) SC).sub tC).div_const (1-s))).sub (tC.mul st.hasSum.tendsto_sum_nat)).congr λL=>(fn L).symm)).trans (by dsimp[H2,hurwitzEM2,F,tI,B2,g,z];rw[mul_zero,sub_zero,zero_sub,<-neg_div_neg_eq _ (1-s),neg_neg,neg_sub];ring)⟩
lemma e2vk {a s t:R}(a0:0<a)(a1:a<=1)(ht:10<=|t|)(hsl:1-(log |t|)^(-0.85:R)<=s)(hsh:s<=2):‖H2 a (ceil (|t|^(1.5:R))) (pt s t)‖<=C0*(log |t|)^(0.8:R)+a^(-s):=by
 set v:=|t|;set L:=log v;set q:=v^(1.5:R);set e:=L^(0.8:R);have t0:0<v:=C;have L2:=l2 ht;have Lp:0<L:=C;have L1:1<=L:=C;have s3:1/3<=s:=by linarith[Z (rA G L2 G:L^(-0.85:R)<=(2:R)^(-(0.85:R))) (by rw[rG G];exact (inv_le_comm₀ Q G).2 (pO (n:=4) G Q (by rw[Pn G 3.4];exact Z (G:((2/3:R)⁻¹)^4<=(2:R)^(3:ℕ)) (rT (2:R) 3▸Re 3 3.4 G))):(2:R)^(-(0.85:R))<=2/3)]
 have s0:0<s:=C;set w:=pt s t;set M:=ceil q;have wr:w.re=s:=(by simp[w,pt]);have hr:(-w).re=-s:=(by simp[w,pt]);have q1:1<=q:=R1 1.5 C;have Mg:q<=M:=le_ceil _;have M2:2<=M:=cast_le.1 (Z (C:(2:R)<=v) (Z (r1 v▸Re 1 1.5 C) Mg));have M1:1<=M:=O;have Ml:(M:R)<=2*q:=by dsimp[M];linarith[q1,cL (Q:0<=q)]
 have hl:‖tl a M w‖<=20:=by
  set z:=(M:R)+a;have z1:1<=z:=by linarith[o M1]
  have t1:‖(z:K)^(1-w)/(w-1)‖<=3:=by rw[norm_div,np Q,show (1-w).re=1-s by simp[w,pt]];have dn:v<=‖w-1‖:=(by simpa[w,pt] using abs_im_le_norm (w-1));exact (dL (t0.trans_le dn)).2 (Z (Z (Z (Re (1-s) (2/3) z1 C) (Rp (C:z<=3*q))) (tL (by dsimp[q];rw[mul_rpow G Q,<-rM t0.le,(E:(1.5:R)*(2/3)=1),r1]) (Y (r1 3▸Re (2/3) 1 G)))) C)
  have t2:‖(1/2:K)*(z:K)^(-w)‖<=1:=by rw[nM,np Q,hr];norm_num;linarith[R0 (-s) z1 C]
  have t3:‖w*(w+1)*∑' n,tI a M n w‖<=16:=by have ⟨s1,s2⟩:=sT M1 s0;let s3':=s1.mul_left (1/8:R);have sn:‖w‖<=2*v:=Z (nA (s:K) (I*t)) (by simp[aP s0];linarith);have hl (n:ℕ):=wr▸nT a0 M1 (wr.symm▸s0) n;have sm:=S_ (λ_=>n0 _) hl s3';have ts:‖∑' n,tI a M n w‖<=(1/4:R)*(M:R)^(-(s+1)):=Z (norm_tsum_le_tsum_norm sm) (Z (sm.tsum_le_tsum hl s3') (by rw[tsum_mul_left];exact P (V s2) (by ring)));have Mp:(M:R)^(-(s+1))<=v^(-2:R):=Z (rA Q Mg C) (by dsimp[q];rw[<-rM t0.le];exact Re _ (-2) C C);rw[nM,nM];exact Z (B (B sn (Z (nA w 1) SC:‖w+1‖<=3*v)) (Z ts (V Mp))) (by rw[rG t0.le,rpow_two];field_simp[t0.ne'];norm_num)
  dsimp[tl];exact Z (nB _ _) (Z (a2 (nA _ _) le_rfl) C)
 have e1':1<=e:=R1 0.8 C;let S (x y:ℕ):=∑ m∈Ioc x y,F m a w;have sp:H2 a M w=(a:K)^(-w)+S 0 (M-1)+tl a M w:=by rw[show H2 a M w=(∑ n∈D M,F n a w)+tl a M w by dsimp[H2,hurwitzEM2,F,tl,tI,B2];ring];congr 1;have h:=sum_range_succ' (λn=>F n a w) (M-1);rw[Nat.sub_add_cancel M1,add_comm] at h;rw[h];dsimp[S];rw[sR];simp[F,add_comm]
 have sm:‖S 0 (M-1)‖<=(C0-20)*e:=by
  by_cases Ls:L<=L0
  . have tr:‖S 0 (M-1)‖<=M:=Z (nl_ 1 λn hn=>by dsimp[F];rw[np Q,hr];exact R0 (-s) (by linarith[o (mO.1 hn).1]) C) (by rw[card_Ioc,Nat.sub_zero,m1];exact mc (sub_le M 1))
    have M2:=Z Ml (V (by dsimp[q];rw[rD t0];exact eL.2 (by linarith only[Ls]):q<=exp (1.5*L0)));dsimp[C0];nlinarith only[tr,M2,e1',(Q:0<=2*exp (1.5*L0))]
  have Lg:L0<=L:=le_of_not_ge Ls;set m:=ceil (exp e);have mg:exp e<=m:=le_ceil _;have m1':1<=m:=cl (e1 Q);let k:=min m (M-1);have k1:1<=k:=le_min m1' O;have hK:(k:R)<=exp (e+1):=Z (mc (min_le_left _ _)) (by dsimp[m];rw[eA];nlinarith only[cL (eP e).le,aE (1:R),e1 (Q:0<=e)]);have ps {x y:R}(hx:1<=x)(hxy:x<=y):x^(1-s)<=y^(L^(-0.85:R)):=by rcases le_or_gt (1-s) 0 with h|h;exact Z (R0 _ hx h) (R1 _ (Z hx hxy) (rN Lp.le _));exact Z (Rp hxy C h.le) (Re _ _ (Z hx hxy) C)
  have p1:‖S 0 k‖<=40*e:=by have tm (n:ℕ)(hn:n∈Ioc 0 k):‖F n a w‖<=exp 2*(1/n):=(by have h:=mO.1 hn;dsimp[F];rw[np Q,hr];exact Z (rA (H h.1) (C:(n:R)<=n+a) C) (tL (by rw[one_div,<-rI',Pa (H h.1) (-s) E]) (Y (Z (ps (o h.1) (Z (mc h.2) hK)) (by rw[<-exp_mul];refine eL.2 ?_;have:=Pa Lp (-0.05) (a:=0.8) (b:=-0.85);dsimp[e];linarith only[R0 (-0.05) L1,R0 (-0.85) L1,this])))));have lK:=P (lL (H k1) hK) (log_exp _);have hl:=sum_inv_Icc_le_log le_rfl k1;rw[cast_one,div_one,div_one] at hl;exact Z (P (Z (nS _ _) (sL tm)) (by rw[<-T,show Ioc 0 k=Icc 1 k by ext;simp;omega])) (Z (B (Z (e3 2) G:exp 2<=9) (Z hl (by linarith only[lK,e1']:log k+1<=4*e))) C)
  have p2:‖S k (M-1)‖<=25:=by
   let i:=ceil (2*L);let J:=2*i;let c (j:ℕ):=min (2^j*m) (M-1);have cov:M-1<=2^J*m:=Z (sub_le M 1) (Z (cast_le.1 (by dsimp[J];exact Z (Z Ml (by dsimp[q];rw[rD t0];exact Z (Y (by linarith only[aE (0.5*L),L2]:(2:R)<=exp (0.5*L))) (by rw[<-eA];exact eL.2 (by linarith only[le_ceil (2*L)])))) (Z (e3 i) (P (X (G:(3:R)<=2^2)) (by rw[<-pM];norm_cast))))) (Nat.le_mul_of_pos_right _ m1'));have cm {x y:ℕ}(h:x<=y):c x<=c y:=min_le_min_right _ (Nat.mul_le_mul_right m (Nat.pow_le_pow_right G h));have hg (K':ℕ):S (c 0) (c K')=∑ j∈D K',S (c j) (c (j+1)):=(by induction K' with|zero=>simp[S]|succ n ih=>rw[sS,<-ih];exact sP (cm O) (cm O) _);have dy:=hg J;rw[show c 0=k by simp[c,k],show c J=M-1 from min_eq_right cov] at dy;rw[dy];refine Z (nl_ (5*L⁻¹) λj _=>?_) (by rw[card_range];exact P (Y (by dsimp[J,i];have:=cL (Q:0<=2*L);exact CR:(J:R)<=5*L)) (by field_simp[Lp.ne'];norm_num))
   by_cases KM:c j<c (j+1)
   . have Ke:c j=2^j*m:=by dsimp[c] at KM ⊢;omega
     let x:R:=(c j:R);have Kg:exp e<=x:=by dsimp[x];rw[Ke];push_cast;exact Z mg (lM (cN _) (one_le_pow₀ G))
     have Kh:x<=q:=by have:=mc (min_le_right (2^j*m) (M-1));rw[cast_sub M1,cast_one] at this;dsimp[x];linarith only[this,cL (Q:0<=q)]
     have Mj:c (j+1)<=2*c j:=(by rw[Ke];exact Z (min_le_left _ _) (by rw[pow_succ];linarith));have c0:1<=c j:=Nat.one_le_cast.1 (Z (e1 Q) Kg);have Ks:x^(1-s)<=exp (1.5*L^(0.15:R)):=P (ps (o c0) Kh) (by dsimp[q];rw[<-rM t0.le,rD t0,mK L,mA,<-rpow_add_one Lp.ne'];norm_num);have he:exp (1.5*L^(0.15:R)-L^(0.2:R))<=L⁻¹:=by rw[show L⁻¹=exp (-log L) by rw[exp_neg,exp_log Lp]];exact eL.2 (by linarith only[ld Lg 3 0.15 0.2,lr Lp (a:=0.1),ld Lg 20 0.1 0.2,(E:L^(0.1:R)/0.1=10*L^(0.1:R))])
     exact Z (P (aD a0.le s0.le Q c0 λL' hL'=>vE ht Lg a0.le a1 Kg Kh (mI.1 hL').1 (Z (mI.1 hL').2 Mj)) (by rw[show x^(-s)*(5*x*exp (-L^(0.2:R)))=5*(x^(-s)*x)*exp (-L^(0.2:R)) by ring,<-rpow_add_one (H c0).ne',neg_add_eq_sub])) (Z (P (Y (V Ks)) (by rw[mA,<-eA,sub_eq_add_neg])) (V he))
   dsimp[S];rw[Ioc_eq_empty KM,sum_empty,norm_zero];exact Q
  dsimp[S];rw[sP (Nat.zero_le _) (min_le_right m (M-1)) _];dsimp[C0];exact Z (nA _ _) (by nlinarith only[p1,p2,e1',(Q:0<=2*exp (1.5*L0))])
 rw[sp];exact Z (nA _ _) (Z (a2 (nA _ _) le_rfl) (by rw[np a0,hr];linarith only[hl,sm,e1']))
end B_
theorem riemannZeta_eq_hurwitzEM2 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = hurwitzEM2 1 N s := by
 let op (c:R):=isOpen_lt (continuous_const (y:=c)) continuous_re;let U:Set K:={z|0<z.re/\z≠1};have Uo:IsOpen U:=(op 0).inter isOpen_ne;have dm:DifferentiableOn K (H2 1 N) U:=λz0 hz0=>by
  let EF:=@Eventually.of_forall;refine DifferentiableAt.differentiableWithinAt ?_;unfold H2 hurwitzEM2
  have c {a:R}(ha:0<a){f:K->K}(hf:DifferentiableAt K f z0):=(hf.hasDerivAt.const_cpow (Or.inl (oN.2 ha.ne'))).differentiableAt;set r:=z0.re/2;have r0:0<r:=half_pos hz0.1;let S:Set K:={w|r<w.re};have So:IsOpen S:=op r;have td:=differentiableOn_tsum_of_summable_norm ((sT hN r0).1.mul_left (1/8:R)) (λn w0 hw0=>by
   set b:R:=((N+n:ℕ):R)+1;have b1:1<=b:=(by linarith[cN (N+n)]);let q (w:K)(x:R):=((b+x:R):K)^(-(w+2));let g (w:K)(x:R):=B2 x*q w x;have cb (w:K):=cc (a:=b) Q (-(w+2));have hm (w:K):CO (g w) (Set.uIcc 0 1):=pC.mul (cb w);have ms {f:R->K}(h:CO f (Set.uIcc 0 1)):=(h.aestronglyMeasurable (μ:=volume) (by rw[uC G];exact measurableSet_Icc)).mono_set Set.uIoc_subset_uIcc
   exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=g) (F':=λw x=>B2 x*(q w x*Complex.log ((b+x:R):K)*(-1))) (bound:=λ_=>b+1) (s:=S) (So.mem_nhds hw0) (EF λw=>ms (hm w)) (hm w0).intervalIntegrable (ms (pC.mul (((cb w0).mul (λx hx=>by rw[uC G] at hx;exact (Complex.hasDerivAt_log (Or.inl (by simp;linarith only[b1,hx.1]))).continuousAt.comp_continuousWithinAt (by fun_prop))).mul continuousOn_const))) (EF λx hx w hw=>by
    rw[uO G] at hx;have c1_:1<=b+x:=(by linarith only[b1,hx.1]);have cp:0<b+x:=C;dsimp[S] at hw;rw[nM,nM,nM,norm_neg,norm_one,m1,nr,np cp,<-ofReal_log cp.le,nr];exact P (B (aL.2 (by constructor<;>nlinarith only[hx.1,hx.2]):|(x^2-x)/2|<=1) (B (R0 _ c1_ SC:(b+x)^(-(w+2)).re<=1) (by rw[aN (l0 c1_)];linarith only[log_le_sub_one_of_pos cp,hx.2]:|log (b+x)|<=b+1))) E) intervalIntegrable_const (EF λx hx w _=>by rw[uO G] at hx;exact (((hI w).add_const 2).neg.const_cpow (Or.inl (oN.2 (by linarith only[b1,hx.1]:0<b+x).ne'))).const_mul _)).2.differentiableAt.differentiableWithinAt) So λn w hw=>Z (nT one_pos hN (lt_trans r0 hw) n) (V (Re _ _ (o (O:1<=N+n)) (by dsimp[S] at hw;linarith only[hw])))
  let d:=differentiableAt_id (𝕜:=K) (x:=z0);let k (c:K):=differentiableAt_const c (𝕜:=K) (x:=z0);exact (((DifferentiableAt.fun_sum λ_ _=>c Q d.neg).add ((c Q ((k _).sub d)).div (d.sub (k _)) (sub_ne_zero.2 hz0.2))).add ((k _).mul (c Q d.neg))).sub ((d.mul (d.add (k _))).mul (td.differentiableAt (So.mem_nhds (half_lt_self hz0.1))))
 exact ((DifferentiableOn.analyticOnNhd (λ_ hz=>(differentiableAt_riemannZeta hz.2).differentiableWithinAt) Uo).eqOn_of_preconnected_of_eventuallyEq (dm.analyticOnNhd Uo) (by let r:=Complex.reLm.isLinear;let i:=Complex.imLm.isLinear;let h0:=convex_halfSpace_gt r 0;rw[show U=({z:K|0<z.re/\z.re<1}∪{z|0<z.re/\0<z.im})∪({z|1<z.re}∪{z|0<z.re/\z.im<0}) by ext z;simp[U,Complex.ext_iff];grind];exact ((h0.inter (convex_halfSpace_lt r 1)).isPreconnected.union ((1/2:K)+I) G (by simp) (h0.inter (convex_halfSpace_gt i 0)).isPreconnected).union (2+I) (by simp) (by simp) ((convex_halfSpace_gt r 1).isPreconnected.union (2-I) (by simp) (by simp) (h0.inter (convex_halfSpace_lt i 0)).isPreconnected)) ⟨(G:(0:R)<(2:K).re),G⟩ (by filter_upwards [(op 1).mem_nhds (G:(1:R)<(2:K).re)] with z hz;have ⟨sm,he⟩:=e2t one_pos hN hz;rw[zeta_eq_tsum_one_div_nat_cpow hz,<-he];have eq (n:ℕ):1/((n+1:ℕ):K)^z=F n 1 z:=(by simp[F,cpow_neg]);rw[((summable_nat_add_iff (f:=λn:ℕ=>1/(n:K)^z) 1).1 (sm.congr λn=>(eq n).symm)).tsum_eq_zero_add,cast_zero,zero_cpow (by rintro rfl;simp at hz;linarith),div_zero,zero_add];exact tsum_congr eq)) ⟨hs,hs1⟩
theorem riemannZeta_vk_bound :
    ∃ C > 0, ∀ σ t : ℝ, 10 ≤ |t| → 1 - (Real.log |t|) ^ (-(0.85 : ℝ)) ≤ σ → σ ≤ 2 →
      ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ C * (Real.log |t|) ^ (0.8 : ℝ) := by
 refine ⟨C0+1,Q,λσ t ht hsl hsh=>?_⟩
 have:=l2 ht;have s0:0<σ:=(by linarith[rpow_lt_one_of_one_lt_of_neg (C:1<log |t|) (G:(-(0.85:R))<0)]);rw[show ((σ:K)+I*t)=pt σ t from rfl,riemannZeta_eq_hurwitzEM2 (cl (R1 1.5 (C:1<=|t|))) (by simp[pt,s0]) (λh=>by have:=cA Complex.im h;simp[pt] at this;rw[this,abs_zero] at ht;linarith)];have hb:=e2vk one_pos le_rfl ht hsl hsh;rw[one_rpow] at hb;linarith[R1 0.8 (C:1<=log |t|)]
theorem pretDist_one_char_ge :
    ∃ C_abs > 0, ∀ {q : ℕ}, 1 ≤ q → ∀ (χ : DirichletCharacter ℂ q) {X : ℕ}, 100 ≤ X →
      ∀ u : ℝ, 10 ≤ |u| → |u| ≤ 3 * (X : ℝ) →
      0.15 * Real.log (Real.log (X : ℝ)) - Real.log (q : ℝ) - C_abs ≤
        EDP.M02a.pretDistSq (fun _ => 1) (fun n => χ n * ((n : ℂ) ^ (Complex.I * (u : ℂ)))) X := by
 set c:=C0+1;refine ⟨176+max (log (2*c)) 0,Q,λ{q} hq χ {X} hX u u1 u2=>?_⟩
 have:NeZero q:=⟨O⟩;have q0:=H hq;have un:I*u≠0:=mul_ne_zero I_ne_zero (oN.2 (abs_ne_zero.1 (C:|u|≠0)));let f:ℕ→*₀ K:={ toFun:=λn=>χ n*((n:K)^(I*u)),map_zero':=by simp[zero_cpow un],map_one':=by simp,map_mul':=λa b=>by rw[cast_mul,map_mul,cast_mul,<-oN_,<-oN_,mC (cN a) (cN b)];ring };have f1 (n:ℕ):‖f n‖<=1:=(by by_cases hn:n=0;simp[f,hn,zero_cpow un];dsimp[f];rw[nM,norm_natCast_cpow_of_pos (O:0<n)];simpa using chi_n χ n);have ⟨Fn,EP⟩:=euler_product_pretDist_approx f f1 (O:3<=X);set s:=1+1/log X;set w:=pt s (-u);have lx:1<=log X:=Z G (l2 (mc (O:10<=X)));have:0<1/log X:=Q;have:1/log X<=1:=div_le_one_of_le₀ lx C;have s1:1<s:=C;have s2:s<=2:=C;have wr:w.re=s:=(by simp[w,pt]);let g (n:ℕ):=f n/(((n:R)^s:R):K);let M:=ceil (|u|^(1.5:R));have sn:=S_ (λn:ℕ=>n0 (g n)) (λn=>by dsimp[g];rw[norm_div,nr,aN (rN (cN _) _),<-one_div];exact div_le_div_of_nonneg_right (f1 _) (rN (cN _) _)) (summable_nat_rpow_inv.2 s1)
 have f2 (a:ℕ)(_:a∈D q):Summable (λm:ℕ=>g (q*m+(a+1))):=(sn.comp_injective (i:=λm=>q*m+(a+1)) (λ_ _ h=>mul_left_cancel₀ (O:q≠0) (add_right_cancel h))).of_norm;have dc:∑' n,g n=∑ a∈D q,χ (a+1)*((q:K)^(-w))*H2 (((a+1:ℕ):R)/q) M w:=(by
  rw[<-W (f:=λa=>∑' m,g (q*m+(a+1))) λa _=>by let r:=((a+1:ℕ):R)/q;rw[<-((e2t (div_pos (H (O:1<=a+1)) q0) (cl (R1 1.5 (C:1<=|u|))) (by rwa[wr])).2),<-tsum_mul_left];exact tsum_congr λm=>by set n:=q*m+(a+1);have p0:=H (O:1<=n);dsimp[g,f,F];rw[show χ (n:ZMod q)=χ (a+1) by simp[n],mul_div_assoc,ofReal_cpow p0.le,oN_,<-cpow_sub _ _ (cast_ne_zero.2 O),show (I*u:K)-(s:K)=-w by dsimp[w,pt];exact ER,<-oN_,show (n:R)=q*(m+r) by dsimp[n,r];push_cast;field_simp[q0.ne'],ofReal_mul,mC q0.le Q,oN_];ring,<-Summable.tsum_finsetSum f2];have hf (k:ℕ):∑ n∈D (q*k+1),g n=∑ m∈D k,∑ a∈D q,g (q*m+(a+1)):=(by induction k with|zero=>simp[g]|succ k ih=>rw[(E:q*(k+1)+1=(q*k+1)+q),sum_range_add,ih,sS,add_left_cancel_iff];exact W λk _=>cA g O)
  exact tendsto_nhds_unique (sn.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (λk=>le_succ_of_le (Nat.le_mul_of_pos_left k hq)) tendsto_id)) ((summable_sum f2).hasSum.tendsto_sum_nat.congr λk=>(hf k).symm))
 have lu:log |u|<=2*log X:=P (lL (C:0 < |u|) (by have:=mc hX;nlinarith:|u|<=(X:R)^2)) (by rw[log_pow];norm_num);have fl:‖∑' n,g n‖<=2*c*q*(log X)^(0.8:R):=Z (by rw[dc];let L:=log |u|;have L2:=l2 u1;have L8:=R1 0.8 (C:1<=L);exact P (nl_ (c*L^(0.8:R)) λa ha=>by have a0:=div_pos (H (succ_pos a)) q0;have hE:=e2vk a0 (div_le_one_of_le₀ (mc (succ_le_of_lt (mN.1 ha))) q0.le) (by rwa[a_]:10<=|-u|) (by rw[a_];linarith[(Q:0<=L^(-0.85:R))]) s2;rw[a_] at hE;rw[nM,nM,norm_natCast_cpow_of_pos hq,neg_re,wr,<-Nat.cast_add_one];refine Z (B (mul_le_of_le_one_left (rN (cN q) (-s)) (chi_n χ (a+1))) hE) ?_;rw[mul_add,<-mul_rpow q0.le a0.le,mul_div_cancel₀ _ q0.ne'];linarith[mul_le_of_le_one_left (Q:0<=C0*L^(0.8:R)) (R0 (-s) (o hq) C),R0 (-s) (o (succ_pos a)) C]) (by rw[card_range];ring):_<=c*q*(log |u|)^(0.8:R)) (P (V (Z (P (Rp lu (l0 C)) (mul_rpow G C)) (Y (r1 2▸Re 0.8 1 G)))) E)
 have lf:=P (lL (norm_pos_iff.2 Fn) fl) (by rw[log_mul Q Q,log_mul Q q0.ne',log_rpow C]);have e:=(aL.1 EP).1;rw[pretDistSq_symm] at e;dsimp[f,g] at lf e;linarith[l0 lx,le_max_left (log (2*c)) 0]
end
end EDP.M03b
end
section
open Finset Metric Real DirichletCharacter LSeries
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
open ArithmeticFunction hiding log
open Complex (I reCLM ofReal_re mul_re add_re neg_re star_def conj_re div_ofReal_re ofReal_cpow ofReal_ne_zero re im reCLM_apply re_tsum ext re_le_norm)
namespace EDP.M03c
noncomputable section
private abbrev R:=ℝ
private abbrev C:=ℂ
private abbrev N:=ℕ
private abbrev Z:=riemannZeta
private abbrev H (f:C->C) (s:Set C):=DifferentiableOn C f s
private abbrev B0:=ball (0:C)
private abbrev K0:=closedBall (0:C)
private abbrev S0:=sphere (0:C)
private abbrev pt (s t:R):C:=(s:C)+I*(t:C)
private abbrev Lg (t:R):=log (|t|+12)
private abbrev r1:=Complex.abs_re_le_norm
private abbrev i1:=Complex.abs_im_le_norm
private abbrev bn {a x:C} {r:R} (h:x∈ball a r):=isOpen_ball.mem_nhds h
private abbrev mL {a b c:R} (h:a<=b) (hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_left h hc
private abbrev mR {a b c:R} (h:a<=b) (hc:0<=c:=by positivity):=mul_le_mul_of_nonneg_right h hc
private abbrev dL {a b c:R} (h:a<=b) (hc:0<=c:=by positivity):=div_le_div_of_nonneg_right h hc
private abbrev nM:=@norm_mul
private abbrev n0:=@norm_nonneg
private abbrev lL:=@log_le_log
private abbrev lN:=@log_nonneg
private abbrev rN:=@rpow_nonneg
private abbrev rP:=@rpow_pos_of_pos
private abbrev rle (a b:R) {x:R} (hx:1<=x) (h:a<=b:=by norm_num):=rpow_le_rpow_of_exponent_le hx h
private abbrev r1l (a:R) {x:R} (hx:1<=x) (h:0<=a:=by norm_num):=one_le_rpow hx h
private abbrev rl1 (a:R) {x:R} (hx:1<=x) (h:a<=0:=by norm_num):=rpow_le_one_of_one_le_of_nonpos hx h
private abbrev dA:=@DifferentiableOn.differentiableAt
private abbrev dW:=@DifferentiableAt.differentiableWithinAt
private abbrev znz {s:C} (h:1<=s.re):=riemannZeta_ne_zero_of_one_le_re h
private abbrev mB0:=@mem_ball_zero_iff
private abbrev mC0:=@mem_closedBall_zero_iff
private abbrev mC:=@mem_closedBall
private abbrev mP:=@mem_primesUpTo
private abbrev aL:=@abs_le
private abbrev aP:=@abs_of_pos
private abbrev lD:=@logDeriv_apply
private abbrev nP:=@norm_pos_iff
private abbrev nS:=@Complex.normSq_eq_norm_sq
private abbrev cN:=@Nat.cast_nonneg
private abbrev pN:=@Nat.pos_of_ne_zero
private abbrev dZ:=@differentiableAt_riemannZeta
private abbrev cA:=@congrArg
private abbrev oN:=@Complex.ofReal_natCast
private abbrev vmE:=@LSeries_vonMangoldt_eq_deriv_riemannZeta_div
private abbrev vmS:=@LSeriesSummable_vonMangoldt
private abbrev lz1:=@LSeries_one_eq_riemannZeta
private abbrev mxL:=@le_max_left
private abbrev mxR:=@le_max_right
private abbrev ls1:=@log_le_sub_one_of_pos
private abbrev rc (a b c d:R):Set C:=Set.Icc a b ×ℂ Set.Icc c d
private abbrev cRP {a b c d:R}:IsCompact (rc a b c d):=isCompact_Icc.reProdIm isCompact_Icc
private lemma cnr (x:R):‖(x:C)‖=|x|:=by rw[Complex.norm_real,norm_eq_abs]
private lemma ne1 {n:N} (h:0<n) (t:R):‖(n:C)^(I*(t:C))‖=1:=by rw[Complex.norm_natCast_cpow_of_pos h];simp
private lemma l2 {x:R} (h:10<=x:=by linarith):2<=log x:=log_exp 2 ▸ lL (exp_pos 2) ((by rw[<-one_add_one_eq_two,exp_add];nlinarith[exp_one_lt_d9,exp_pos 1]:exp 2<=10).trans h)
private lemma l2t (t:R):2<=Lg t:=l2 (by linarith[abs_nonneg t])
private lemma lsq {a b:R} (ha:0<a) (h:a<=b^(2:N)):log a<=2*log b:=(lL ha h).trans (by rw[log_pow];push_cast;rfl)
private lemma div_rn {x c b e:R} (hb:0<b):x/(c*b^(-e))=(x/c)*b^e:=by rw[rpow_neg hb.le,div_mul_eq_div_div,div_inv_eq_mul]
private lemma rnh (e:R) {a b:R} (ha:0<a) (hb:0<b) (hab:a<=2*b) (h0:0<=e:=by norm_num) (h1:e<=1:=by norm_num):(1/2:R)*b^(-e)<=a^(-e):=by
 have h:=rpow_le_rpow_of_nonpos ha hab (neg_nonpos.2 h0);rw[mul_rpow (by norm_num) hb.le] at h
 exact (mR (by rw[show (1/2:R)=(2:R)^(-1:R) by norm_num];exact rle (-1) (-e) (by norm_num) (by linarith))).trans h
private lemma rpt (z:C):(z.re:C)+I*(z.im:C)=z:=ext (by simp) (by simp)
private lemma pt1 {s u:R} (h:0 < |u|:=by linarith):pt s u≠1:=λe=>by simp[pt,Complex.ext_iff] at e;simp[e.2] at h
private lemma imlo {k a b:R} (h:k+|b|<=|a|:=by linarith):k<=|a+b|:=by have:=abs_sub_abs_le_abs_sub a (-b);rw[sub_neg_eq_add,abs_neg] at this;linarith
private lemma ld_af {f:C->C} {a w:C} {r:R} (h:DifferentiableAt C f (a+(r:C)*w)):
 logDeriv (λu=>f (a+(r:C)*u)) w=(r:C)*logDeriv f (a+(r:C)*w):=by
 rw[show (λu=>f (a+(r:C)*u))=f∘(λu=>a+(r:C)*u) from rfl,logDeriv_comp (g:=λu=>a+(r:C)*u) h (by fun_prop)];simp[mul_comm]
private lemma zsh {s u r t:R} (hr:0<=r) (h:10+r*t<=|u|:=by linarith):H (λw=>Z (pt s u+(r:C)*w)) (B0 t):=λw hw=>
 dW ((dZ λe=>by have h2:=imlo (k:=10) (a:=u) (b:=r*w.im) (by rw[abs_mul,abs_of_nonneg hr];nlinarith[i1 w,mB0.1 hw]);rw[show u+r*w.im=0 by simpa[pt] using cA im e,abs_zero] at h2;linarith).comp w (by fun_prop))
section
variable {f:C->C} {M:R}
private lemma ldb0 {r:R} (hr:0<r) (hM:1<=M) (hd:H f (B0 r)) (hn:∀z∈B0 r,f z≠0) (hb:∀z∈B0 r,‖f z‖<=M*‖f 0‖):
 ∀z∈K0 (2*r/3),‖logDeriv f z‖<=60*(log M+1)/r:=by
 obtain ⟨F,hF⟩:=((hd.deriv isOpen_ball).div hd hn).isExactOn_ball
 let q z:=F z-F 0;have hg z (hz:z∈B0 r):=(hF z hz).sub_const (F 0)
 have hq w (hw:w∈B0 r):HasDerivAt (λu=>f u*Complex.exp (-q u)) 0 w:=((dA hd (bn hw)).hasDerivAt.mul (hg w hw).neg.cexp).congr_deriv (by dsimp;field_simp[hn w hw];ring)
 let M':=log M+1;have hM':0<M':=(by linarith[lN hM]);have go:H q (B0 r):=λw hw=>dW (hg w hw).differentiableAt;intro z hz
 have cd:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (C:=10*M') (by positivity:0<r/6) (go.diffContOnCl_ball λw hw=>by rw[mem_ball];linarith[dist_triangle w z 0,mC.1 hw,mC.1 hz]) λw hw=>by
  have:‖w‖<=5*r/6:=(by rw[<-dist_zero_right];linarith[dist_triangle w z 0,mem_sphere.1 hw,mC.1 hz])
  refine (Complex.borelCaratheodory_zero hM' go (λu hu=>by
   have h:=cA norm (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:C) r).isPreconnected (λw hw=>dW (hq w hw).differentiableAt) (λw hw=>(hq w hw).deriv) hu (mem_ball_self hr))
   simp[Complex.norm_exp,exp_neg,show q 0=0 by simp[q]] at h;rw[mul_inv_eq_iff_eq_mul₀ (exp_pos _).ne'] at h
   show (q u).re<=M';linarith[(le_log_iff_exp_le (by linarith:0<M)).2 (le_of_mul_le_mul_right (by linarith[hb u hu]) (nP.2 (hn 0 (mem_ball_self hr))))]) hr (mB0.2 (by linarith)) (by simp[q])).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
 rw[(hg z (by rw[mem_ball];linarith[mC.1 hz])).deriv] at cd;change ‖logDeriv f z‖<=_ at cd;rwa[show 10*M'/(r/6)=60*M'/r by ring] at cd
private lemma landau1 (hM:1<=M) (hf:H f (B0 (3/2))) (hf0:f 0≠0) (hbd:∀z∈S0 1,‖f z‖<=M*‖f 0‖)
 (hz:∀p∈K0 (1/2),f p=0->p.re<0):-(logDeriv f 0).re<=120*(log M+1)/\
 ∀u,0<u->u<=1/4->f ((-u:R):C)=0->-(logDeriv f 0).re<=120*(log M+1)-15/16*(1/u):=by
 have b0:(0:C)∈B0 (3/2):=mem_ball_self (by norm_num)
 have mm {g:C->C} {B:R} (hg:H g (B0 (3/2))) (hb:∀w∈S0 1,‖g w‖<=B) {z:C} (hz:z∈K0 1):‖g z‖<=B:=
  Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x:=(0:C)) (r:=1)) (hg.diffContOnCl_ball λw hw=>by rw[mem_ball];linarith[mC.1 hw])
   (λw hw=>hb w (by rwa[frontier_ball (0:C) one_ne_zero] at hw)) (by rwa[closure_ball (0:C) one_ne_zero])
 have st {g:C->C} {p:C} (hg:H g (B0 (3/2))) (hg0:g 0≠0) (hp:p∈K0 (1/2)) (gp:g p=0):
  ∃g1:C->C,H g1 (B0 (3/2))/\g1 0≠0/\(∀z∈K0 (1/2),g1 z=0->g z=0)/\(∀z∈S0 1,‖g1 z‖=‖g z‖)/\
  2*‖g 0‖<=‖g1 0‖/\(logDeriv g 0).re=(logDeriv g1 0).re+(-(p.re/‖p‖^2)+p.re):=by
  let q z:=1-star p*z;let g1 z:=dslope g p z*q z
  have p0:p≠0:=λh=>hg0 (h ▸ gp);have qd:Differentiable C q:=(by dsimp[q];fun_prop);have q0:q 0=1:=(by simp[q])
  have gd:=((Complex.differentiableOn_dslope (bn (by rw[mem_ball];linarith[mC.1 hp]:p∈B0 (3/2)))).2 hg).mul qd.differentiableOn
  have hf z:g1 z*(z-p)=g z*q z:=(by dsimp[g1];have:=sub_smul_dslope_of_zero gp z;simp only[smul_eq_mul] at this;rw[mul_right_comm,mul_comm _ (z-p),this])
  have g0:g1 0≠0:=λh=>hg0 (by simpa[h,q0] using (hf 0).symm)
  refine ⟨g1,gd,g0,λz hz h0=>(mul_eq_zero.1 (by simpa[h0] using (hf z).symm)).resolve_right λe=>by have hn:=cA norm (sub_eq_zero.1 e);rw[norm_one,nM,norm_star] at hn;nlinarith[mC0.1 hp,mC0.1 hz,n0 p,n0 z],λz hz=>?_,?_,?_⟩
  . have h2:=mem_sphere_zero_iff_norm.1 hz
    have hb:‖q z‖=‖z-p‖:=(by rw[show q z=z*star (z-p) by dsimp only[q];rw[star_sub,mul_sub,show z*star z=1 by rw[star_def,Complex.mul_conj,nS,h2];norm_num];ring,nM,h2,one_mul,norm_star])
    have h:=cA norm (hf z);rw[nM (g1 z),nM (g z),hb] at h;exact mul_right_cancel₀ (nP.2 (sub_ne_zero.2 λe=>by subst e;linarith[mC0.1 hp])).ne' h
  . have h:=cA norm (hf 0);rw[nM (g1 0),nM (g 0),zero_sub,norm_neg,q0,norm_one,mul_one] at h;nlinarith[mC0.1 hp,n0 (g1 0)]
  . have hl:=cA (logDeriv · 0) (funext hf)
    rw[logDeriv_mul 0 g0 (by simp[p0]) (dA gd (bn b0)) (by fun_prop),logDeriv_mul 0 hg0 (by simp[q0]) (dA hg (bn b0)) (qd 0),lD (·-p),lD q] at hl
    have:=cA re hl;simp[q,one_div,Complex.inv_re,nS] at this;linarith
 have bs:∀k:N,∀(g:C->C)(B:R),H g (B0 (3/2))->g 0≠0->(∀z∈S0 1,‖g z‖<=B)->B<=M*‖g 0‖->B<2^k*‖g 0‖->
  (∀p∈K0 (1/2),g p=0->p.re<0)->-(logDeriv g 0).re<=120*(log M+1):=by
  intro k;induction k with
  | zero => intro g B hg _ hb _ hl _;have:=mm hg hb (mem_closedBall_self zero_le_one);simp at hl;linarith
  | succ k ih =>
   intro g B hg hg0 hb bM hl gz;by_cases ex:∃p∈K0 (1/2),g p=0
   . obtain ⟨p,hp,gp⟩:=ex;obtain ⟨g1,d,n,z,sp,le,ld⟩:=st hg hg0 hp gp
     have ih':=ih g1 B d n (λw hw=>sp w hw ▸ hb w hw) (by nlinarith[le,hM,n0 (g 0)]) (hl.trans_le (by rw[pow_succ,mul_assoc];exact mL le)) (λq hq h0=>gz q hq (z q hq h0))
     have pr:=gz p hp gp;have p0:0<‖p‖:=nP.2 λe=>by simp[e] at pr
     have:p.re/‖p‖^2<=p.re:=(div_le_iff₀ (sq_pos_of_pos p0)).2 (by have:‖p‖^2<=1:=(by nlinarith[mC0.1 hp]);nlinarith);linarith
   . push Not at ex
     have:=ldb0 (by norm_num:0<(1/2:R)) hM (hg.mono (ball_subset_ball (by norm_num))) (λz hz=>ex z (ball_subset_closedBall hz)) (λz hz=>(mm hg hb (mC0.2 (by linarith[mB0.1 hz]))).trans bM) 0 (mem_closedBall_self (by norm_num))
     linarith[(aL.1 (r1 (logDeriv g 0))).1]
 have hk:M<2^Nat.ceil M:=(Nat.le_ceil M).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
 refine ⟨bs _ f (M*‖f 0‖) hf hf0 hbd le_rfl (mul_lt_mul_of_pos_right hk (nP.2 hf0)) hz,λu u0 ur fu=>?_⟩
 have hp:((-u:R):C)∈K0 (1/2):=(by rw[mC0,cnr,abs_neg,aP u0];linarith);obtain ⟨g1,d,n,z,sp,le,ld⟩:=st hf hf0 hp fu
 have hb:=bs _ g1 (M*‖g1 0‖) d n (λw hw=>sp w hw ▸ (hbd w hw).trans (by nlinarith[le,hM,n0 (f 0)])) le_rfl (mul_lt_mul_of_pos_right hk (nP.2 n)) (λq hq h0=>hz q hq (z q hq h0))
 rw[ofReal_re,cnr,abs_neg,aP u0,neg_div,neg_neg,sq,div_mul_eq_div_div,div_self u0.ne'] at ld
 have:u<=(1/16)*(1/u):=(by rw[mul_one_div,le_div_iff₀ u0];nlinarith);linarith
end
noncomputable def zetaG (s : ℂ) : ℂ :=
  Function.update (fun z => (z - 1) * riemannZeta z) 1 1 s
private abbrev zG:=zetaG
lemma zetaG_apply_ne_one {s : ℂ} (hs : s ≠ 1) : zetaG s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
private abbrev z1:=@zetaG_apply_ne_one
lemma zetaG_one : zetaG 1 = 1 := Function.update_self _ _ _
lemma differentiable_zetaG : Differentiable ℂ zetaG := λs=>by
 have h (z:C) (hz:z≠1):DifferentiableAt C zG z:=((differentiableAt_id.sub_const 1).mul (dZ hz)).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hz) λ_=>z1)
 rcases ne_or_eq s 1 with hs|rfl;. exact h s hs
 refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (Filter.eventually_of_mem self_mem_nhdsWithin h) ?_).differentiableAt
 rw[show zG=Function.update (λz=>(z-1)*Z z) 1 1 from rfl,continuousAt_update_same];exact riemannZeta_residue_one
private abbrev gD:=differentiable_zetaG
lemma zetaG_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaG s ≠ 0 := by
 rcases eq_or_ne s 1 with rfl|h;. simp[zetaG_one]
 rw[z1 h];exact mul_ne_zero (sub_ne_zero.2 h) (znz hs)
private abbrev gnz {s:C} (h:1<=s.re):=zetaG_ne_zero_of_one_le_re h
lemma zeta_logDeriv_add_pole_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s + 1 / (s - 1) = deriv zetaG s / zetaG s := by
 rw[((((hasDerivAt_id s).sub_const 1).mul (dZ hs1).hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hs1) λ_=>z1)).deriv,z1 hs1];dsimp;field_simp[sub_ne_zero.2 hs1,hζ];ring
private lemma gLM {s:Set C} (hc:IsCompact s) (he:s.Nonempty) (h:∀z∈s,zG z≠0):∃M,0<=M/\∀z∈s,‖deriv zG z/zG z‖<=M:=by
 obtain ⟨w,_,hw⟩:=hc.exists_isMaxOn he (gD.deriv.continuous.continuousOn.div gD.continuous.continuousOn h).norm;exact ⟨_,n0 _,hw⟩
private lemma ls_le {f:N->C} {g:N->R} {s:R} (t:R) (hf:LSeriesSummable f (pt s t)) (hg:LSeriesSummable (λn=>(g n:C)) (s:C))
 (h:∀n,n≠0->‖f n‖<=g n):‖LSeries f (pt s t)‖<=(LSeries (λn=>(g n:C)) (s:C)).re:=by
 unfold LSeries;rw[re_tsum hg]
 refine (norm_tsum_le_tsum_norm hf.norm).trans ((hf.norm.tsum_le_tsum (λn=>?_) (reCLM.summable hg)).trans_eq (by simp[reCLM_apply]))
 rcases eq_or_ne n 0 with rfl|hn;. simp[term]
 have hp:(0:R)<n:=Nat.cast_pos.2 (pN hn);simp[term_of_ne_zero hn,Complex.norm_natCast_cpow_of_pos (pN hn),pt,reCLM_apply]
 rw[<-oN n,<-ofReal_cpow hp.le,div_ofReal_re,ofReal_re];exact dL (h n hn)
private lemma zeta_341 {s:R} (hs:1<s) (t:R):0<=3*(-logDeriv Z (s:C)).re+4*(-logDeriv Z (pt s t)).re+(-logDeriv Z (pt s (2*t))).re:=by
 let v (k:N):C:=(vonMangoldt k:C);have hr u:1<(pt s u).re:=(by simp[hs]);let sm u:=vmS (hr u)
 have he u:(-logDeriv Z (pt s u)).re=∑' n:N,(term v (pt s u) n).re:=(by rw[<-re_tsum (sm u),show ∑' n,term _ _ n=LSeries _ _ from rfl,vmE (hr u),lD,neg_div])
 rw[show (s:C)=pt s 0 by simp[pt],he 0,he t,he (2*t)]
 have sm' u:Summable (λn=>(term v (pt s u) n).re):=by simpa[reCLM_apply] using reCLM.summable (sm u)
 have s0:=(sm' 0).mul_left 3;have s1:=(sm' t).mul_left 4
 rw[<-tsum_mul_left,<-tsum_mul_left,<-s0.tsum_add s1,<-(s0.add s1).tsum_add (sm' (2*t))]
 refine tsum_nonneg λn=>?_
 rcases eq_or_ne n 0 with rfl|hn;. simp[term]
 simp only[term_of_ne_zero hn];have hp:(0:R)<n:=Nat.cast_pos.2 (pN hn)
 have tr u:(v n/(n:C)^(pt s u)).re=vonMangoldt n*(n:R)^(-s)*cos (u*log n):=by
  rw[div_eq_mul_inv,<-Complex.cpow_neg,<-oN n,Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 hp.ne'),<-Complex.ofReal_log hp.le,
   show ((log n:R):C)*-(pt s u)=((log n*(-s):R):C)+((-(u*log n):R):C)*I by dsimp[pt];push_cast;ring,
   Complex.exp_add,Complex.exp_ofReal_mul_I,<-Complex.ofReal_exp,<-mul_assoc,<-Complex.ofReal_mul,Complex.re_ofReal_mul]
  simp only[add_re,ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,cos_neg,<-rpow_def_of_pos hp]
 rw[tr 0,tr t,tr (2*t),zero_mul,cos_zero,mul_one,show 2*t*log n=2*(t*log n) by ring,cos_two_mul]
 nlinarith[sq_nonneg (1+cos (t*log n)),mul_nonneg (vonMangoldt_nonneg (n:=n)) (rN hp.le (-s))]
private lemma lM_bd {K L a:R} (e e':R) (hK:1<=K) (hL:2<=L) (ha:0<a) (ha1:a<=1:=by linarith) (he:e+0.01=e':=by norm_num):
 (log (K*L^(1.66:R)/a)+1)*L^e<=(log K+200+log (1/a))*L^e':=by
 have h0:0<L:=(by linarith);have h:=ls1 (rP h0 (0.01:R));rw[log_rpow h0] at h
 have h1:log (K*L^(1.66:R)/a)+1<=(log K+200+log (1/a))*L^(0.01:R):=(by rw[div_eq_mul_inv,<-one_div,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_rpow h0];nlinarith[r1l 0.01 (by linarith:1<=L),lN hK,lN ((one_le_div ha).2 ha1)])
 exact (mR h1 (rN h0.le e)).trans_eq (by rw[mul_assoc,<-rpow_add h0,add_comm (0.01:R),he])
private lemma vk_c:∃C0 K:R,0<C0/\1<=K/\(∀s:R,1<s->s<=2->(-logDeriv Z (s:C)).re<=1/(s-1)+C0)/\
 (∀{a t u:R}{w:C},0<a->a<=1/16->12 < |t|->|t|<=|u|->|u|<=2*|t|->‖w‖<=(1/4)*(Lg t)^(-0.85:R)->
  ‖Z (pt (1+a*(Lg t)^(-0.86:R)) u+w)‖<=(K*(Lg t)^(1.66:R)/a)*‖Z (pt (1+a*(Lg t)^(-0.86:R)) u)‖):=by
 have he1:(rc 1 2 0 0).Nonempty:=⟨1,⟨le_rfl,by norm_num⟩,by simp⟩
 obtain ⟨w1,_,hw1⟩:=cRP.exists_isMaxOn he1 gD.continuous.norm.continuousOn;obtain ⟨C2,_,h2⟩:=gLM cRP he1 λz hz=>gnz hz.1.1
 let C0:R:=max ‖zG w1‖ C2+1;obtain ⟨V,hV,vk⟩:=EDP.M03b.riemannZeta_vk_bound;let K:R:=max 1 (2^(0.8:R)*V*C0)
 refine ⟨C0,K,by positivity,mxL _ _,λs h1 h2'=>?_,λ{a t u w} ha ha1 ht hu1 hu2 hw=>?_⟩
 . have h:=cA re (zeta_logDeriv_add_pole_eq (s:=(s:C)) (by exact_mod_cast h1.ne') (znz (by simpa using h1.le)))
   rw[add_re,show (1:C)/((s:C)-1)=((1/(s-1):R):C) by push_cast;rfl,ofReal_re] at h
   rw[neg_re,lD];dsimp[C0];linarith[(aL.1 ((r1 _).trans (h2 (s:C) ⟨⟨by simp[h1.le],by simp[h2']⟩,by simp⟩))).1,mxR ‖zG w1‖ C2]
 . set L:=Lg t;have L1:1<=L:=(by linarith[l2t t]);have L0:0<L:=(by linarith)
   have f5:=rl1 (-0.85) L1;have f6:=rl1 (-0.86) L1;let e:=L^(-0.86:R);set s:=1+a*e;let z:=pt s u+w
   have s1:1<s:=(by dsimp[s,e];linarith[mul_pos ha (rP L0 (-0.86))])
   have wr:=(r1 w).trans hw;have wi:=(i1 w).trans hw;have zr:z.re=1+a*L^(-0.86:R)+w.re:=(by simp[z,pt,s,e]);have zim:z.im=u+w.im:=(by simp[z,pt])
   have hi:10<=|z.im|:=(by rw[zim];exact imlo)
   have hl:log |z.im|<=2*L:=lsq (by linarith) (by rw[zim];nlinarith[abs_add_le u w.im])
   have h1:=vk z.re z.im hi (by have:=rnh 0.85 (by linarith[l2 hi]) L0 hl;nlinarith[(aL.1 wr).1,rN L0.le (-0.86),rN L0.le (-0.85)]) (by nlinarith[(aL.1 wr).2]);rw[rpt] at h1
   have h8:(log |z.im|)^(0.8:R)<=2^(0.8:R)*L^(0.8:R):=(rpow_le_rpow (lN (by linarith)) hl (by norm_num)).trans_eq (mul_rpow (by norm_num) L0.le)
   have zi:‖Z (pt s u)‖⁻¹<=‖Z (s:C)‖:=by
    have hz:1<(pt s u).re:=(by simp[s1]);have hm:=LSeries_one_mul_Lseries_moebius hz;rw[lz1 hz] at hm
    have o1:(λ_:N=>((1:R):C))=1:=(by ext;simp);rw[<-norm_inv,(mul_eq_one_iff_inv_eq₀ (znz hz.le)).1 hm]
    refine (ls_le (g:=λ_=>1) u (LSeriesSummable_moebius_iff.2 hz) (by rw[o1];exact LSeriesSummable_one_iff.2 (by simpa using s1)) λn _=>by rw[Complex.norm_intCast];exact_mod_cast abs_moebius_le_one (n:=n)).trans ?_
    rw[o1,lz1 (by simpa using s1)];exact re_le_norm _
   have hZ:‖Z (s:C)‖<=C0/(s-1):=by
    have hG:‖zetaG (s:C)‖<=‖zG w1‖:=hw1 ⟨⟨by simp[s1.le],by simp;dsimp[s,e];nlinarith⟩,by simp⟩
    rw[z1 (by exact_mod_cast s1.ne'),nM,<-Complex.ofReal_one,<-Complex.ofReal_sub,cnr,aP (by linarith)] at hG
    rw[le_div_iff₀ (by linarith)];dsimp[C0];nlinarith[mxL ‖zG w1‖ C2]
   rw[<-div_le_iff₀ (nP.2 (znz (by simp[s1.le]))),div_eq_mul_inv]
   refine (mul_le_mul (h1.trans (mL h8 hV.le)) (zi.trans hZ) (by positivity) (by positivity)).trans ?_
   dsimp[s,e];rw[add_sub_cancel_left,show V*(2^(0.8:R)*L^(0.8:R))*(C0/(a*L^(-0.86:R)))=(2^(0.8:R)*V*C0)*(L^(0.8:R)/L^(-0.86:R))/a by ring,<-rpow_sub L0,show (0.8:R)-(-0.86)=1.66 by norm_num];exact dL (mR (mxR _ _))
private lemma vk_zf:∃c0:R,0<c0/\c0<=1/4/\∀s t,12 < |t|->1-c0*(Lg t)^(-0.86:R)<=s->Z (pt s t)≠0:=by
 obtain ⟨C0,K,h0,hK,Cp,vr⟩:=vk_c
 let A:R:=2400*(log K+200)+3*C0+1;let D:R:=max 10000000000 (8*A);let d:R:=1/D;let c0:R:=d/10
 have D12:(10000000000:R)<=D:=mxL _ _;have DA:8*A<=D:=mxR _ _
 have hd:0<d:=(by positivity);have d12:d<=1/10000000000:=(one_div_le_one_div (by linarith) (by norm_num)).2 D12
 refine ⟨c0,by positivity,by dsimp[c0];linarith,λs t ht hs=>?_⟩
 by_cases h1:1<=s;. exact znz (by simp[h1])
 push Not at h1;intro z0;set L:=Lg t;have L2:2<=L:=l2t t;have L0:0<L:=(by linarith);have L1:1<=L:=(by linarith)
 let e:=L^(-0.86:R);let r:=(1/4)*L^(-0.85:R);let a:=1+d*e;let M:=K*L^(1.66:R)/d
 have hr:0<r:=(by positivity);have s1:1<a:=(by dsimp[a,e];linarith[mul_pos hd (rP L0 (-0.86))])
 have hM:1<=M:=(by dsimp[M];rw[one_le_div hd];nlinarith[r1l 1.66 L1])
 have dk u (u1:|t|<=|u|) (u2:|u|<=2*|t|):=by
  have h:=landau1 hM (zsh (s:=a) (u:=u) (r:=r) (t:=3/2) hr.le (by dsimp[r];linarith[rl1 (-0.85) L1])) (by simpa using znz (by simp[s1.le])) (λw hw=>by simpa using vr hd (by linarith) ht u1 u2 (by rw[nM,cnr,aP hr,mem_sphere_zero_iff_norm.1 hw,mul_one])) (λp _ hp=>by by_contra h';push Not at h';exact znz (by simp[pt];nlinarith) hp)
  rwa[ld_af (by simpa using dZ pt1),mul_zero,add_zero,Complex.re_ofReal_mul] at h
 have ql:(a-s)/r<=1/4:=(by rw[div_le_iff₀ hr];dsimp[c0] at hs;dsimp[a,r,e];nlinarith[rle (-0.86) (-0.85) L1,rN L0.le (-0.86)])
 have l1:-(logDeriv Z (pt a t)).re<=120*((log M+1)/r)-15/16*(1/(a-s)):=by
  have h:=(dk t le_rfl (by linarith)).2 ((a-s)/r) (div_pos (by linarith) hr) ql (by rwa[show pt a t+(r:C)*((-((a-s)/r):R):C)=pt s t by dsimp[pt];rw[<-Complex.ofReal_mul,mul_neg,mul_div_cancel₀ _ hr.ne'];push_cast;ring])
  rw[one_div_div] at h;have:=dL h hr.le;rw[neg_div,mul_div_cancel_left₀ _ hr.ne'] at this;exact this.trans_eq (by field_simp[hr.ne'])
 have l2':-(logDeriv Z (pt a (2*t))).re<=120*((log M+1)/r):=(by have h:=(dk (2*t) (by rw[abs_mul];norm_num;linarith) (by rw[abs_mul];norm_num)).1;rw[mul_div_assoc',le_div_iff₀' hr];linarith)
 have h3:=zeta_341 s1 t;have hp:=Cp a s1 (by dsimp[a,e];nlinarith[rl1 (-0.86) L1]);rw[neg_re,neg_re,neg_re] at h3;rw[neg_re] at hp
 have he:600*((log M+1)/r)+3*C0<=(1/4)*(1/(a-1)):=by
  have ld:2400*log D<=D/8:=(by have:=log_div (by linarith:D≠0) (by norm_num:(100000:R)≠0);linarith[ls1 (by positivity:0<D/100000),ls1 (by norm_num:(0:R)<100000)])
  have id':1/d=D:=one_div_one_div D;have hm:=lM_bd 0.85 0.86 hK L2 hd;rw[id'] at hm
  dsimp[r,M,a,e];rw[add_sub_cancel_left,div_rn L0,div_rn L0,id'];dsimp[A] at DA;nlinarith[r1l 0.86 L1,rN L0.le 0.86]
 have cb:15/4*(1/(a-s))<=13/4*(1/(a-1)):=(by linarith)
 rw[mul_one_div,mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)] at cb;dsimp[c0] at hs;dsimp[a,e] at cb;linarith[mul_pos hd (rP L0 (-0.86))]
theorem riemannZeta_logDeriv_sub_pole_vk_bound :
    ∃ c > 0, c ≤ 1 / 8 ∧ ∃ C > 0,
      (∀ σ t : ℝ, 1 - 2 * c * (Real.log (|t| + 12)) ^ (-(0.86 : ℝ)) ≤ σ →
        zetaG ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0) ∧
      (∀ σ t : ℝ, 1 - c * (Real.log (|t| + 12)) ^ (-(0.86 : ℝ)) ≤ σ → σ ≤ 2 →
        ‖deriv zetaG ((σ : ℂ) + Complex.I * (t : ℂ)) /
          zetaG ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ C * (Real.log (|t| + 12)) ^ (0.87 : ℝ)) := by
 obtain ⟨C0,K,h0,hK,Cp,vr⟩:=vk_c;obtain ⟨c0,hc0,h4,zf⟩:=vk_zf
 obtain ⟨d0,hd0,th⟩:=cRP.exists_thickening_subset_open (isOpen_ne.preimage gD.continuous) (λz hz=>gnz hz.1.1:rc 1 1 (-20) 20⊆{z|zG z≠0})
 let c:R:=min (d0/4) (c0/16);have hc:0<c:=lt_min (by positivity) (by positivity);have cd:c<=d0/4:=min_le_left _ _;have cc:c<=c0/16:=min_le_right _ _;have c6:c<=1/64:=(by linarith)
 have Gl z (z1':1-d0/2<=z.re) (z2:|z.im|<=20):zG z≠0:=by
  by_cases h1:1<=z.re;. exact gnz h1
  refine th (mem_thickening_iff.2 ⟨pt 1 z.im,⟨⟨by simp,by simp⟩,by simpa[pt] using aL.1 z2⟩,?_⟩)
  rw[dist_eq_norm,show z-pt 1 z.im=((z.re-1:R):C) from ext (by simp[pt]) (by simp[pt]),cnr,abs_of_neg (by linarith)];linarith
 obtain ⟨Cl,hCl,hw⟩:=gLM cRP (⟨1,⟨by simp;linarith,by simp⟩,by simp⟩:(rc (1-c) 2 (-20) 20).Nonempty) λz hz=>Gl z (by linarith[hz.1.1]) (aL.2 hz.2)
 let B1:R:=20/c*(log K+200+log (1/c));have c1:0<1/c:=(by positivity);have hB1:0<=B1:=mul_nonneg (by positivity) (by linarith[lN hK,lN ((one_le_div hc).2 (by linarith:c<=1))])
 refine ⟨c,hc,by linarith,Cl+B1+1/c+C0+2,by linarith,λs t hs=>?_,λs t hs1 hs2=>?_⟩
 . by_cases ht:|t|<=20;. exact Gl _ (by simp;nlinarith[rl1 (-0.86) (by linarith[l2t t]:1<=Lg t)]) (by simp[ht])
   push Not at ht;have h1:pt s t≠1:=pt1
   rw[z1 h1];exact mul_ne_zero (sub_ne_zero.2 h1) (zf s t (by linarith) (by nlinarith[rN (by linarith[l2t t]:0<=Lg t) (-0.86)]))
 . set L:=Lg t;have L2:2<=L:=l2t t;have L0:0<L:=(by linarith);have L1:1<=L:=(by linarith);let e:=L^(-0.86:R);have h87:=r1l 0.87 L1
   by_cases ht:|t|<=20;. nlinarith[hw (pt s t) ⟨⟨by simp;nlinarith[rl1 (-0.86) L1],by simp[hs2]⟩,by simpa[pt] using aL.1 ht⟩]
   push Not at ht;have h1:pt s t≠1:=pt1
   rw[<-zeta_logDeriv_add_pole_eq h1 (zf s t (by linarith) (by nlinarith[rN L0.le (-0.86)]))]
   have pl:‖(1:C)/(pt s t-1)‖<=1:=(by rw[norm_div,norm_one,div_le_one (nP.2 (sub_ne_zero.2 h1))];have:=i1 (pt s t-1);simp[pt] at this;linarith)
   suffices hzd:‖logDeriv Z (pt s t)‖<=(Cl+B1+1/c+C0+1)*L^(0.87:R) by rw[lD] at hzd;exact (norm_add_le _ _).trans ((add_le_add hzd pl).trans (by linarith))
   by_cases sb:1+c*e<s
   . have s':1<s:=(by dsimp[e] at sb;linarith[mul_pos hc (rP L0 (-0.86))])
     have ld:‖logDeriv Z (pt s t)‖<=(-logDeriv Z (s:C)).re:=(by have a1:1<(pt s t).re:=(by simp[s']);have a2:1<(s:C).re:=(by simpa using s');rw[lD,lD,<-norm_neg,<-neg_div,<-vmE a1,<-neg_div,<-vmE a2];exact ls_le t (vmS a1) (vmS a2) λn _=>by rw[cnr,abs_of_nonneg vonMangoldt_nonneg])
     nlinarith only[ld,Cp s s' hs2,(one_div_le_one_div_of_le (by positivity) (by linarith only[sb]:c*e<=s-1)).trans_eq (div_rn L0),rle 0.86 0.87 L1,h87,hCl,hB1,c1,h0]
   push Not at sb;clear hd0 th Gl hw cd Cp hs2 pl;let a:=1+c*e;let R0:=3*c*e;let z0:=pt a t;let M:=K*L^(1.66:R)/c
   have R2:R0<=1/2:=(by dsimp[R0,e];nlinarith only[hc,c6,rl1 (-0.86) L1,rN L0.le (-0.86)])
   have hM:1<=M:=(by dsimp[M];rw[one_le_div hc];nlinarith only[hK,hc,c6,r1l 1.66 L1])
   have ne w (hw':w∈B0 R0):Z (z0+w)≠0:=by
    have wd:=mB0.1 hw';have wr:=((r1 w).trans_lt wd).le;have wi:=((i1 w).trans_lt wd).le;have zi:(z0+w).im=t+w.im:=(by simp[z0,pt])
    rw[<-rpt (z0+w)];refine zf _ _ (by rw[zi];linarith[imlo (k:=13) (a:=t) (b:=w.im)]) ?_
    rw[show (z0+w).re=a+w.re by simp[z0,pt],zi]
    have ha:=rnh 0.86 (log_pos (by linarith[abs_nonneg (t+w.im)]:1 < |t+w.im|+12)) L0 (lsq (by positivity) (by nlinarith only[ht,R2,wi,abs_add_le t w.im]))
    dsimp[a,R0,e] at wr ⊢;nlinarith only[(aL.1 wr).1,ha,cc,hc0,rN L0.le (-0.86)]
   have bc:=ldb0 (by positivity:0<R0) hM (by simpa using zsh (s:=a) (u:=t) (r:=1) (t:=R0) zero_le_one (by linarith)) ne (λw hw'=>by simpa[z0] using vr hc (by linarith) (by linarith) le_rfl (by linarith) ((mB0.1 hw').le.trans (by dsimp[R0,e];nlinarith only[hc,c6,rle (-0.86) (-0.85) L1,rN L0.le (-0.85),rN L0.le (-0.86)]))) (pt s t-z0) (by rw[mC0,show pt s t-z0=((s-a:R):C) by dsimp[z0,pt];push_cast;ring,cnr,abs_of_nonpos (by dsimp[a];linarith)];dsimp[a,R0,e];linarith)
   have h2:=ld_af (f:=Z) (a:=z0) (r:=1) (w:=pt s t-z0) (by simp[dZ h1]);simp at h2;rw[h2] at bc
   refine bc.trans (le_trans (b:=B1*L^(0.87:R)) ?_ (mR (by linarith)))
   rw[show 60*(log M+1)/R0=(20/c)*((log M+1)*L^(0.86:R)) by dsimp[R0,e];rw[div_rn L0,div_mul_eq_div_div];ring]
   exact (mL (lM_bd 0.86 0.87 hK L2 hc)).trans_eq (by dsimp[B1];ring)
theorem liouville_nonpretentious_loglog (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      ∀ {q : ℕ}, 1 ≤ q → q ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
        0.03 * Real.log (Real.log (X : ℝ)) ≤
          EDP.M02a.pretDistSq (fun n => (ArithmeticFunction.liouville n : ℂ) * star (χ n))
            (fun n => (n : ℂ) ^ (Complex.I * (t : ℂ))) X := by
 classical
 obtain ⟨Ca,_,hp1⟩:=EDP.M03b.pretDist_one_char_ge;have he:(rc 1 2 (-5) 5).Nonempty:=⟨1,⟨le_rfl,by norm_num⟩,by simp⟩
 obtain ⟨z0,m0,hz0⟩:=cRP.exists_isMinOn he gD.continuous.norm.continuousOn;have (q:Icc 1 Q):NeZero q.1:=⟨Nat.ne_of_gt (mem_Icc.1 q.2).1⟩
 let J:=Σ q:Icc 1 Q,{x:DirichletCharacter C q.1//x≠1};have:=Fintype.ofFinite J
 let m (p:J):=cRP.exists_isMinOn he (differentiable_LFunction p.2.2).continuous.norm.continuousOn
 let F:Option J->R|none=>‖zG z0‖/6|some p=>‖LFunction p.2.1 (m p).choose‖
 obtain ⟨i,_,hi⟩:=exists_min_image univ F ⟨none,mem_univ none⟩;let cQ:=F i
 have hcQ:0<cQ:=by
  rcases i with _|p;. exact div_pos (nP.2 (gnz m0.1.1)) (by norm_num)
  exact nP.2 (LFunction_ne_zero_of_one_le_re p.2.1 (Or.inl p.2.2) (m p).choose_spec.1.1.1)
 let B:R:=max (log Q+Ca) (2*(Q:R)+400+|log cQ|);have hB:0<=B:=le_trans (by positivity) (mxR _ _)
 let N0:=Nat.ceil (exp (exp (200*B)))
 refine ⟨max 100 N0,λ{X} hX {q} hq hqQ χ t ht=>?_⟩
 have x1:=(mxL 100 N0).trans hX
 have hll:200*B<=log (log X):=log_exp (200*B) ▸ lL (exp_pos _) (log_exp (exp (200*B)) ▸ lL (exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast (mxR 100 N0).trans hX:(N0:R)<=X)))
 have:NeZero q:=⟨by omega⟩;let P:=primesUpTo X;let e (n:N):C:=(n:C)^(I*(t:C));let fL (n:N):C:=(liouville n:C)*star (χ n)
 have hde:pretDistSq fL e X=∑ p∈P,(1+(χ p*e p).re)/(p:R):=sum_congr rfl λp hp=>by have h:=(mP.1 hp).2;dsimp[fL];rw[liouville_apply h.ne_zero,cardFactors_apply_prime h];simp[mul_comm];ring
 by_cases ht5:5<=|t|
 . have ge:(1/4:R)*pretDistSq (λ_=>1) (λn=>(χ^2) n*(n:C)^(I*((2*t:R):C))) X<=pretDistSq fL e X:=by
    rw[hde];unfold pretDistSq;rw[mul_sum];refine sum_le_sum λp hp=>?_
    have p':=(mP.1 hp).2;let z:=χ p*e p
    have z2:z^2=(χ^2) p*(p:C)^(I*((2*t:R):C)):=(by dsimp[z,e];rw[sq,mul_mul_mul_comm,<-Complex.cpow_add _ _ (Nat.cast_ne_zero.2 p'.ne_zero)];simp only[sq,MulChar.mul_apply];congr 2;push_cast;ring)
    dsimp only;rw[one_mul,star_def,conj_re,<-z2,mul_div_assoc'];refine dL ?_
    have h1:‖z‖<=1:=(by rw[nM,ne1 p'.pos,mul_one];exact χ.norm_le_one p)
    rw[sq,mul_re];nlinarith only[h1,n0 z,Complex.normSq_apply z,nS z,sq_nonneg (z.re+1)]
   have vk:=hp1 hq (χ^2) x1 (2*t) (by rw[abs_mul];norm_num;linarith) (by rw[abs_mul];norm_num;linarith)
   dsimp only[fL,e] at ge;linarith[lL (Nat.cast_pos.2 (by omega)) (by exact_mod_cast hqQ:(q:R)<=Q),(mxL _ _:log Q+Ca<=B)]
 push Not at ht5;let s:=1+1/log X;have lX:2<=log X:=l2 (by exact_mod_cast (by omega:10<=X))
 have s1:1<s:=(by dsimp[s];linarith[div_pos one_pos (by linarith:0<log X)]);have s2:s<=2:=(by dsimp[s];linarith[div_le_one_of_le₀ (by linarith:(1:R)<=log X) (by linarith)])
 have sm:pt s (-t)∈rc 1 2 (-5) 5:=⟨⟨by simp[pt,s1.le],by simp[pt,s2]⟩,by rw[<-abs_neg] at ht5;simpa[pt] using aL.1 ht5.le⟩
 let g (n:N):C:=if χ=1 then 1 else χ n
 have g1 n:‖g n‖<=1:=by dsimp[g];split_ifs <;> simp[χ.norm_le_one]
 have Lg:cQ<=‖LSeries g (pt s (-t))‖:=by
  by_cases h1:χ=1
  . simp only[g,h1,↓reduceIte];change cQ<=‖LSeries 1 (pt s (-t))‖;rw[lz1 (by simp[s1])]
    have sb:‖pt s (-t)-1‖<=6:=(Complex.norm_le_abs_re_add_abs_im _).trans (by simp[pt];rw[aP (by linarith)];linarith)
    have gs:‖zG z0‖<=‖zetaG (pt s (-t))‖:=hz0 sm;rw[z1 (λh=>by have:=cA re h;simp at this;linarith),nM] at gs
    have h0:cQ<=‖zG z0‖/6:=hi none (mem_univ _);linarith[gs.trans (mR sb (n0 _))]
  . simp only[g,h1,↓reduceIte]
    have h:cQ<=‖LFunction χ (pt s (-t))‖:=(hi (some ⟨⟨q,mem_Icc.2 ⟨hq,hqQ⟩⟩,⟨χ,h1⟩⟩) (mem_univ _)).trans ((m _).choose_spec.2 sm)
    rwa[LFunction_eq_LSeries χ (by simp[s1])] at h
 let fg:MonoidWithZeroHom N C:={
  toFun:=λn=>if n=0 then 0 else g n*e n,map_zero':=by simp
  map_one':=by simp[g,e]
  map_mul':=λa b=>by
   rcases eq_or_ne a 0 with rfl|ha;. simp
   rcases eq_or_ne b 0 with rfl|hb;. simp
   simp[mul_ne_zero ha hb,ha,hb,e,g];by_cases h1:χ=1 <;> simp[h1] <;> (rw[<-oN,<-oN,Complex.mul_cpow_ofReal_nonneg (cN a) (cN b)];try ring)}
 have fg' {n} (hn:n≠0):fg n=g n*e n:=if_neg hn
 have ⟨_,ep⟩:=euler_product_pretDist_approx fg (λn=>by
  rcases eq_or_ne n 0 with rfl|hn;. simp
  rw[fg' hn,nM,ne1 (pN hn),mul_one];exact g1 n) (by omega:3<=X)
 rw[show (∑' n:N,fg n/(((n:R)^s:R):C))=LSeries g (pt s (-t)) from tsum_congr λn=>by
  rcases eq_or_ne n 0 with rfl|hn;. simp[term]
  rw[fg' hn,term_of_ne_zero hn,show pt s (-t)=(s:C)-I*(t:C) by simp[pt,sub_eq_add_neg],Complex.cpow_sub _ _ (Nat.cast_ne_zero.2 hn),div_div_eq_mul_div,<-oN n,ofReal_cpow (cN n)];rfl] at ep
 have sb:(2*∑ p∈P,(1:R)/p)-pretDistSq fg (λ_=>1) X-pretDistSq fL e X<=2*(q:R):=by
  rw[hde];unfold pretDistSq;rw[mul_sum,<-sum_sub_distrib,<-sum_sub_distrib]
  refine (sum_le_sum (g:=λp=>if p∣q then (2:R) else 0) λp hp=>?_).trans (by
   rw[<-sum_filter,sum_const,nsmul_eq_mul,mul_comm];exact mL (by exact_mod_cast (card_le_card (t:=Icc 1 q) λp hp=>let h:=mem_filter.1 hp;mem_Icc.2 ⟨(mP.1 h.1).2.pos,Nat.le_of_dvd (by omega) h.2⟩).trans_eq (by simp)))
  have p':=(mP.1 hp).2
  rw[fg' p'.ne_zero,star_one,mul_one,show 2*((1:R)/p)-(1-(g p*e p).re)/p-(1+(χ p*e p).re)/p=((g p-χ p)*e p).re/p by rw[sub_mul,Complex.sub_re];ring]
  split_ifs with hd
  . exact (dL ((re_le_norm _).trans (by rw[nM,ne1 p'.pos,mul_one];exact (norm_sub_le _ _).trans (by linarith[g1 p,χ.norm_le_one p])))).trans (div_le_self (by norm_num) (by exact_mod_cast p'.one_lt.le))
  . dsimp[g];split_ifs with h1;. simp[h1,MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 (p'.coprime_iff_not_dvd.2 hd))]
    simp
 dsimp only[P,fL,e] at sb
 linarith[(by exact_mod_cast hqQ:(q:R)<=Q),(aL.1 (mertens_second_le (by omega:3<=X))).1,lL hcQ Lg,(aL.1 ep).2,neg_abs_le (log cQ),(mxR _ _:2*(Q:R)+400+|log cQ|<=B)]
end
end EDP.M03c
end
section
namespace EDP.M04
open Real
open EDP.M03c (zetaG zetaG_apply_ne_one zetaG_one differentiable_zetaG zetaG_ne_zero_of_one_le_re zeta_logDeriv_add_pole_eq riemannZeta_logDeriv_sub_pole_vk_bound liouville_nonpretentious_loglog)
open EDP.M03b (hurwitzEM2 norm_em2_tail_term_le summable_and_tsum_rpow_tail riemannZeta_eq_hurwitzEM2 riemannZeta_vk_bound pretDist_one_char_ge)
open MeasureTheory hiding integral_add integral_sub integral_neg integral_nonneg integral_finsetSum
open Finset hiding pi uIcc uIcc_of_le
open Fintype (mem_piFinset)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime LSeriesSummable_vonMangoldt)
open Complex (I I_sq norm_exp norm_I ofReal_mul ofReal_neg ofReal_one ofReal_ofNat ofReal_sum ofReal_ne_zero continuous_ofReal re_le_norm abs_re_le_norm abs_im_le_norm normSq_eq_norm_sq mul_conj re_sum cpow_add ofReal_natCast ofReal_log conj_ofReal)
open Nat (cast_ne_zero cast_prod succ_pos one_le_cast floor_le le_ceil)
open Set (uIcc uIcc_of_le uIoc_of_le)
open Filter (Tendsto atTop)
open intervalIntegral (integral_of_le integral_mono_on integral_mono_interval integral_eq_sub_of_hasDerivAt integral_symm integral_congr integral_add integral_sub integral_neg integral_nonneg integral_finsetSum integral_add_adjacent_intervals integral_comp_neg)
open scoped Real
noncomputable def dirPoly (a : ℕ → ℂ) (S : Finset ℕ) (s : ℂ) : ℂ := ∑ n ∈ S, a n * (n : ℂ) ^ (-s)
def WellSpaced (Tset : Finset ℝ) : Prop := ∀ t ∈ Tset, ∀ r ∈ Tset, t ≠ r → 1 ≤ |t - r|
namespace H
noncomputable section
abbrev R:=ℝ
abbrev C:=ℂ
abbrev cw (P:R)(z:C):=Complex.exp (z^2/4+z*log P)
abbrev gw (P:R)(n:ℕ):=exp (-(log ((n:R)/P))^2)
def cs (w:ℕ->R)(P u:R):C:=∑' n:ℕ,(w (n+1):C)*((n+1:ℕ):C)^(-(I*u))*(gw P (n+1):C)
def pI (P u:R):C:=∫ y:R,cw P (2+I*y)/(1+I*↑(y+u))
abbrev dZ:=dslope zetaG 1
lemma a0 (x:R):0<=|x|:=abs_nonneg x
lemma q0 (x:R):0<=x^2:=sq_nonneg x
lemma n0 {E:Type*}[SeminormedAddCommGroup E](x:E):0<=‖x‖:=norm_nonneg x
lemma e0 (x:R):0<=exp x:=(exp_pos x).le
lemma l0 {x:R}(h:1<=x):0<=log x:=log_nonneg h
lemma oN {x:R}(h:0<=x):‖x‖=x:=norm_of_nonneg h
lemma nM (a b:C):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma nR (x:R):‖(x:C)‖=‖x‖:=Complex.norm_real x
lemma sN {b:Type*}(S:Finset b)(a:b->C):0<=∑ n∈S,‖a n‖^2:=sum_nonneg λ_ _=>q0 _
lemma mL {a b c:R}(h:a<=b)(d:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h d
lemma mR {a b c:R}(h:a<=b)(d:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h d
lemma eL {a b:R}(h:a<=b):exp a<=exp b:=exp_le_exp.mpr h
lemma nP {n:ℕ}(h:0< n):(0:R)< n:=Nat.cast_pos.mpr h
lemma nN (n:ℕ):(0:R)<=n:=Nat.cast_nonneg n
lemma r1 {x a:R}(b:1<=x)(h:a<=1):x^a<=x:=(rpow_le_rpow_of_exponent_le b h).trans (by rw[rpow_one])
lemma lL {x:R}(h:0< x):log x<=x:=(log_le_sub_one_of_pos h).trans (by linarith)
lemma sS {s t:Finset ℕ}{f:ℕ->R}(h:s⊆t)(a:∀x,0<=f x):∑ x∈s,f x<=∑ x∈t,f x:=sum_le_sum_of_subset_of_nonneg h λx _ _=>a x
lemma eF {a:Type*}{l:Filter a}{p:a->Prop}(h:∀x,p x):∀ᶠ x in l,p x:=Filter.Eventually.of_forall h
lemma cM {E:Type*}[NormedRing E]{f:R->E}(c:E)(h:Continuous f):Continuous λx=>c*f x:=continuous_const.mul h
lemma cL (a:C):Continuous λy:R=>a+I*y:=continuous_const.add (cM I continuous_ofReal)
lemma iI {E:Type*}[NormedAddCommGroup E][NormedSpace R E]{f:R->E}(h:Continuous f){a b:R}:IntervalIntegrable f volume a b:=h.intervalIntegrable a b
lemma iC {f:R->R}{c a b:R}:∫ x in a..b,c*f x=c*∫ x in a..b,f x:=intervalIntegral.integral_const_mul c f
lemma iK {c a b:R}:∫ _ in a..b,c=(b-a)*c:=by rw[intervalIntegral.integral_const,smul_eq_mul]
lemma sC {a b:Type*}[AddCommMonoid b]{s:Finset a}{f g:a->b}(h:∀x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=sum_congr rfl h
lemma cR {x y:C}(h:x.re≠y.re):x≠y:=λe=>h (congrArg Complex.re e)
lemma cI {x y:C}(h:x.im≠y.im):x≠y:=λe=>h (congrArg Complex.im e)
lemma g1 {z:C}(h:1<=|z.re|):1<=‖z‖:=h.trans (abs_re_le_norm z)
lemma d1 {z:C}(h:1<=‖z‖):‖(1:C)/z‖<=1:=by rw[norm_div,norm_one];exact div_le_one_of_le₀ h (n0 _)
lemma aI (x y u:R):(x:C)+I*y+I*u=x+I*↑(y+u):=by push_cast;ring
lemma a2 (y u:R):(2:C)+I*y+I*u=2+I*↑(y+u):=by push_cast;ring
lemma iG {a:R}(h:0< a):Integrable (λy:R=>exp (-a*y^2)) volume:=integrable_exp_neg_mul_sq h
lemma g4:Integrable (λy:R=>exp (-(1/4)*y^2)) volume:=iG (by norm_num)
lemma g8:Integrable (λy:R=>exp (-(1/8)*y^2)) volume:=iG (by norm_num)
lemma t0 {F:R->C}(h:Integrable F volume):Tendsto (λk:ℕ=>∫ y in (-(k:R))..k,F y) atTop (nhds (∫ y:R,F y)):=intervalIntegral_tendsto_integral h (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
lemma nE {n:ℕ}(h:0< n)(z:C):(n:C)^z=Complex.exp (z*log n):=by rw[Complex.cpow_def_of_ne_zero (cast_ne_zero.mpr h.ne'),<-ofReal_natCast,<-ofReal_log (nP h).le,mul_comm]
lemma cS {n:ℕ}(h:0< n)(t:R):star ((n:C)^(-(I*t)))=(n:C)^(I*t):=by rw[nE h,nE h,Complex.star_def,<-Complex.exp_conj,map_mul,map_neg,map_mul,Complex.conj_I,conj_ofReal,conj_ofReal];ring_nf
lemma u1 {n:ℕ}(h:0< n)(t:R):‖(n:C)^(-(I*t))‖=1:=by rw[Complex.norm_natCast_cpow_of_pos h];simp
lemma e2 {a b:R}(d:0< a)(c:0< b):exp (-(2*log (a/b)))=b^2/a^2:=by rw[exp_neg,show (2:R)*log (a/b)=((2:ℕ):R)*log (a/b) by norm_num,exp_nat_mul,exp_log (div_pos d c),div_pow,inv_div]
lemma qS {a:Type*}(S:Finset a)(f:a->C):((‖∑ i∈S,f i‖^2:R):C)=∑ i∈S,∑ j∈S,f i*star (f j):=by rw[<-normSq_eq_norm_sq,<-mul_conj,map_sum,sum_mul];exact sC λi _=>by rw[mul_sum];rfl
lemma wN (P x y:R):‖cw P (x+I*y)‖=exp (x^2/4-y^2/4+x*log P):=by rw[cw,norm_exp];congr 1;simp[sq];ring
lemma w2 (P y:R):‖cw P (2+I*y)‖=exp (1+2*log P)*exp (-(1/4)*y^2):=by rw[show (2:C)=((2:R):C) by norm_num,wN,<-exp_add];congr 1;ring
lemma w0 (P y:R):‖cw P (I*y)‖=exp (-(1/4)*y^2):=by simpa[show -(y^2/4)=-(1/4)*y^2 by ring] using wN P 0 y
lemma wD (P:R):Differentiable C (cw P):=Complex.differentiable_exp.comp (((differentiable_id.pow 2).div_const 4).add (differentiable_id.mul_const _))
lemma eQ:exp (1/4)<=3/2:=by have h:=(abs_le.mp (exp_bound (x:=1/4) (n:=2) (by norm_num) (by norm_num))).2;simp[sum_range_succ,Nat.factorial] at h;linarith
lemma s4:√(4*π)<=4:=(sqrt_le_left (by norm_num)).mpr (by linarith[pi_lt_four])
lemma s8:√(8*π)<=6:=(sqrt_le_left (by norm_num)).mpr (by linarith[pi_lt_four])
lemma l1 {x:R}(h:3<=x):1<=log x:=by have:=log_le_log (exp_pos 1) ((by linarith[exp_one_lt_d9]:exp 1<=3).trans h);rwa[log_exp] at this
lemma gI (a:R):∫ y:R,exp (-(1/a)*y^2)=√(a*π):=by rw[integral_gaussian,div_div_eq_mul_div,div_one,mul_comm π]
lemma y8 (y:R):(|y|+1)^2*exp (-(1/4)*y^2)<=16*exp (-(1/8)*y^2):=(mR (by nlinarith only[add_one_le_exp ((1/8:R)*y^2),q0 (|y|-1),sq_abs y]:(|y|+1)^2<=16*exp ((1/8:R)*y^2)) (e0 _)).trans_eq (by rw[mul_assoc,<-exp_add];congr 2;ring)
abbrev ce:=Complex.exp
abbrev z2:(0:R)<=2:=zero_le_two
lemma gD:Differentiable C zetaG:=differentiable_zetaG
lemma m0 {a b:R}(h:0<=a)(g:0<=b):0<=a*b:=mul_nonneg h g
lemma sL {a:Type*}{s:Finset a}{f g:a->R}(h:∀i∈s,f i<=g i):∑ i∈s,f i<=∑ i∈s,g i:=sum_le_sum h
lemma aN {x:R}(h:0<=x):|x|=x:=abs_of_nonneg h
lemma mI {a b n:ℕ}(h:n∈Icc a b):a<=n/\n<=b:=mem_Icc.mp h
lemma iV {F:R->C}{g:R->R}(a:Integrable g volume)(b:Continuous F)(c:∀y,‖F y‖<=g y):Integrable F volume:=a.mono' b.aestronglyMeasurable (eF c)
lemma qR {x:R}(h:0<=x):(x:C)^(1/2:C)=↑(√x):=by rw[show (1/2:C)=↑(1/2:R) by push_cast;rfl,<-Complex.ofReal_cpow h,<-sqrt_eq_rpow]
lemma sc {c:Type*}(S:Finset c)(a:c->C)(K:c->c->R)(B:R)(g:∀i∈S,∀j∈S,0<=K i j)(e:∀i∈S,∀j∈S,K j i=K i j)(f:∀i∈S,∑ j∈S,K i j<=B):∑ i∈S,∑ j∈S,‖a i‖*‖a j‖*K i j<=B*∑ i∈S,‖a i‖^2:=by
 have l:2*∑ i∈S,∑ j∈S,‖a i‖*‖a j‖*K i j<=(∑ i∈S,∑ j∈S,‖a i‖^2*K i j)+∑ i∈S,∑ j∈S,‖a j‖^2*K i j:=by rw[mul_sum];simp_rw[mul_sum,<-sum_add_distrib];exact sL λi b=>sL λj d=>by nlinarith only[mR (by nlinarith only[q0 (‖a i‖ - ‖a j‖)]:2*(‖a i‖*‖a j‖)<=‖a i‖^2+‖a j‖^2) (g i b j d)]
 have k:∑ i∈S,∑ j∈S,‖a j‖^2*K i j=∑ i∈S,∑ j∈S,‖a i‖^2*K i j:=by rw[sum_comm];exact sC λj d=>sC λi b=>by rw[e i b j d]
 have h:∑ i∈S,∑ j∈S,‖a i‖^2*K i j<=B*∑ i∈S,‖a i‖^2:=by rw[mul_sum];exact sL λi b=>by rw[<-mul_sum,mul_comm B];exact mL (f i b) (q0 ‖a i‖)
 linarith
lemma sU {a:Type*}[DecidableEq a]{f:a->R}(b:∀x,0<=f x)(A B:Finset a):
  ∑ x∈A∪B,f x<=(∑ x∈A,f x)+∑ x∈B,f x:=by linarith[sum_union_inter (s₁:=A) (s₂:=B) (f:=f),sum_nonneg λx (_:x∈A∩B)=>b x]
lemma iQ (a b:ℕ):∑ d∈Icc (a+1) b,(1:R)/d^2<=2/(a+1):=by
 suffices ∑ d∈Icc (a+1) b,(1:R)/d^2+2/((max a b:ℕ)+1)<=2/(a+1) by linarith[show (0:R)<=2/((max a b:ℕ)+1) by positivity]
 induction b with
 | zero=>simp
 | succ k ih=>
  by_cases h:a<=k
  · rw[sum_Icc_succ_top (by omega),max_eq_right (by omega)];rw[max_eq_right h] at ih
    have:(1:R)/((k+1:ℕ):R)^2<=2/((k:R)+1)-2/(((k+1:ℕ):R)+1):=(by push_cast;rw[show 2/((k:R)+1)-2/(k+1+1)=2/((k+1)*(k+2)) by field_simp;ring,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only[nN k]);linarith
  · rw[Icc_eq_empty (by omega),sum_empty,max_eq_left (by omega)];simp
lemma cD (a:ℕ->C){S:Finset ℕ}(c:∀n∈S,1<=n):Continuous λt:R=>dirPoly a S (I*t):=by
 unfold dirPoly;refine continuous_finsetSum S λn b=>?_
 rw[show (λt:R=>a n*(n:C)^(-(I*t)))=λt:R=>a n*ce (-(I*(t:C))*log n) from funext λt=>by rw[nE (c n b)]];fun_prop
lemma fI {T:R}(i:0<T)(x:R):∫ t in (-2*T)..(2*T),((1-|t|/(2*T):R):C)*ce (I*↑(x*t))=((if x=0 then 2*T else (1-cos (2*T*x))/(T*x^2):R):C):=by
 let f (t:R):C:=((1-|t|/(2*T):R):C)*ce (I*↑(x*t));let g (c t:R):C:=((1-t/(2*T):R):C)*ce (I*↑(c*t));change ∫ t in (-2*T)..(2*T),f t=_;rw[<-integral_add_adjacent_intervals (iI (by fun_prop)) (iI (by fun_prop))];have l:∫ t in (-2*T)..0,f t=∫ t in (0:R)..(2*T),g (-x) t:=by have e:=integral_comp_neg (f:=f) (a:=0) (b:=2*T);simp only[neg_zero] at e;rw[show (-2*T:R)=-(2*T) by ring,<-e];exact integral_congr λt d=>by rw[uIcc_of_le (by linarith)] at d;simp[f,g,abs_neg,aN d.1]
 have k:∫ t in (0:R)..(2*T),f t=∫ t in (0:R)..(2*T),g x t:=
  integral_congr λt d=>by rw[uIcc_of_le (by linarith)] at d;simp[f,g,aN d.1]
 rw[l,k,<-integral_add (iI (by fun_prop)) (iI (by fun_prop))];simp_rw[show ∀t:R,g (-x) t+g x t=((2*(1-t/(2*T))*cos (x*t):R):C) from λt=>by simp only[g,neg_mul,<-mul_add,mul_comm I,Complex.exp_ofReal_mul_I,ofReal_neg,cos_neg,sin_neg];push_cast;ring,intervalIntegral.integral_ofReal];congr 1;by_cases h:x=0
 · subst h;simp only[zero_mul,cos_zero,mul_one,↓reduceIte]
   rw[integral_eq_sub_of_hasDerivAt (f:=λt=>2*t-t^2/(2*T)) (λt _=>(((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_pow 2 t).div_const _)).congr_deriv (by simp;field_simp[i.ne'])) (iI (by fun_prop))];field_simp[i.ne'];ring
 · simp only[h,↓reduceIte]
   rw[integral_eq_sub_of_hasDerivAt (f:=λt=>2*(1-t/(2*T))*sin (x*t)/x-cos (x*t)/(T*x^2)) (λt _=>by
    have j:HasDerivAt (λy:R=>x*y) x t:=(by simpa using (hasDerivAt_id t).const_mul x);have e:=((((hasDerivAt_id t).div_const (2*T)).const_sub 1).const_mul 2).congr_deriv (show 2*-(1/(2*T))=-1/T by ring);exact (((e.mul ((hasDerivAt_sin (x*t)).comp t j)).div_const x).sub (((hasDerivAt_cos (x*t)).comp t j).div_const _)).congr_deriv (by simp only[Function.comp_apply,id_eq];field_simp[i.ne',h];ring)) (iI (by fun_prop)),
    div_self (by positivity:(2*T:R)≠0),mul_comm x (2*T)];simp;ring
lemma fB {T:R}(c:0<T)(x:R):let K:R:=if x=0 then 2*T else (1-cos (2*T*x))/(T*x^2);0<=K/\K<=2*T/\(x≠0->K<=2/(T*x^2)):=by
 intro K;by_cases a:x=0
 · subst a;simp[K];linarith
 · simp only[K,a,↓reduceIte];have b:0<T*x^2:=mul_pos c (sq_pos_of_ne_zero a)
   refine⟨div_nonneg (by linarith[cos_le_one (2*T*x)]) b.le,?_,λ_=>div_le_div_of_nonneg_right (by linarith[neg_one_le_cos (2*T*x)]) b.le⟩
   have e:1-cos (2*T*x)=2*sin (T*x)^2:=(by rw[show 2*T*x=2*(T*x) by ring];linarith[cos_two_mul (T*x),sin_sq_add_cos_sq (T*x)]);have d:sin (T*x)^2<=(T*x)^2:=(by nlinarith only[abs_sin_le_abs (x:=T*x),sq_abs (sin (T*x)),sq_abs (T*x),a0 (sin (T*x))]);rw[e,div_le_iff₀ b];nlinarith only[d,c]
end
end H
open H
lemma dirPoly_one_add (a : ℕ → ℂ) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (t : ℝ) : dirPoly a S (1 + Complex.I * (t : ℂ)) = dirPoly (fun n => a n / (n : ℂ)) S (Complex.I * (t : ℂ)) := sC fun n hn => by dsimp only; rw [show -(1 + I * (t : C)) = (-1 : C) + -(I * t) by ring, cpow_add _ _ (cast_ne_zero.mpr (by have := hS n hn; omega)), Complex.cpow_neg_one, div_eq_mul_inv, mul_assoc]
theorem cont_mvt (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) {T : ℝ} (hT : 0 < T) : ∫ t in (-T)..T, ‖dirPoly a S (Complex.I * (t : ℂ))‖ ^ 2 ≤ 4 * (T + 12 * (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
 let A (t:R):=dirPoly a S (I*t);have hA:=cD a λn i=>(mI (hS i)).1
 let w (t:R):=1-|t|/(2*T);have Z:Continuous w:=by fun_prop
 have q:∫ t in (-T)..T,‖A t‖^2<=2*∫ t in (-2*T)..(2*T),w t*‖A t‖^2:=by
  have l:=integral_mono_on (μ:=volume) (f:=λt=>‖A t‖^2) (g:=λt=>2*(w t*‖A t‖^2)) (by linarith:-T<=T) (iI (by fun_prop)) (iI (by fun_prop)) λt o=>by have:|t|/(2*T)<=1/2:=(by rw[div_le_div_iff₀ (by linarith) two_pos];linarith[abs_le.mpr o]);dsimp[w];nlinarith only[this,q0 ‖A t‖]
  rw[iC] at l
  exact l.trans (mL (integral_mono_interval (μ:=volume) (f:=λt=>w t*‖A t‖^2) (by linarith:-2*T<=-T) (by linarith) (by linarith:T<=2*T)
   (ae_restrict_of_forall_mem measurableSet_Ioc λt o=>m0 (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith[o.1],o.2⟩))) (q0 _)) (iI (by fun_prop))) z2)
 let K (x:R):=if x=0 then 2*T else (1-cos (2*T*x))/(T*x^2)
 have O:∫ t in (-2*T)..(2*T),w t*‖A t‖^2=∑ m∈S,∑ n∈S,(a m*star (a n)).re*K (log ((n:R)/m)):=by
  have G:∀t:R,((w t*‖A t‖^2:R):C)=∑ m∈S,∑ n∈S,a m*star (a n)*((w t:C)*ce (I*↑(log ((n:R)/m)*t))):=λt=>by
   dsimp[A];unfold dirPoly;rw[ofReal_mul,qS,mul_sum]
   refine sC λm z=>by
    rw[mul_sum];refine sC λn i=>?_
    have r:=(mI (hS z)).1;have e:=(mI (hS i)).1;rw[star_mul',cS e,nE r,nE e,log_div (nP e).ne' (nP r).ne',mul_mul_mul_comm (a m),mul_left_comm (w t:C),<-Complex.exp_add];congr 3;push_cast;ring
  simpa[re_sum] using congrArg Complex.re (show ((∫ t in (-2*T)..(2*T),w t*‖A t‖^2:R):C)=∑ m∈S,∑ n∈S,a m*star (a n)*((K (log ((n:R)/m)):R):C) by
   rw[<-intervalIntegral.integral_ofReal];simp_rw[G];rw[integral_finsetSum λm _=>iI (by fun_prop)];exact sC λm _=>by rw[integral_finsetSum λn _=>iI (by fun_prop)];exact sC λn _=>by rw[intervalIntegral.integral_const_mul,fI hT])
 have k:∀a b:ℕ,K (log ((a:R)/b))=K (log ((b:R)/a)):=λa b=>by rw[show log ((a:R)/b)=-log ((b:R)/a) by rw[<-log_inv,inv_div]];dsimp[K];by_cases h:log ((b:R)/a)=0<;>simp[h,cos_neg]
 have U:∀m∈S,∑ n∈S,K (log ((n:R)/m))<=2*T+12*N:=λm z=>by
  have J:=mI (hS z);let D:=⌊(N:R)/T⌋₊;let F (n:ℕ):=K (log ((n:R)/m));have c:∀n,0<=F n:=λ_=>(fB hT _).1
  let X:=Icc (m-D) (m+D);let B:=(Icc (D+1) (N-m)).image (m+·);let L:=(Icc (D+1) (m-1)).image (m - ·);have hA':∑ n∈X,F n<=2*T+4*N:=(by have V:(X.card:R)<=2*D+1:=(by exact_mod_cast (show X.card<=2*D+1 by dsimp[X];rw[Nat.card_Icc];omega));exact (sL λ_ _=>(fB hT _).2.1).trans (by rw[sum_const,nsmul_eq_mul];nlinarith only[V,(le_div_iff₀ hT).mp (floor_le (by positivity:(0:R)<=N/T)),hT]));have s:∀a d:ℕ,1<=a->1<=d->a+d<=N->K (log (((a+d:ℕ):R)/a))<=(2*(N:R)^2/T)*((1:R)/d^2):=λa d ha j P=>by let b:=a+d;have u:=nP j;have v:(0:R)< b:=nP (by omega);have l:=log_le_sub_one_of_pos (div_pos (nP ha) v);rw[<-inv_div,log_inv,inv_div] at l;have Q:(d:R)/N<=log ((b:R)/a):=(div_le_div_of_nonneg_left u.le v (by exact_mod_cast P)).trans (by linarith[show 1-(a:R)/b=(d:R)/b by dsimp[b];push_cast;field_simp[show (a:R)+d≠0 by positivity];ring]);exact ((fB hT _).2.2 (λh0=>by linarith[show (0:R)<(d:R)/N by positivity])).trans<|(div_le_div_of_nonneg_left z2 (by positivity) (mL (pow_le_pow_left₀ (by positivity) Q 2) hT.le)).trans_eq (by field_simp[hT.ne',(nP hN).ne',u.ne'])
  have p:∑ d∈Icc (D+1) N,(2*(N:R)^2/T)*((1:R)/d^2)<=4*(N:R):=by rw[<-mul_sum];have M:(N:R)<T*((D:R)+1):=(by have:=Nat.lt_floor_add_one ((N:R)/T);rwa[div_lt_iff₀ hT,mul_comm] at this);exact (mL (iQ D N) (by positivity)).trans<|(le_of_eq (by field_simp[hT.ne'];ring:_=4*(N:R)^2/(T*(D+1)))).trans (by rw[div_le_iff₀ (by positivity)];nlinarith only[M,nN N])
  have y:Icc 1 N⊆(X∪B)∪L:=λn i=>by
   have:=mI i;simp only[mem_union,mem_image,mem_Icc,X,B,L]
   by_cases l:n+D< m
   · exact Or.inr ⟨m-n,⟨by omega,by omega⟩,by omega⟩
   · by_cases Q:m+D< n
     · exact Or.inl (Or.inr ⟨n-m,⟨by omega,by omega⟩,by omega⟩)
     · exact Or.inl (Or.inl ⟨by omega,by omega⟩)
  have hB:∑ n∈B,F n<=4*N:=(by rw[sum_image λ_ _ _ _ h=>by omega];exact (sL λd j=>by have:=mI j;exact s m d J.1 (by omega) (by omega)).trans ((sS (Icc_subset_Icc_right (Nat.sub_le N m)) λ_=>by positivity).trans p));have hL:∑ n∈L,F n<=4*N:=(by rw[sum_image λa ha b W h=>by have:=mI ha;have:=mI W;omega];refine (sL λd j=>?_).trans ((sS (Icc_subset_Icc_right (by omega:m-1<=N)) λ_=>by positivity).trans p);have:=mI j;dsimp[F];rw[k (m-d) m];have Y:=s (m-d) d (by omega) (by omega) (by omega);rwa[show m-d+d=m by omega] at Y);linarith[sS hS c,sS y c,sU c (X∪B) L,sU c X B]
 have E:=(sL λm _=>sL λn _=>mR ((re_le_norm (a m*star (a n))).trans (by rw[nM,norm_star])) (fB hT _).1).trans<|sc S a (λm n=>K (log ((n:R)/m))) _ (λ_ _ _ _=>(fB hT _).1) (λm _ n _=>k m n) U;rw[O] at q;nlinarith only[q,E,nN N,sN S a]
namespace H
noncomputable section
lemma wI {U:Finset R}(c:WellSpaced U){F:R->R}(k:∀x,0<=F x){s:Set R}(e:IntegrableOn F s)(a:∀t∈U,Set.Ioo (t-1/2) (t+1/2)⊆s):∑ t∈U,∫ u in (t-1/2)..(t+1/2),F u<=∫ u in s,F u:=by
 have j:(U:Set R).Pairwise (Function.onFun Disjoint λt=>Set.Ioo (t-1/2) (t+1/2)):=λt b r i d=>Set.disjoint_left.mpr λx g f=>by
  have h:=c t b r i d;rcases le_total t r with _ | _
  · rw[abs_of_nonpos (by linarith)] at h;linarith[g.2,f.1]
  · rw[aN (by linarith)] at h;linarith[g.1,f.2]
 rw[sC λt _=>by rw[integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo],<-integral_biUnion_finset U (λ_ _=>measurableSet_Ioo) j λt b=>e.mono_set (a t b)];exact setIntegral_mono_set e (eF k) (ae_le_set.mpr (by rw[Set.sdiff_eq_empty.mpr (Set.iUnion₂_subset a)];simp))
lemma gS {f e:R->C}(n:∀u,HasDerivAt f (e u) u)(r:Continuous e)(t:R):‖f t‖^2<=(∫ u in (t-1/2)..(t+1/2),‖f u‖^2)+2*∫ u in (t-1/2)..(t+1/2),‖f u‖*‖e u‖:=by
 have w:Continuous f:=continuous_iff_continuousAt.mpr λu=>(n u).continuousAt
 let g (u:R):=2*(f u*star (e u)).re;let a:=t-1/2;let b:=t+1/2;have m:∀u,HasDerivAt (λx=>‖f x‖^2) (g u) u:=λu=>by simpa[g,Complex.inner,mul_comm] using (n u).norm_sq
 have d:Continuous g:=by fun_prop
 have j:∀u∈Set.Icc a b,‖f t‖^2<=‖f u‖^2+2*∫ v in a..b,‖f v‖*‖e v‖:=λu i=>by
  have k:∀x y,a<=x->x<=y->y<=b->∫ v in x..y,|g v|<=∫ v in a..b,|g v|:=λx y q p o=>integral_mono_interval q p o (eF λ_=>a0 _) (iI d.abs)
  have s:‖f t‖^2-‖f u‖^2<=2*∫ v in a..b,‖f v‖*‖e v‖:=by
   refine (show ‖f t‖^2-‖f u‖^2<=∫ v in a..b,|g v| by
    rw[<-integral_eq_sub_of_hasDerivAt (λv _=>m v) (iI d)]
    rcases le_total u t with h | h
    · exact (integral_mono_on h (iI d) (iI d.abs) λ_ _=>le_abs_self _).trans (k u t i.1 h (by dsimp[b];linarith))
    · rw[integral_symm,<-integral_neg];exact (integral_mono_on h (iI d.neg) (iI d.abs) λ_ _=>neg_le_abs _).trans (k t u (by dsimp[a];linarith) h i.2)).trans ?_
   rw[<-iC];exact integral_mono_on (by dsimp[a,b];linarith) (iI d.abs) (iI (by fun_prop)) λv _=>by rw[abs_mul,aN z2];exact mL ((abs_re_le_norm _).trans (by rw[nM,norm_star])) z2
  linarith
 have l:=integral_mono_on (μ:=volume) (by dsimp[a,b];linarith) (intervalIntegrable_const (c:=‖f t‖^2)) (iI (by fun_prop:Continuous λu=>‖f u‖^2+2*∫ v in a..b,‖f v‖*‖e v‖)) j;rw[iK,integral_add (f:=λu=>‖f u‖^2) (iI (by fun_prop)) intervalIntegrable_const,iK,show b-a=1 by dsimp[a,b];ring,one_mul,one_mul] at l;exact l
lemma dM (a:ℕ->C){N:ℕ}(k:1<=N){S:Finset ℕ}(d:S⊆Icc 1 N){T:R}(A:1<=T){U:Finset R}(m:WellSpaced U)(z:∀t∈U,|t|<=T):∑ t∈U,‖dirPoly a S (I*t)‖^2<=1200*(T+N)*log (2*N+2)*∑ n∈S,‖a n‖^2:=by
 let a' n:=a n*(-I*log n);let f (u:R):=dirPoly a S (I*u);let f' (u:R):=dirPoly a' S (I*u);let b:=T+1;have p:∀u,HasDerivAt f (f' u) u:=λu=>HasDerivAt.fun_sum λn c=>by have h:=(mI (d c)).1;have w:=(((Complex.ofRealCLM.hasDerivAt (x:=u)).const_mul I).neg).mul_const (log n:C);exact ((w.cexp.const_mul (a n)).congr_deriv (by simp[Complex.ofRealCLM_apply,nE h,a'];ring)).congr_of_eventuallyEq (eF λx=>by dsimp;rw[nE h])
 have B:=cD a λn c=>(mI (d c)).1;have j:=cD a' λn c=>(mI (d c)).1
 let L:=log (2*N+2);have q:(1:R)<=N:=one_le_cast.mpr k;have r:1<=L:=l1 (by linarith);let F (u:R):=(1+L)*‖f u‖^2+L⁻¹*‖f' u‖^2;have v:Continuous F:=by fun_prop
 have i:∀t∈U,‖f t‖^2<=∫ u in (t-1/2)..(t+1/2),F u:=λt _=>by have o:=gS p j t;rw[<-iC,<-integral_add (iI (by fun_prop)) (iI (by fun_prop))] at o;refine o.trans (integral_mono_on (by linarith) (iI (by fun_prop)) (iI v) λu _=>?_);have w:0<=(L*‖f u‖ - ‖f' u‖)^2*L⁻¹:=m0 (q0 _) (by positivity);have J:(L*‖f u‖ - ‖f' u‖)^2*L⁻¹=L*‖f u‖^2+L⁻¹*‖f' u‖^2-2*(‖f u‖*‖f' u‖):=(by field_simp[show L≠0 by linarith];ring);dsimp[F];linarith
 have g:=wI m (s:=Set.Ioc (-b) b) (λ_=>by dsimp[F];positivity) (v.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) λt i x l=>by have:=abs_le.mp (z t i);dsimp[b];exact⟨by linarith[l.1],by linarith[l.2]⟩
 rw[<-integral_of_le (by dsimp[b];linarith:-b<=b),show ∫ u in (-b)..b,F u=(1+L)*(∫ u in (-b)..b,‖f u‖^2)+L⁻¹*∫ u in (-b)..b,‖f' u‖^2 by
  rw[integral_add (iI (by fun_prop)) (iI (by fun_prop)),iC,iC]] at g
 have ha':∑ n∈S,‖a' n‖^2<=L^2*∑ n∈S,‖a n‖^2:=by
  rw[mul_sum];refine sL λn c=>?_
  have e:=mI (d c);have G:log n<=L:=log_le_log (nP e.1) (by have:(n:R)<=N:=Nat.cast_le.mpr e.2;linarith);rw[show ‖a' n‖=‖a n‖*log n by dsimp[a'];rw[nM,nM,norm_neg,norm_I,one_mul,nR,oN (l0 (one_le_cast.mpr e.1))],mul_pow,mul_comm (L^2)];gcongr
 have E:=mL (cont_mvt a k d (by dsimp[b];linarith:0< b)) (show 0<=1+L by linarith);have D:L⁻¹*∫ u in (-b)..b,‖f' u‖^2<=4*(b+12*N)*L*∑ n∈S,‖a n‖^2:=(mL ((cont_mvt a' k d (by dsimp[b];linarith)).trans (mL ha' (by positivity))) (by positivity)).trans_eq (by field_simp[show L≠0 by linarith]);have y:=(sL i).trans g;dsimp[f] at y;exact (show ∑ t∈U,‖dirPoly a S (I*t)‖^2<=(1+2*L)*(4*(b+12*N))*∑ n∈S,‖a n‖^2 by linarith).trans (mR (by dsimp[b];nlinarith only[q,A,r]) (sN S a))
lemma cP (S:Finset ℕ)(l:∀p∈S,p.Prime):∀k n:ℕ,((Fintype.piFinset λ_:Fin k=>S).filter λf=>∏ i,f i=n).card<=k.factorial:=by
 intro k;induction k with
 | zero=>intro n;exact (card_filter_le _ _).trans (by simp)
 | succ k ih=>
  intro n;by_cases w:n<=1
  · rw[filter_eq_empty_iff.mpr λf a o=>by
     have:2<=∏ i:Fin (k+1),f i:=(l (f 0) (mem_piFinset.mp a 0)).two_le.trans
      (Nat.le_of_dvd (prod_pos λi _=>(l _ (mem_piFinset.mp a i)).pos) (dvd_prod_of_mem f (mem_univ 0)))
     omega,card_empty];exact Nat.zero_le _
  · let p:=n.minFac;have c:=Nat.minFac_prime (by omega:n≠1)
    let T:=(Fintype.piFinset λ_:Fin (k+1)=>S).filter λf=>∏ i,f i=n
    have e:T⊆univ.biUnion λi:Fin (k+1)=>T.filter λf=>f i=p:=λf a=>by have m:=mem_filter.mp a;obtain⟨i,_,t⟩:=(c.prime.dvd_finsetProd_iff _).mp (by rw[m.2];exact Nat.minFac_dvd n:p ∣ ∏ i,f i);exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨a,((Nat.prime_dvd_prime_iff_eq c (l _ (mem_piFinset.mp m.1 i))).mp t).symm⟩⟩
    have d:∀i:Fin (k+1),(T.filter λf=>f i=p).card<=k.factorial:=λi=>
     (card_le_card_of_injOn (λf=>f ∘ i.succAbove) (λf a=>by
      have s:=mem_filter.mp a;have q:=mem_filter.mp s.1;refine mem_filter.mpr ⟨mem_piFinset.mpr λj=>mem_piFinset.mp q.1 (i.succAbove j),Nat.eq_div_of_mul_eq_right c.ne_zero ?_⟩;dsimp[Function.comp_apply];rw[<-s.2,<-q.2,<-Fin.prod_univ_succAbove f i]) λg v h u o=>by
      funext j;by_cases b:j=i
      · rw[b,(mem_filter.mp v).2,(mem_filter.mp u).2]
      · obtain⟨r,rfl⟩:=Fin.exists_succAbove_eq b;exact congrFun o r).trans (ih (n/p))
    exact (card_le_card e).trans (card_biUnion_le.trans ((sum_le_sum λi _=>d i).trans (by simp[Nat.factorial_succ])))
lemma du {d c:Type*}[DecidableEq d][DecidableEq c](M:Finset d)(N:Finset c)(x:d->c->C){D:R}(k:0<=D)(j:∀b:d->C,∑ n∈N,‖∑ m∈M,b m*x m n‖^2<=D*∑ m∈M,‖b m‖^2)(a:c->C):∑ m∈M,‖∑ n∈N,a n*x m n‖^2<=D*∑ n∈N,‖a n‖^2:=by
 let L:=∑ m∈M,‖∑ n∈N,a n*x m n‖^2
 by_cases i:L=0
 · change L<=_;rw[i];exact m0 k (sN N a)
 · have e:0<L:=lt_of_le_of_ne (sum_nonneg λ_ _=>q0 _) (Ne.symm i)
   let b m:=starRingEnd C (∑ n∈N,a n*x m n);have h:L=(∑ n∈N,a n*∑ m∈M,b m*x m n).re:=(by simpa using congrArg Complex.re ((by rw[ofReal_sum];exact sC λm _=>by dsimp[b];rw[mul_comm,mul_conj,normSq_eq_norm_sq]:(L:C)=∑ m∈M,b m*∑ n∈N,a n*x m n).trans (by simp_rw[mul_sum];rw[sum_comm];exact sC λ_ _=>sC λ_ _=>by ring:_=∑ n∈N,a n*∑ m∈M,b m*x m n)));have f:L<=∑ n∈N,‖a n‖*‖∑ m∈M,b m*x m n‖:=by rw[h,re_sum];exact sL λ_ _=>(re_le_norm _).trans (by rw[nM])
   have g:L^2<=(∑ n∈N,‖a n‖^2)*(D*L):=(pow_le_pow_left₀ e.le f 2).trans<|(sum_mul_sq_le_sq_mul_sq N _ _).trans<|mL (by rw[<-show ∑ m∈M,‖b m‖^2=L from sC λ_ _=>by dsimp[b];rw[Complex.norm_conj]];exact j b) (sN N a);nlinarith only[e,g]
lemma wG {U:Finset R}(d:WellSpaced U)(t:R):∑ r∈U,exp (-((t-r)^2)/4)<=10:=by
 have g:∀r∈U,exp (-((t-r)^2)/4)<=exp (1/4)*∫ u in (r-1/2)..(r+1/2),exp (-(u-t)^2/8):=λr _=>by
  have f:=integral_mono_on (μ:=volume) (by linarith:r-1/2<=r+1/2) (intervalIntegrable_const (c:=exp (-((t-r)^2)/4))) (iI (by fun_prop:Continuous λu=>exp (1/4)*exp (-(u-t)^2/8))) λu e=>by
   rw[<-exp_add];refine eL ?_
   have h:(u-r)^2<=1/4:=(by rw[<-sq_abs (u-r)];exact (pow_le_pow_left₀ (a0 _) (abs_le.mpr ⟨by linarith[e.1],by linarith[e.2]⟩:|u-r|<=1/2) 2).trans (by norm_num));nlinarith only[h,q0 ((u-r)+(t-r))]
  rw[iK,iC,show (r+1/2)-(r-1/2)=1 by ring,one_mul] at f;exact f
 have b:Integrable (λu:R=>exp (-(u-t)^2/8)) volume:=(g8.comp_sub_right t).congr (eF λu=>by ring_nf);have a:=wI d (λ_=>e0 _) b.integrableOn λ_ _=>Set.subset_univ _;rw[Measure.restrict_univ] at a
 exact ((sL g).trans_eq (mul_sum _ _ _).symm).trans<|(mL (a.trans_eq (by rw[integral_sub_right_eq_self (λu:R=>exp (-u^2/8)) t,show (λu:R=>exp (-u^2/8))=λu=>exp (-(1/8:R)*u^2) from funext λu=>by congr 1;ring,gI])) (e0 _)).trans (by nlinarith only[eQ,s8,sqrt_nonneg (8*π)])
lemma hK {w:ℕ->R}(d:∀n,0<=w n)(L:Summable λn:ℕ=>w (n+1)/((n+1:ℕ):R)^2){P T e E:R}(G:1<=P)(J:0<=e)(V:0<=E){S:Finset ℕ}(l:∀n∈S,0< w n/\P<=(n:R)/\(n:R)<=2*P){U:Finset R}(x:WellSpaced U)(F:∀t∈U,|t|<=T)(O:∀u:R,|u|<=2*T->‖cs w P u‖<=20*P*exp (-(u^2)/4)+e*E)(a:ℕ->C):∑ t∈U,‖dirPoly a S (I*t)‖^2<=(400+2*e)*(P+(U.card:R)*E)*∑ n∈S,‖a n‖^2/w n:=by
 let D:=2*(200*P+(U.card:R)*(e*E));let f (t:R) (n:ℕ):C:=(√(w n):C)*(n:C)^(-(I*t))
 have B:∀b:R->C,∑ n∈S,‖∑ t∈U,b t*f t n‖^2<=D*∑ t∈U,‖b t‖^2:=λb=>by
  let g (n:ℕ):=∑ t∈U,b t*(n:C)^(-(I*t));let q (n:ℕ):=w (n+1)*gw P (n+1)*‖g (n+1)‖^2;have y:∀n∈S,(1/2:R)<=gw P n:=λn c=>by have o:=(one_le_div (by linarith)).mpr (l n c).2.1;have N:log ((n:R)/P)<=7/10:=(log_le_log (by linarith) ((div_le_iff₀ (by linarith)).mpr (l n c).2.2)).trans (by linarith[log_two_lt_d9]);have p:log ((n:R)/P)^2<=log 2:=(pow_le_pow_left₀ (l0 o) N 2).trans (by linarith[log_two_gt_d9]);exact (show (1/2:R)=exp (-log 2) by rw[exp_neg,exp_log two_pos,one_div]).le.trans (eL (by linarith))
  have i:∀u:R,Summable λn:ℕ=>(w (n+1):C)*((n+1:ℕ):C)^(-(I*u))*(gw P (n+1):C):=λu=>
   Summable.of_norm_bounded (L.mul_left (exp 2*P^2)) λn=>by let m:=n+1;simp only[nM,nR,oN (d _),u1 (succ_pos n),mul_one,oN (e0 _)];exact (mL ((eL (by nlinarith only[q0 (log ((m:R)/P)-1)]:-(log ((m:R)/P))^2<=2+-(2*log ((m:R)/P)))).trans_eq (by rw[exp_add,e2 (nP (succ_pos n)) (by linarith)])) (d _)).trans_eq (by ring)
  have v:∀n,0<=w n*gw P n:=λn=>m0 (d n) (e0 _)
  have p:Summable q:=Summable.of_nonneg_of_le (λ_=>m0 (v _) (q0 _)) (λn=>by
   simp only[q,Complex.ofReal_zero,mul_zero,neg_zero,Complex.cpow_zero,mul_one,nM,nR,oN (d _),oN (e0 _)];rw[mul_comm ((∑ t∈U,‖b t‖)^2)];exact mL (pow_le_pow_left₀ (n0 _) ((norm_sum_le _ _).trans_eq (sC λt _=>by rw[nM,u1 (succ_pos n),mul_one])) 2) (v _)) ((i 0).norm.mul_left ((∑ t∈U,‖b t‖)^2))
  have z:∑ n∈S,‖∑ t∈U,b t*f t n‖^2<=2*∑' k:ℕ,q k:=by
   have o:∀n∈S,1<=n:=λn c=>Nat.cast_pos (α:=R) |>.mp (by linarith[(l n c).2.1])
   refine (show _<=2*∑ k∈S.image (· - 1),q k by
    rw[sum_image λa s b Q h=>by have:=o a s;have:=o b Q;omega,mul_sum];refine sL λn c=>?_;have X:=o n c;dsimp[q]
    rw[show n-1+1=n by omega,show ‖∑ t∈U,b t*f t n‖^2=w n*‖g n‖^2 by
     rw[show ∑ t∈U,b t*f t n=(√(w n):C)*g n by rw[mul_sum];exact sC λ_ _=>by dsimp[f];ring,nM,nR,oN (sqrt_nonneg _),mul_pow,sq_sqrt (d n)]]
    nlinarith only[y n c,m0 (d n) (q0 ‖g n‖)]).trans (mL (p.sum_le_tsum _ λ_ _=>m0 (v _) (q0 _)) z2)
  have A:((∑' n:ℕ,q n:R):C)=∑ t∈U,∑ r∈U,b t*star (b r)*cs w P (t-r):=by
   rw[Complex.ofReal_tsum]
   simp_rw[show ∀n:ℕ,((q n:R):C)=∑ t∈U,∑ r∈U,b t*star (b r)*((w (n+1):C)*((n+1:ℕ):C)^(-(I*↑(t-r)))*(gw P (n+1):C)) from λn=>by
    let m:=n+1;simp only[q,ofReal_mul,g,qS,mul_sum];refine sC λt _=>sC λr _=>?_
    rw[star_mul',cS (succ_pos n)];have s:(m:C)^(-(I*t))*(m:C)^(I*r)=(m:C)^(-(I*↑(t-r))):=(by rw[<-cpow_add _ _ (cast_ne_zero.mpr (Nat.succ_ne_zero n))];congr 1;push_cast;ring);linear_combination (w m:C)*(gw P m:C)*(b t*star (b r))*s]
   rw[Summable.tsum_finsetSum λt _=>summable_sum λr _=>(i (t-r)).mul_left _];exact sC λt _=>by rw[Summable.tsum_finsetSum λr _=>(i (t-r)).mul_left _];exact sC λ_ _=>by unfold cs;exact tsum_mul_left
  have W:∑' n:ℕ,q n<=(200*P+(U.card:R)*(e*E))*∑ t∈U,‖b t‖^2:=by
   rw[<-Complex.ofReal_re (∑' n,q n),A]
   exact (re_le_norm _).trans<|((norm_sum_le _ _).trans<|sL λt K=>(norm_sum_le _ _).trans<|sL λr M=>by
    rw[nM,nM,norm_star];exact mL (O (t-r) (by linarith[abs_sub t r,F t K,F r M])) (by positivity)).trans<|
    sc U b (λt r=>20*P*exp (-((t-r)^2)/4)+e*E) _ (λ_ _ _ _=>by positivity)
    (λt _ r _=>by rw[show (r-t)^2=(t-r)^2 by ring]) λt _=>by rw[sum_add_distrib,<-mul_sum,sum_const,nsmul_eq_mul];nlinarith only[wG x t,G]
  exact z.trans (by dsimp[D];linarith)
 have j:=du U S f (by dsimp[D];positivity) B (λn=>a n/√(w n))
 rw[show ∑ t∈U,‖∑ n∈S,a n/(√(w n):C)*f t n‖^2=∑ t∈U,‖dirPoly a S (I*t)‖^2 from
   sC λ_ _=>congrArg (·^2)<|congrArg norm<|sC λn c=>by dsimp[f];rw[<-mul_assoc,div_mul_cancel₀ _ (ofReal_ne_zero.mpr (sqrt_pos.mpr (l n c).1).ne')],
  show ∑ n∈S,‖a n/(√(w n):C)‖^2=∑ n∈S,‖a n‖^2/w n from
   sC λn c=>by rw[norm_div,nR,oN (sqrt_nonneg _),div_pow,sq_sqrt (l n c).1.le]] at j
 exact j.trans (mR (by dsimp[D];nlinarith only[G,J,m0 (nN U.card) V]) (sum_nonneg λn _=>div_nonneg (q0 _) (d n)))
lemma gM (L:R):∫ y:R,ce ((2+I*(y:C))^2/4-(2+I*y)*L)=((2*√π*exp (-L^2):R):C):=by
 rw[show (λy:R=>ce ((2+I*(y:C))^2/4-(2+I*y)*L))=λy:R=>ce ((-1/4:C)*(y:C)^2+(I*↑(1-L))*y+↑(1-2*L)) from
  funext λy=>by congr 1;push_cast;ring_nf;rw[I_sq];ring,integral_cexp_quadratic (by norm_num:(-1/4:C).re<0)]
 rw[show (π:C) / -(-1/4:C)=↑(4*π) by push_cast;ring,qR (by positivity),sqrt_mul (by norm_num),show √4=2 by rw[show (4:R)=2^2 by norm_num,sqrt_sq z2],
  show (↑(1-2*L):C)-(I*↑(1-L))^2/(4*(-1/4:C))=↑(-L^2) by rw[mul_pow,I_sq];push_cast;ring,<-Complex.ofReal_exp,<-ofReal_mul]
lemma gT {w:ℕ->R}(e:∀n,0<=w n)(i:Summable λn:ℕ=>w (n+1)/((n+1:ℕ):R)^2){P:R}(h:0<P)(u:R){L:C->C}(k:∀y:R,L (2+I*y+I*u)=∑' n:ℕ,(w (n+1):C)/((n+1:ℕ):C)^(2+I*y+I*u)):((2*√π:R):C)*cs w P u=∫ y:R,cw P (2+I*y)*L (2+I*y+I*u):=by
 let a (n:ℕ) (y:R):C:=(w (n+1):C)*((n+1:ℕ):C)^(-(I*u))*ce ((2+I*(y:C))^2/4-(2+I*y)*log (((n+1:ℕ):R)/P));let c (n:ℕ):=exp 1*P^2*(w (n+1)/((n+1:ℕ):R)^2)
 have b:∀n y,‖a n y‖=c n*exp (-(1/4)*y^2):=λn y=>by
  let m:=n+1
  rw[show ‖a n y‖=w m*exp (1+-(1/4)*y^2+-(2*log ((m:R)/P))) by
   simp only[a,m,nM,nR,oN (e _),u1 (succ_pos n),norm_exp,mul_one];congr 2;simp[sq];ring,exp_add,exp_add,e2 (nP (succ_pos n)) h];dsimp[c,m];ring
 have d:∀n,AEStronglyMeasurable (a n) volume:=λ_=>(by fun_prop:Continuous _).aestronglyMeasurable
 have f:(∑' n,∫ y,a n y)=∫ y,∑' n,a n y:=by
  refine (integral_tsum d ?_).symm;have j:∀n,∫⁻ y,‖a n y‖ₑ=ENNReal.ofReal (c n*√(4*π)):=λn=>by rw[<-ofReal_integral_norm_eq_lintegral_enorm ((g4.const_mul (c n)).mono' (d n) (eF λy=>by rw[b]))];congr 1;simp_rw[b];rw[integral_const_mul,gI]
  simp_rw[j];have g:Summable λn:ℕ=>c n*√(4*π):=(i.mul_left (exp 1*P^2*√(4*π))).congr λ_=>by dsimp[c];ring
  rw[<-ENNReal.ofReal_tsum_of_nonneg (λn=>m0 (m0 (by positivity) (div_nonneg (e _) (q0 _))) (sqrt_nonneg _)) g];exact ENNReal.ofReal_ne_top
 rw[cs,<-tsum_mul_left,show (∑' n,((2*√π:R):C)*((w (n+1):C)*((n+1:ℕ):C)^(-(I*u))*(gw P (n+1):C)))=∑' n,∫ y,a n y from
  tsum_congr λn=>by simp only[a,integral_const_mul,gM];push_cast;ring,f]
 refine integral_congr_ae (eF λy=>?_);dsimp only;rw[k y,<-tsum_mul_left];refine tsum_congr λn=>?_;have h':=succ_pos n;let m:=n+1
 simp only[a,cw];rw[nE h',nE h',log_div (nP h').ne' h.ne',mul_div_assoc',eq_div_iff (Complex.exp_ne_zero _),mul_assoc,mul_assoc,<-Complex.exp_add,<-Complex.exp_add,mul_comm (w m:C)];congr 2;push_cast;ring
lemma rB {G:C->C}{a b Y B:R}(f:a<=b)(g:0<=Y)(j:DifferentiableOn C G (uIcc a b ×ℂ uIcc (-Y) Y))(k:∀s:R,|s|=Y->∀x∈Set.uIoc a b,‖G (x+I*s)‖<=B):‖(∫ y in (-Y)..Y,G (b+I*y)) - ∫ y in (-Y)..Y,G (a+I*y)‖<=2*(b-a)*B:=by
 let z:C:=(a:C)+(-Y:C)*I;let w:C:=(b:C)+(Y:C)*I;have d:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w (by simpa[z,w] using j);have c:z.re=a/\z.im=-Y/\w.re=b/\w.im=Y:=by simp[z,w]
 simp only[c.1,c.2.1,c.2.2.1,c.2.2.2,smul_eq_mul,ofReal_neg] at d;simp_rw[show ∀q:C,q*I=I*q from λq=>mul_comm _ _] at d;have l:I*((∫ y in (-Y)..Y,G (b+I*y)) - ∫ y in (-Y)..Y,G (a+I*y))=(∫ x in a..b,G (x+I*Y)) - ∫ x in a..b,G (x+I*(-Y:R)):=by simp only[ofReal_neg];linear_combination d
 have h:=congrArg norm l;rw[nM,norm_I,one_mul] at h;rw[h]
 have e:∀s:R,|s|=Y->‖∫ x in a..b,G (x+I*s)‖<=(b-a)*B:=λs i=>
  (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) (k s i)).trans (by rw[aN (sub_nonneg.mpr f),mul_comm])
 linarith[norm_sub_le (∫ x in a..b,G (x+I*Y)) (∫ x in a..b,G (x+I*(-Y:R))),e Y (aN g),e (-Y) (by rw[abs_neg,aN g])]
lemma iP (P u:R):Integrable (λy:R=>cw P (2+I*y)/(1+I*↑(y+u))) volume:=
 iV (g4.const_mul (exp (1+2*log P))) (((wD P).continuous.comp (cL 2)).div (by fun_prop) λ_=>cR (by simp))
  λy=>by rw[norm_div,w2];exact div_le_self (by positivity) (g1 (by simp))
lemma n1 {P:R}(m:1<=P)(u:R):‖pI P u‖<=20*P*exp (-(u^2)/4)+4:=by
 unfold pI;let w (y:R):C:=1+I*↑(y+u);let h (y t:R):C:=cw P (2+I*y)*ce (-(w y)*t);let g (t:R):C:=ce ((-1:C)*(t:C)^2+(1+2*log P-I*u)*t+↑(-(log P)^2));have l:∀y:R,cw P (2+I*y)/w y=∫ t in Set.Ioi (0:R),h y t:=λy=>by rw[show (λt:R=>h y t)=λt:R=>cw P (2+I*y)*ce (-(w y)*(t:C)) from rfl,integral_const_mul,integral_exp_mul_complex_Ioi (by simp[w]:(-(w y)).re<0) 0];simp[div_eq_mul_inv]
 have c:Integrable (Function.uncurry h) (volume.prod (volume.restrict (Set.Ioi (0:R)))):=
  ((g4.const_mul (exp (1+2*log P))).mul_prod (integrableOn_exp_mul_Ioi (by norm_num:(-1:R)<0) 0)).mono'
   (by fun_prop:Continuous (Function.uncurry h)).aestronglyMeasurable
   (eF λp=>by dsimp[Function.uncurry,h];rw[nM,w2,norm_exp];exact le_of_eq (by congr 2;simp[w]))
 have e:∫ y:R,cw P (2+I*y)/w y=((2*√π:R):C)*∫ t in Set.Ioi (0:R),g t:=by
  simp_rw[l];rw[integral_integral_swap c,<-integral_const_mul];refine setIntegral_congr_fun measurableSet_Ioi λt _=>?_
  have j:∀y:R,h y t=ce ((t:C)*(1-I*u))*ce ((2+I*(y:C))^2/4-(2+I*y)*↑(t-log P)):=λy=>by dsimp[h,cw,w];rw[<-Complex.exp_add,<-Complex.exp_add];congr 1;push_cast;ring
  simp_rw[j];rw[integral_const_mul,gM (t-log P),show ((2*√π*exp (-(t-log P)^2):R):C)=↑(2*√π)*ce ↑(-(t-log P)^2) by rw[ofReal_mul,Complex.ofReal_exp]];dsimp[g];rw[mul_comm (ce _),mul_assoc,<-Complex.exp_add];congr 2;push_cast;ring
 have a:∀t:R,‖g t‖=exp (t-(t-log P)^2):=λt=>by dsimp[g];rw[norm_exp];congr 1;simp[sq];ring
 have b:Integrable g volume:=iV (((iG zero_lt_one).comp_sub_right (log P+1/2)).const_mul (exp (1/4+log P))) (by fun_prop) λt=>by rw[a,<-exp_add];exact le_of_eq (congrArg exp (by ring))
 have i:‖∫ t:R,g t‖=√π*exp (1/4)*P*exp (-(u^2)/4):=by
  rw[show (∫ t:R,g t)=(π / -(-1:C))^(1/2:C)*ce (↑(-(log P)^2)-(1+2*log P-I*u)^2/(4*(-1:C))) from integral_cexp_quadratic (by norm_num:(-1:C).re<0) _ _]
  rw[nM,show (π:C) / -(-1:C)=↑π by push_cast;ring,qR pi_pos.le,nR,oN (sqrt_nonneg _),
   show ((↑(-(log P)^2):C)-(1+2*(log P:C)-I*u)^2/(4*(-1:C)))=
    ((1/4+log P+-(u^2)/4:R):C)-I*((u/2+u*log P:R):C) by push_cast;ring_nf;rw[I_sq];ring,
   norm_exp,show (((1/4+log P+-(u^2)/4:R):C)-I*((u/2+u*log P:R):C)).re=1/4+log P+-(u^2)/4 by simp[sq],
   exp_add,exp_add,exp_log (by linarith)];ring
 have f:‖∫ t in (Set.Ioi (0:R))ᶜ,g t‖<=1:=by
  rw[Set.compl_Ioi]
  exact ((norm_integral_le_integral_norm _).trans<|setIntegral_mono_on b.norm.integrableOn (integrableOn_exp_mul_Iic (by norm_num:(0:R)<1) 0) measurableSet_Iic λt _=>by
   rw[a,one_mul];exact eL (by nlinarith only[q0 (t-log P)])).trans_eq (by rw[integral_exp_mul_Iic (by norm_num:(0:R)<1) 0];simp)
 rw[e,nM,nR,oN (by positivity),show ∫ t in Set.Ioi (0:R),g t=(∫ t:R,g t) - ∫ t in (Set.Ioi (0:R))ᶜ,g t from eq_sub_of_add_eq (integral_add_compl measurableSet_Ioi b)];have d:‖(∫ t:R,g t) - ∫ t in (Set.Ioi (0:R))ᶜ,g t‖<=√π*exp (1/4)*P*exp (-(u^2)/4)+1:=by linarith[norm_sub_le (∫ t:R,g t) (∫ t in (Set.Ioi (0:R))ᶜ,g t)]
 have k:=(mL d (by positivity:0<=2*√π)).trans_eq (by ring_nf;rw[sq_sqrt pi_pos.le];ring:_=2*π*exp (1/4)*P*exp (-(u^2)/4)+2*√π);have hs':2*√π<=4:=by linarith[(sqrt_le_left z2).mpr (by linarith[pi_lt_four]:π<=2^2)]
 nlinarith only[k,hs',(by nlinarith only[eQ,pi_lt_four,pi_pos]:2*π*exp (1/4)<=20),m0 (by linarith:0<=P) (e0 (-(u^2)/4))]
lemma oP {z g:C}{P u B:R}(b:1<=P)(h:((2*√π:R):C)*z=pI P u+g)(c:‖g‖<=B):‖z‖<=20*P*exp (-(u^2)/4)+B/2+2:=by have a:=congrArg norm h;rw[nM,nR,oN (by positivity)] at a;have d:2*‖z‖<=2*√π*‖z‖:=mR (by linarith[(le_sqrt zero_le_one pi_pos.le).mpr (by linarith[pi_gt_three])]) (n0 z);linarith[norm_add_le (pI P u) g,n1 b u,m0 (by linarith:0<=P) (e0 (-(u^2)/4))]
lemma zN {s:C}(a:s≠1):dZ s=riemannZeta s-1/(s-1):=by rw[dZ,dslope_of_ne _ a,slope_def_field,zetaG_apply_ne_one a,zetaG_one];field_simp[sub_ne_zero.mpr a]
lemma zI:∃c>0,∀t:R,‖riemannZeta (I*t)‖<=c*√(|t|+1)*log (|t|+3):=by
 obtain⟨k,d,y⟩:=riemannZeta_vk_bound
 have D:ContinuousOn (λt:R=>‖riemannZeta (I*t)‖) (Set.Icc (-10) 10):=ContinuousOn.norm λt _=>
  ((differentiableAt_riemannZeta (cR (by simp))).continuousAt.comp (cM I continuous_ofReal).continuousAt).continuousWithinAt
 obtain⟨o,_,B⟩:=isCompact_Icc.exists_isMaxOn ⟨0,by norm_num,by norm_num⟩ D;refine⟨‖riemannZeta (I*o)‖+2*k+1,by positivity,λt=>?_⟩;have v:=l1 (by linarith[a0 t]:3<=|t|+3);have q:=one_le_sqrt.mpr (by linarith[a0 t]:1<=|t|+1)
 by_cases b:|t|<=10
 · have E:‖riemannZeta (I*t)‖<=‖riemannZeta (I*o)‖:=B (abs_le.mp b);rw[mul_assoc];nlinarith only[E,(by nlinarith only[q,v]:1<=√(|t|+1)*log (|t|+3)),n0 (riemannZeta (I*o)),d]
 · push Not at b;let s:C:=1-I*t
   rw[show I*(t:C)=1-s by dsimp[s];ring,riemannZeta_one_sub (s:=s) (λn=>cR (by simp[s];linarith[nN n])) (cI (by simp[s];intro h;rw[h,abs_zero] at b;linarith)),nM,nM,nM,nM]
   have z:‖(2:C)‖*‖(2*(π:C))^(-s)‖<=1:=by
    rw[Complex.norm_ofNat,show 2*(π:C)=↑(2*π) by push_cast;rfl,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity:(0:R)<2*π),
     show (-s).re=-1 by simp[s],rpow_neg_one,show 2*(2*π)⁻¹=1/π by field_simp[pi_pos.ne']]
    exact div_le_one_of_le₀ (by linarith[pi_gt_three]) pi_pos.le
   have w:‖Complex.Gamma s‖*‖Complex.cos ((π:C)*s/2)‖<=2*√(|t|+1):=by
    have f:t≠0:=λh=>by rw[h,abs_zero] at b;linarith
    let a:=π*t/2;let g:=Complex.Gamma s;let c:=Complex.cos ((π:C)*s/2);have i:∀r:R,‖Complex.sin ((r:C)*I)‖=|sinh r|:=λr=>by rw[Complex.sin_mul_I,nM,norm_I,mul_one,<-Complex.ofReal_sinh,nR,norm_eq_abs]
    have x:‖g‖^2=π*|t|/|sinh (2*a)|:=by
     have e:g*starRingEnd C g=(I*t)*((π:C)/Complex.sin ((π:C)*(I*t))):=(by dsimp[g];rw[<-Complex.Gamma_conj,show starRingEnd C s=1+I*t by simp[s],add_comm (1:C),Complex.Gamma_add_one _ (mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr f))];linear_combination (I*t)*Complex.Gamma_mul_Gamma_one_sub (I*t));have u:=congrArg norm e
     rw[mul_conj,nR,oN (Complex.normSq_nonneg _),normSq_eq_norm_sq,nM,nM,norm_I,one_mul,nR,norm_eq_abs,norm_div,nR,oN pi_pos.le,
      show (π:C)*(I*t)=↑(2*a)*I by dsimp[a];push_cast;ring,i] at u
     rw[u];ring
    have j:‖c‖=|sinh a|:=(by dsimp[c];rw[show (π:C)*s/2=-((a:C)*I)+(π:C)/2 by dsimp[s,a];push_cast;ring,Complex.cos_add_pi_div_two,norm_neg,Complex.sin_neg,norm_neg,i]);have m:(‖g‖*‖c‖)^2<=π*|t|/2:=by rw[mul_pow,x,j,div_mul_eq_mul_div,sinh_two_mul,abs_mul,abs_mul,abs_two,abs_of_pos (cosh_pos a)];have p:|sinh a|≠0:=abs_ne_zero.mpr (sinh_ne_zero.mpr (by dsimp[a];positivity [pi_pos.ne',f]));have l:|sinh a|/cosh a<=1:=(by rw[<-abs_of_pos (cosh_pos a),<-abs_div,<-tanh_eq_sinh_div_cosh];exact (abs_tanh_lt_one a).le);rw[show π*|t| *|sinh a|^2/(2*|sinh a| *cosh a)=(π*|t|/2)*(|sinh a|/cosh a) by field_simp[p,(cosh_pos a).ne']];nlinarith only[l,show 0<=π*|t|/2 by positivity]
    exact ((le_sqrt (by positivity) (by positivity)).mpr m).trans<|by rw[<-sqrt_sq z2,<-sqrt_mul (by norm_num)];exact sqrt_le_sqrt (by nlinarith only[pi_lt_four,a0 t])
   have hζ1:‖riemannZeta s‖<=k*log (|t|+3):=(by have A:=y 1 (-t) (by simpa using b.le) (by rw[abs_neg];linarith[rpow_nonneg (l0 (by linarith:(1:R)<=|t|)) (-(0.85:R))]) one_le_two;rw[ofReal_one,show (1:C)+I*((-t:R):C)=s by dsimp[s];push_cast;ring,abs_neg] at A;exact A.trans (mL ((r1 (l1 (by linarith)) (by norm_num)).trans (log_le_log (by linarith) (by linarith))) d.le));have e:=(mul_le_mul (mul_le_mul z w (by positivity) zero_le_one) hζ1 (n0 _) (by positivity)).trans_eq (by ring:_=(2*k)*(√(|t|+1)*log (|t|+3)));rw[<-mul_assoc] at e;nlinarith only[e,show 0<=√(|t|+1)*log (|t|+3) by positivity,n0 (riemannZeta (I*o))]
lemma zS {f y:R}(g:0< f)(w:f<=2)(r:2<=|y|):‖dZ (f+I*y)‖<=20*(|y|+1)^2:=by
 set s:C:=f+I*y;have o:s≠1:=cI (by simp[s];intro h;rw[h,abs_zero] at r;linarith);have p:0< s.re:=by simp[s,g]
 rw[zN o,riemannZeta_eq_hurwitzEM2 (N:=1) le_rfl p o];unfold hurwitzEM2;let a:=∑ n∈range 1,(((n:R)+1:R):C)^(-s);let b:=(((1:ℕ):R)+1:C)^(1-s)/(s-1);let c:=(1/2:C)*(((1:ℕ):R)+1:C)^(-s);let i n:=∫ x in (0:R)..1,(((x^2-x)/2:R):C)*((((1+n:ℕ):R)+1+x:R):C)^(-(s+2));let d:=s*(s+1)*∑' n,i n;let e:C:=1/(s-1);have q:(((1:ℕ):R)+1:C)=((2:R):C):=by push_cast;ring
 have u:2<=‖s-1‖:=by have:=abs_im_le_norm (s-1);simp[s] at this;linarith
 have B:‖b‖<=1:=by dsimp only[b];rw[norm_div,q,Complex.norm_cpow_eq_rpow_re_of_pos two_pos,show (1-s).re=1-f by simp[s]];exact (div_le_div₀ (by positivity) (r1 one_le_two (by linarith:1-f<=1)) two_pos u).trans (by norm_num)
 have A:‖c‖<=1:=by dsimp only[c];rw[nM,q,Complex.norm_cpow_eq_rpow_re_of_pos two_pos,show (-s).re=-f by simp[s],show ‖(1/2:C)‖=(1/2:R) by norm_num];linarith[rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith:-f<=0)]
 obtain⟨l,j⟩:=summable_and_tsum_rpow_tail (N:=1) le_rfl g;have k:∀n,‖i n‖<=(1/8:R)*((1+n:ℕ):R)^(-(f+2)):=λn=>by simpa[i,s] using norm_em2_tail_term_le (α:=1) one_pos le_rfl p n
 have m:=Summable.of_nonneg_of_le (λ_=>n0 _) k (l.mul_left _);have t:‖∑' n,i n‖<=1/4:=(norm_tsum_le_tsum_norm m).trans<|(m.tsum_le_tsum k (l.mul_left _)).trans<|by rw[tsum_mul_left];exact (mL j (by norm_num)).trans (by simp;norm_num)
 have v:‖s‖<=2+|y|:=(norm_add_le (f:C) (I*y)).trans (by simp[aN g.le];linarith);have z:‖d‖<=(2+|y|)*(3+|y|)/4:=by dsimp[d];rw[nM,nM];exact (mul_le_mul (mul_le_mul v ((norm_add_le s 1).trans (by rw[norm_one];linarith):‖s+1‖<=3+|y|) (n0 _) (by positivity)) t (n0 _) (by positivity)).trans_eq (by ring)
 have j:‖a+b+c-d-e‖<=1+1+1+(2+|y|)*(3+|y|)/4+1:=by linarith[norm_sub_le (a+b+c-d) e,norm_sub_le (a+b+c) d,norm_add_le (a+b) c,norm_add_le a b,(by simp[a]:‖a‖=1),(d1 (by linarith):‖e‖<=1)]
 simpa[a,b,c,d,e,i] using (show ‖a+b+c-d-e‖<=20*(|y|+1)^2 by nlinarith only[j,r])
lemma sV:Summable λn:ℕ=>vonMangoldt (n+1)/((n+1:ℕ):R)^2:=
 ((LSeriesSummable_vonMangoldt (by simp:1<(2:C).re)).norm.comp_injective Nat.succ_injective).congr λn=>by dsimp[Function.comp_apply];rw[LSeries.term_of_ne_zero (Nat.succ_ne_zero n),norm_div,nR,oN vonMangoldt_nonneg,Complex.norm_natCast_cpow_of_pos (succ_pos n)];simp
end
end H
open H
theorem prime_large_values (a : ℕ → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) {P T V : ℝ} (hP : 2 ≤ P) (hT : 2 ≤ T) (hV : 1 ≤ V) {S_p : Finset ℕ} (hSp : ∀ p ∈ S_p, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) {Tset : Finset ℝ} (hws : WellSpaced Tset) (hTset : ∀ t ∈ Tset, |t| ≤ T) (hlarge : ∀ t ∈ Tset, V⁻¹ ≤ ‖dirPoly a S_p (1 + Complex.I * (t : ℂ))‖) : let k : ℕ := max 1 ⌈Real.log T / Real.log P⌉₊; (Tset.card : ℝ) ≤ 10 ^ 6 * V ^ (2 * k) * (80 : ℝ) ^ k * (k : ℝ) ^ k * ((k : ℝ) * Real.log (2 * P) + 1) := by
 classical
 intro k;have O:T<=P^k:=by have hk':(⌈log T/log P⌉₊:R)<=k:=(by exact_mod_cast le_max_right 1 ⌈log T/log P⌉₊);have h:=eL ((div_le_iff₀ (log_pos (by linarith:1<P))).mp ((le_ceil (log T/log P)).trans hk'));rwa[exp_log (by linarith),mul_comm,<-rpow_def_of_pos (by linarith),rpow_natCast] at h
 let N:=⌊(2*P)^k⌋₊;have o:(1:R)<=(2*P)^k:=one_le_pow₀ (by linarith);have A:1<=N:=Nat.one_le_iff_ne_zero.mpr (by have:=Nat.floor_pos.mpr o;omega);let F:=Fintype.piFinset λ_:Fin k=>S_p;let m n:=F.filter λg=>∏ i,g i=n;let b n:=∑ f∈m n,∏ i,a (f i)
 have q:∀f∈F,∏ i:Fin k,f i∈Icc 1 N:=λf e=>mem_Icc.mpr ⟨one_le_prod' λi _=>(hSp _ (mem_piFinset.mp e i)).1.one_le,
  Nat.le_floor<|by rw[cast_prod];exact (prod_le_prod (λ_ _=>nN _) λi _=>(hSp _ (mem_piFinset.mp e i)).2.2).trans (by simp)⟩
 have u:∀t:R,dirPoly a S_p (1+I*t)^k=dirPoly (λn=>b n/n) (Icc 1 N) (I*t):=λt=>by
  rw[dirPoly_one_add a S_p λp c=>(hSp p c).1.one_le];unfold dirPoly;rw[sum_pow',<-sum_fiberwise_of_maps_to q];refine sC λn _=>?_;dsimp[b,m];rw[sum_div,sum_mul]
  refine sC λf e=>?_;have j:=mem_filter.mp e;rw[prod_mul_distrib,prod_div_distrib,<-cast_prod]
  have c:∏ i:Fin k,(f i:C)^(-(I*t))=((∏ i:Fin k,f i:ℕ):C)^(-(I*t)):=by
   have d:∀i:Fin k,0< f i:=λi=>(hSp _ (mem_piFinset.mp j.1 i)).1.pos
   rw[nE (prod_pos λi _=>d i),cast_prod,log_prod λi _=>(nP (d i)).ne',ofReal_sum,mul_sum,Complex.exp_sum];exact prod_congr rfl λi _=>nE (d i) _
  rw[c,j.2]
 have M:∑ p∈S_p,(1:R)/p<=2:=((sL λp c=>one_div_le_one_div_of_le (by linarith) (hSp p c).2.1).trans_eq (by simp[div_eq_mul_inv]:_=(S_p.card:R)/P)).trans<|(div_le_div_of_nonneg_right ((Nat.cast_le.mpr ((card_le_card λp c=>mem_Icc.mpr ⟨(hSp p c).1.one_le,Nat.le_floor (hSp p c).2.2⟩).trans (by simp))).trans (floor_le (by linarith:(0:R)<=2*P))) (by linarith)).trans_eq (by field_simp[show P≠0 by linarith])
 have z:∑ n∈Icc 1 N,‖b n/(n:C)‖^2<=k.factorial/P^k*2^k:=by
  have l:∀n∈Icc 1 N,‖b n/(n:C)‖^2<=(k.factorial/P^k)*∑ f∈m n,(1:R)/(∏ i,f i:ℕ):=λn _=>by
   by_cases w:m n=∅
   · simp[b,w]
   · obtain⟨g,D⟩:=nonempty_iff_ne_empty.mpr w;have j:=mem_filter.mp D
     have v:P^k<=n:=by rw[<-j.2,cast_prod];simpa using prod_le_prod (s:=univ) (λ_ _=>by linarith) λi _=>(hSp _ (mem_piFinset.mp j.1 i)).2.1
     have r:‖b n‖<=(m n).card:=(norm_sum_le _ _).trans<|(sL λf _=>(by rw[norm_prod];exact prod_le_one (λ_ _=>n0 _) λi _=>ha _:_<=(1:R))).trans (by simp);rw[sC λf e=>by rw[(mem_filter.mp e).2],sum_const,nsmul_eq_mul,mul_one_div,norm_div,Complex.norm_natCast,sq];exact mul_le_mul (div_le_div₀ (nN _) (r.trans (by exact_mod_cast cP S_p (λp c=>(hSp p c).1) k n)) (by positivity) v) (div_le_div_of_nonneg_right r (nN _)) (by positivity) (by positivity)
  exact ((sL l).trans_eq (by rw[<-mul_sum,sum_fiberwise_of_maps_to q,sum_pow'];congr 1;exact sC λf _=>by rw[cast_prod,one_div,<-prod_inv_distrib];simp[one_div]:_=(k.factorial/P^k)*(∑ p∈S_p,(1:R)/p)^k)).trans (by gcongr)
 have x:=dM (λn=>b n/n) A Subset.rfl (by linarith) hws hTset;have y:(Tset.card:R)*V⁻¹^(2*k)<=∑ t∈Tset,‖dirPoly (λn=>b n/n) (Icc 1 N) (I*t)‖^2:=by rw[<-nsmul_eq_mul,<-sum_const];exact sL λt B=>by rw[<-u t,norm_pow,<-pow_mul,mul_comm k 2];gcongr;exact hlarge t B
 have Q:(N:R)<=(2*P)^k:=floor_le (by positivity);have G:log (2*N+2)<=4*(k*log (2*P)+1):=by have d:=log_le_log (by positivity:(0:R)<2*N+2) (show 2*(N:R)+2<=4*(2*P)^k by linarith);rw[log_mul (by norm_num) (by positivity),log_pow,show (4:R)=2^2 by norm_num,log_pow] at d;push_cast at d;nlinarith only[d,log_two_lt_d9,m0 (nN k) (l0 (by linarith:(1:R)<=2*P))]
 have L:(T+N)/P^k<=2*(2:R)^k:=by rw[div_le_iff₀ (by positivity),mul_assoc,<-mul_pow];have:P^k<=(2*P)^k:=(by rw[mul_pow];nlinarith only[one_le_pow₀ (one_le_two:(1:R)<=2) (n:=k),show (0:R)<=P^k by positivity]);linarith
 have E:(k.factorial:R)<=k^k:=by exact_mod_cast Nat.factorial_le_pow k
 have K:=l0 (by linarith[nN N]:(1:R)<=2*N+2);have J:=l0 (by linarith:(1:R)<=2*P);rw[show (Tset.card:R)=(Tset.card*V⁻¹^(2*k))*V^(2*k) by rw[inv_pow,mul_assoc,inv_mul_cancel₀ (by positivity:V^(2*k)≠0),mul_one]];exact ((mR (y.trans (x.trans (mL z (by positivity)))) (by positivity)).trans_eq (by ring:_=1200*V^(2*k)*((T+N)/P^k)*log (2*N+2)*(k.factorial*2^k))).trans<|(by gcongr:_<=1200*V^(2*k)*(2*(2:R)^k)*(4*(k*log (2*P)+1))*((k:R)^k*2^k)).trans<|(le_of_eq (by rw[show (4:R)^k=(2:R)^k*2^k by rw[<-mul_pow];norm_num];ring:_=9600*V^(2*k)*(4:R)^k*k^k*(k*log (2*P)+1))).trans (by gcongr<;>norm_num)
theorem halasz_int_dyadic : ∃ C > 0, ∀ (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc N (2 * N)) {T : ℝ} (hT : 2 ≤ T) {Tset : Finset ℝ} (hws : WellSpaced Tset) (hTset : ∀ t ∈ Tset, |t| ≤ T), ∑ t ∈ Tset, ‖dirPoly a S (Complex.I * (t : ℂ))‖ ^ 2 ≤ C * ((N : ℝ) + (Tset.card : ℝ) * Real.sqrt T * Real.log (2 * T)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
 obtain⟨Ci,h0,W⟩:=zI;let c:=Ci+2;let o:=400*c+4;have hZ:∀t:R,‖dZ (I*t)‖<=c*√(|t|+1)*log (|t|+3):=λt=>by rw[zN (cR (by simp))];nlinarith only[norm_sub_le (riemannZeta (I*t)) (1/(I*(t:C)-1)),W t,d1 (g1 (by simp:1<=|(I*(t:C)-1).re|)),one_le_sqrt.mpr (by linarith[a0 t]:1<=|t|+1),l1 (by linarith[a0 t]:3<=|t|+3)]
 have f:Summable λn:ℕ=>(1:R)/((n+1:ℕ):R)^2:=((summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective).congr λ_=>by simp[one_div]
 let Z:=∑' n:ℕ,(1:R)/((n+1:ℕ):R)^2
 have Q:∀t:R,‖dZ (2+I*t)‖<=Z+1:=λt=>by
  rw[zN (cR (by simp)),zeta_eq_tsum_one_div_nat_add_one_cpow (by simp:1<((2:C)+I*t).re)];have A:∀n:ℕ,‖(1:C)/(n+1:C)^((2:C)+I*t)‖=1/((n+1:ℕ):R)^2:=λn=>by rw[norm_div,norm_one,<-Nat.cast_succ,Complex.norm_natCast_cpow_of_pos (succ_pos n)];simp
  linarith[(norm_tsum_le_tsum_norm (f.congr λn=>(A n).symm)).trans_eq (tsum_congr A),norm_sub_le (∑' n:ℕ,(1:C)/(n+1:C)^((2:C)+I*t)) (1/((2:C)+I*t-1)),d1 (g1 (by simp;norm_num:1<=|((2:C)+I*t-1).re|))]
 refine⟨400+2*o,by dsimp[o,c];positivity,λa N hN S hS T hT Tset hws hTset=>?_⟩
 have U:=nP hN;have i:(1:R)<=N:=one_le_cast.mpr hN;let E:=exp (1+2*log N)
 have r:∀u:R,|u|<=2*T->‖cs (λ_=>1) N u‖<=20*N*exp (-(u^2)/4)+o*(√T*log (2*T)):=λu w=>by
  have G:=gT (λ_=>zero_le_one) f U u (L:=riemannZeta) λy=>by rw[zeta_eq_tsum_one_div_nat_add_one_cpow (by simp:1<((2:C)+I*y+I*u).re)];exact tsum_congr λ_=>by simp
  let F (z:C):=cw N z*dZ (z+I*u);have m:Differentiable C F:=(wD N).mul ((differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr gD.differentiableOn)).comp (differentiable_id.add_const _));have j:Integrable (λy:R=>F (2+I*y)) volume:=iV (g4.const_mul (E*(Z+1))) (m.continuous.comp (cL 2)) λy=>by dsimp[F,E];rw[a2,nM,w2];exact (mL (Q (y+u)) (by positivity)).trans_eq (by ring)
  have q:0< c:=(by dsimp[c];linarith);have g:1<=log (2*T):=l1 (by linarith)
  have p:∀y:R,‖F (I*y)‖<=(128*c*√T*log (2*T))*exp (-(1/8)*y^2):=λy=>by
   dsimp[F];rw[show I*(y:C)+I*u=I*↑(y+u) by push_cast;ring,nM,w0]
   have hs':√(|y+u|+1)<=2*√T*(|y|+1):=(sqrt_le_left (by positivity)).mpr<|by
    rw[mul_pow,mul_pow,sq_sqrt (by linarith)];nlinarith only[abs_add_le y u,w,hT,a0 y,q0 |y|]
   have hl':log (|y+u|+3)<=4*log (2*T)*(|y|+1):=(by have d:=log_le_log (by linarith[a0 (y+u)]) (by nlinarith only[abs_add_le y u,w,hT,a0 y]:|y+u|+3<=(2*T)*(|y|+3));rw[log_mul (by linarith) (by linarith[a0 y])] at d;nlinarith only[d,lL (by linarith[a0 y]:0< |y|+3),g,a0 y]);have M:=(hZ (y+u)).trans<|(mul_le_mul (mL hs' q.le) hl' (l0 (by linarith[a0 (y+u)])) (by positivity)).trans_eq (by ring:_=8*c*√T*log (2*T)*(|y|+1)^2);exact ((mL M (e0 _)).trans_eq (by ring)).trans<|(mL (c:=8*c*√T*log (2*T)) (y8 y) (by positivity)).trans_eq (by ring)
  have l:Integrable (λy:R=>F (I*y)) volume:=iV (g8.const_mul _) (m.continuous.comp (cM I continuous_ofReal)) p
  have D:∫ y:R,F (2+I*y)=∫ y:R,F (I*y):=sub_eq_zero.mp<|tendsto_nhds_unique ((t0 j).sub (t0 l))<|by
   rw[tendsto_zero_iff_norm_tendsto_zero];let K:=23040*E;refine squeeze_zero' (eF λ_=>n0 _) (Filter.eventually_atTop.mpr ⟨⌈|u|⌉₊+2,λk r=>?_⟩) (tendsto_const_div_atTop_nhds_zero_nat (4*K));have h:=rB (a:=0) (b:=2) (Y:=k) (B:=K/k) z2 (nN k) m.differentiableOn λs J x e=>by rw[uIoc_of_le z2] at e;have h3:|u|+2<=k:=(by have d:=le_ceil |u|;have X:((⌈|u|⌉₊:R)+2)<=k:=(by exact_mod_cast r);linarith);have v:2<=|s+u|:=(by have:=abs_sub_abs_le_abs_sub s (-u);simp[J] at this;linarith);have d:(|s+u|+1)^2<=9*(k:R)^2:=(by have:|s+u|+1<=3*k:=(by linarith[abs_add_le s u]);nlinarith only[this,a0 (s+u),nN k]);have X:(k:R)^2*exp (-(1/4)*(k:R)^2)<=128/k:=(by have he:exp (-(1/8)*(k:R)^2)*k<=8:=(by rw[mul_comm,<-le_div_iff₀ (exp_pos _),div_eq_mul_inv,<-exp_neg,<-neg_mul,neg_neg];nlinarith only[add_one_le_exp ((1/8:R)*(k:R)^2),show (1:R)<=k by linarith[a0 u],q0 (k:R)]);exact ((mR (by nlinarith only[a0 (k:R),nN k,aN (nN k)]:(k:R)^2<=(|(k:R)|+1)^2) (e0 _)).trans (y8 k)).trans<|by rw[le_div_iff₀ (by linarith[a0 u]),mul_assoc];linarith[he]);dsimp[F];rw[aI,nM,wN];have P:exp (x^2/4-s^2/4+x*log N)<=E*exp (-(1/4)*(k:R)^2):=(by dsimp[E];rw[<-exp_add,show s^2=(k:R)^2 by rw[<-sq_abs s,J]];exact eL (by nlinarith only[e.1,e.2,l0 i]));exact ((mul_le_mul P ((zS e.1 e.2 v).trans (mL d (by norm_num))) (n0 _) (by positivity)).trans_eq (by ring:_=180*E*((k:R)^2*exp (-(1/4)*(k:R)^2)))).trans<|(mL X (by dsimp[E];positivity)).trans_eq (by dsimp[K];ring)
   simpa only[ofReal_ofNat,Complex.ofReal_zero,zero_add] using h.trans_eq (by ring:2*((2:R)-0)*(K/k)=(4*K)/k)
  have V:‖∫ y:R,F (I*y)‖<=768*c*√T*log (2*T):=
   (norm_integral_le_integral_norm _).trans<|(integral_mono l.norm (g8.const_mul _) p).trans<|by rw[integral_const_mul,gI];nlinarith only[s8,show 0<=c*√T*log (2*T) by positivity]
  have d:=oP (u:=u) i (G.trans (by rw[pI,<-D,<-MeasureTheory.integral_add (iP N u) j];exact integral_congr_ae (eF λy=>by dsimp[F];rw[zN (cR (by simp)),show (2:C)+I*y+I*u-1=1+I*↑(y+u) by push_cast;ring];ring))) V;dsimp[o];nlinarith only[d,(by nlinarith only[one_le_sqrt.mpr (by linarith:(1:R)<=T),g]:1<=√T*log (2*T)),q]
 simpa only[div_one,mul_assoc] using hK (λ_=>zero_le_one) f i (by dsimp[o,c];positivity) (m0 (sqrt_nonneg T) (l0 (by linarith:(1:R)<=2*T)))
  (λn O=>⟨zero_lt_one,by exact_mod_cast (mI (hS O)).1,by exact_mod_cast (mI (hS O)).2⟩) hws hTset r a
theorem halasz_primes : ∃ c > 0, c ≤ 1 / 8 ∧ ∃ C > 0, ∀ (a : ℕ → ℂ) {P T : ℝ} (hP : 2 ≤ P) (hT : 2 ≤ T) {S_p : Finset ℕ} (hSp : ∀ p ∈ S_p, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) {Tset : Finset ℝ} (hws : WellSpaced Tset) (hTset : ∀ t ∈ Tset, |t| ≤ T), ∑ t ∈ Tset, ‖dirPoly a S_p (Complex.I * (t : ℂ))‖ ^ 2 ≤ C * (P + (Tset.card : ℝ) * (P * (Real.log (P + T + 12)) ^ (0.87 : ℝ) * Real.exp (-c * Real.log P * (Real.log (P + T + 12)) ^ (-(0.86 : ℝ))) + 1)) * ∑ p ∈ S_p, ‖a p‖ ^ 2 / Real.log (p : ℝ) := by
 obtain⟨k,D,k9,g,f,j2,h7⟩:=riemannZeta_logDeriv_sub_pole_vk_bound;let c:=k/2;let W:=192*g+2;let d:R:=-(0.86:R);have m:d<=0:=by dsimp[d];norm_num
 refine⟨c,by positivity,by dsimp[c];linarith,400+2*W,by dsimp[W];positivity,λa P T hP hT S_p hSp Tset hws hTset=>?_⟩
 let L:=log (P+T+12);let q:=P*L^(0.87:R)*exp (-c*log P*L^d);let E:=q+1;have j7:1<=L:=l1 (by linarith);have U:0<P:=by linarith
 have hk:∀u:R,|u|<=2*T->‖cs vonMangoldt P u‖<=20*P*exp (-(u^2)/4)+W*E:=λu hu=>by
  let Z (s:C):=deriv zetaG s/zetaG s;let G (z:C):=cw P z*Z (z+I*u);let e (x:R):=log (|x|+12)^d;have S:∀x,0<=k*e x:=λx=>m0 D.le (rpow_nonneg (l0 (by linarith[a0 x])) _)
  have k4:=gT (w:=⇑vonMangoldt) (λ_=>vonMangoldt_nonneg) sV U u (L:=λs=>-deriv riemannZeta s/riemannZeta s) λy=>by have h8:1<((2:C)+I*y+I*u).re:=(by simp);rw[<-ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h8];unfold LSeries;rw[(LSeriesSummable_vonMangoldt h8).tsum_eq_zero_add,LSeries.term_zero,zero_add];exact tsum_congr λn=>by simp
  have h6:∀x y:R,1-k*e (y+u)<=x->x<=2->‖Z (x+I*↑(y+u))‖<=g*((|y|+1)*(2*T+12)):=λx y M A=>
   (h7 x (y+u) M A).trans (mL (((r1 (l1 (by linarith[a0 (y+u)])) (by norm_num)).trans (lL (by linarith[a0 (y+u)]))).trans (by nlinarith only[abs_add_le y u,hu,hT,a0 y])) f.le)
  have o:Integrable (λy:R=>G (2+I*y)) volume:=by
   have j:=(cL 2).add (continuous_const (y:=I*u))
   exact iV (g8.const_mul (16*exp (1+2*log P)*g*(2*T+12)))
    (((wD P).continuous.comp (cL 2)).mul ((gD.deriv.continuous.comp j).div (gD.continuous.comp j) λ_=>zetaG_ne_zero_of_one_le_re (by simp))) λy=>by
    dsimp[G,Z];rw[a2,nM,w2];have J:=h6 2 y (by linarith[S (y+u)]) le_rfl;rw[ofReal_ofNat] at J;exact ((mL (J.trans (mL (mR (by nlinarith only[a0 y]:|y|+1<=(|y|+1)^2) (by linarith)) f.le)) (by positivity)).trans_eq (by ring)).trans<|(mL (c:=exp (1+2*log P)*g*(2*T+12)) (y8 y) (by positivity)).trans_eq (by ring)
  let Y:=6*√(log P+log T+10);have O:=log_pos (by linarith:1<P);have h9:=log_pos (by linarith:1<T);have j0:0<Y:=(by positivity);have j1:Y^2=36*(log P+log T+10):=(by dsimp[Y];rw[mul_pow,sq_sqrt (by linarith)];ring);let l:=log (Y+2*T+12);have V:l<=2*L:=(log_le_log (by linarith) (by nlinarith only[hP,hT,(show Y<=6*(P+T+10) by have:√(log P+log T+10)<=P+T+10:=(sqrt_le_left (by linarith)).mpr (by nlinarith only[hP,hT,lL U,lL (by linarith:0<T)]);dsimp[Y];linarith)]:Y+2*T+12<=(P+T+12)^(2:ℕ))).trans (by rw[log_pow];push_cast;rfl);have k1:1<=l:=l1 (by linarith);let s:=1-k*l^d;have k5:s<=1:=(by dsimp[s];linarith[show 0<=k*l^d by positivity]);have h4:0<=s:=(by dsimp[s];nlinarith only[D,k9,rpow_le_one_of_one_le_of_nonpos k1 m,rpow_nonneg (by linarith:(0:R)<=l) d]);let p:=∫ y in (-Y)..Y,G (2+I*y);let r:=∫ y in (-Y)..Y,G (s+I*y);let v:=∫ y in (Set.Ioc (-Y) Y)ᶜ,G (2+I*y);have Q:∀x y:R,0<=x->x<=2->Y<=|y|->1-k*e (y+u)<=x->‖G (x+I*y)‖<=32*g*exp (-(1/16)*y^2):=λx y k3 A j5 M=>by have k2:Y^2<=y^2:=(by rw[<-sq_abs y];gcongr);dsimp[G,Z];rw[aI,nM,wN];let r':=x^2/4-y^2/4+x*log P;have i:_<=32*g*exp (r'+(1/16:R)*y^2+log T):=(mL ((h6 x y M A).trans (mL (mul_le_mul (by nlinarith only[add_one_le_exp ((1/16:R)*y^2),q0 (|y|-2),sq_abs y]:|y|+1<=4*exp ((1/16:R)*y^2)) (by rw[exp_log (by linarith)];linarith:2*T+12<=8*exp (log T)) (by linarith) (by positivity)) f.le)) (e0 r')).trans_eq (by simp only[exp_add];ring);exact i.trans (mL (eL (by dsimp[r'];nlinarith only[k3,A,O,h9,j1,k2])) (by positivity))
  have j6:‖v‖<=256*g:=by
   have hd:=(iG (by norm_num:(0:R)<1/16)).const_mul (32*g)
   exact ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on o.norm.integrableOn hd.integrableOn measurableSet_Ioc.compl λy K=>by
    have J:=Q 2 y z2 le_rfl (by by_contra h;have:=abs_lt.mp (not_le.mp h);exact K ⟨this.1,this.2.le⟩) (by linarith[S (y+u)]);rwa[ofReal_ofNat] at J)).trans<|
    (setIntegral_le_integral hd (eF λ_=>by positivity)).trans<|by rw[integral_const_mul,gI];have:√(16*π)<=8:=(sqrt_le_left (by norm_num)).mpr (by linarith[pi_lt_four]);nlinarith only[this,f]
  have N:∀y:R,|y|<=Y->1-k*e (y+u)<=s:=λy K=>by have k6:=rpow_le_rpow_of_nonpos (log_pos (by linarith[a0 (y+u)])) (log_le_log (by linarith[a0 (y+u)]) (by linarith[abs_add_le y u]:|y+u|+12<=Y+2*T+12)) m;dsimp[s,e];nlinarith only[k6,D]
  have h5:DifferentiableOn C G (uIcc s 2 ×ℂ uIcc (-Y) Y):=λz X=>by rw[uIcc_of_le (by linarith),uIcc_of_le (by linarith)] at X;have k7:zetaG (z+I*u)≠0:=(by rw[show z+I*u=(z.re:C)+I*↑(z.im+u) by apply Complex.ext<;>simp];have i:=N z.im (abs_le.mpr X.2);have he:=S (z.im+u);dsimp[s,e,d] at i X he;exact j2 z.re (z.im+u) (by nlinarith only[X.1.1,i,he]));exact ((wD P z).mul (((gD.deriv _).comp z (differentiableAt_id.add_const _)).div ((gD _).comp z (differentiableAt_id.add_const _)) k7)).differentiableWithinAt
  have j3:‖r‖<=24*g*q:=by
   have J:c*L^d<=k*l^d:=by have i:(1/2:R)*L^d<=l^d:=(mR ((le_of_eq (by norm_num:(1/2:R)=(2:R)^(-(1:R)))).trans (rpow_le_rpow_of_exponent_le one_le_two (by dsimp[d];norm_num:-(1:R)<=d))) (by positivity)).trans (by simpa[mul_rpow z2 (by linarith:(0:R)<=L)] using rpow_le_rpow_of_nonpos (by linarith:0< l) V m);dsimp[c];nlinarith only[i,D]
   have hb:=integral_mono_on (by linarith:-Y<=Y) ((h5.continuousOn.comp (cL s).continuousOn λt j=>by rw[uIcc_of_le (by linarith),uIcc_of_le (by linarith)];exact⟨⟨by simp,by simp;linarith⟩,⟨by simp[j.1],by simp[j.2]⟩⟩).norm.intervalIntegrable_of_Icc (by linarith)) (iI (cM (2*exp 1*g*q) (continuous_exp.comp (cM (-(1/4:R)) (continuous_pow 2))))) λy K=>by
    dsimp[G,Z];rw[aI,nM,wN]
    have k0:log (|y+u|+12)^(0.87:R)<=2*L^(0.87:R):=
     (rpow_le_rpow (l0 (by linarith[a0 (y+u)])) ((log_le_log (by linarith[a0 (y+u)]) (by linarith[abs_add_le y u,abs_le.mpr K]:|y+u|+12<=Y+2*T+12)).trans V) (by norm_num)).trans<|by
      rw[mul_rpow z2 (by linarith)];exact mR (r1 one_le_two (by norm_num)) (by positivity)
    have h2':=mR J O.le;rw[mul_right_comm c] at h2';have k8:_<=exp 1*P*exp (-c*log P*L^d)*exp (-(1/4)*y^2):=(eL (by have hA:s^2/4<=1:=(by nlinarith only[h4,k5]);have hB:s*log P<=log P+-c*log P*L^d:=(by dsimp[s];linarith);exact (le_of_eq (by ring)).trans ((add_le_add_right (add_le_add hA hB) (-(1/4)*y^2)).trans_eq (by ring))):exp (s^2/4-y^2/4+s*log P)<=exp (1+log P+-c*log P*L^d+-(1/4)*y^2)).trans_eq (by simp only[exp_add,exp_log U]);exact (mul_le_mul k8 ((h7 s (y+u) (N y (abs_le.mpr K)) (by linarith)).trans (mL k0 f.le)) (n0 _) (by positivity)).trans_eq (by dsimp[q];ring)
   rw[iC] at hb;exact ((intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (hb.trans<|mL ((show ∫ y in (-Y)..Y,exp (-(1/4)*y^2)<=√(4*π) by rw[integral_of_le (by linarith)];exact (setIntegral_le_integral g4 (eF λ_=>e0 _)).trans_eq (gI 4)).trans s4) (by dsimp[q];positivity))).trans<|by nlinarith only[exp_one_lt_d9,show 0<=g*q by dsimp[q];positivity]
  have h0:‖-∫ y:R,G (2+I*y)‖<=24*g*q+384*g:=by
   have h3:=rB (a:=s) (b:=2) (Y:=Y) (B:=32*g) (by linarith) j0.le h5 λt j x hx=>by rw[uIoc_of_le (by linarith)] at hx;have i:=Q x t (by linarith[hx.1]) hx.2 j.ge ((N t j.le).trans hx.1.le);nlinarith only[i,exp_le_one_iff.mpr (by nlinarith only[q0 t]:-(1/16:R)*t^2<=0),f]
   simp only[ofReal_ofNat] at h3;have j4:‖p-r‖<=128*g:=(by nlinarith only[h3,h4,f]);rw[norm_neg,(integral_add_compl measurableSet_Ioc o).symm,<-integral_of_le (by linarith:-Y<=Y)];change ‖p+v‖<=_;rw[show p+v=r+(p-r)+v by ring];linarith[norm_add_le (r+(p-r)) v,norm_add_le r (p-r)]
  have i:=oP (u:=u) (by linarith:1<=P) (k4.trans (by rw[pI,<-sub_eq_add_neg,<-MeasureTheory.integral_sub (iP P u) o];exact integral_congr_ae (eF λy=>by have hr:=zeta_logDeriv_add_pole_eq (s:=2+I*y+I*u) (cR (by simp)) (riemannZeta_ne_zero_of_one_le_re (by simp));rw[show (2:C)+I*y+I*u-1=1+I*↑(y+u) by push_cast;ring] at hr;dsimp[G,Z];linear_combination -(cw P (2+I*y))*hr))) h0;dsimp[W,E];nlinarith only[i,show 0<=q by dsimp[q];positivity,f]
 simpa only[show ∑ p∈S_p,‖a p‖^2/vonMangoldt p=∑ p∈S_p,‖a p‖^2/log p from sC λp F=>by rw[vonMangoldt_apply_prime (hSp p F).1]] using
  hK (w:=⇑vonMangoldt) (λ_=>vonMangoldt_nonneg) sV (by linarith) (by dsimp[W];positivity) (by have:=l0 (by linarith:(1:R)<=P+T+12);dsimp[E,q];positivity)
   (λp F=>⟨by rw[vonMangoldt_apply_prime (hSp p F).1];exact log_pos (by exact_mod_cast (hSp p F).1.one_lt),(hSp p F).2.1,(hSp p F).2.2⟩) hws hTset hk a
end EDP.M04
end
section
namespace EDP.M04b
open Finset MeasureTheory FourierTransform Real
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
open _root_.Nat hiding log mul_sub_one add_le_add div_pos
open Set (Ici)
open Complex hiding exp log log_exp
open scoped Real ComplexInnerProductSpace
noncomputable section
namespace H_
abbrev R:=ℝ
abbrev K:=ℂ
abbrev M0:=ℕ→*₀ K
abbrev V:=ArithmeticFunction.vonMangoldt
abbrev U:=Complex.exp
abbrev J (n:ℕ):=Icc 1 n
abbrev Z (s z:R):K:=(s:K)+I*((2*π*z:R):K)
abbrev A (n:ℕ)(s z:R):K:=(n:K)^(-Z s z)
abbrev Ds (h:M0)(M:ℕ)(s y:R):K:=∑ r∈J M,h r*(r:K)^(-((s:K)+I*y))
abbrev q_ (s z:R):R:=s^2+(2*π*z)^2
abbrev r2 (x:R)(n:ℕ):R:=max 0 (x-n)^2
abbrev W (s z:R):K:=2/(Z s z*(Z s z+1)*(Z s z+2))
abbrev Ex (x s z:R):K:=(x^2:K)*(x:K)^Z s z*W s z
abbrev E_ (a:R)(c:K)(u v:R):K:=c*(Ici u).indicator (λt=>(exp (-a*t):K)) v
abbrev R2 (h:M0)(w:ℕ->R)(M:ℕ)(x:R):K:=∑ d∈J M,((w d:K)*(V d:K))*∑ k∈J M,∑ r∈J M,(V k:K)*1*(h (d*(k*r))*(r2 x (d*(k*r)):K))
abbrev u2 (y h:R)(n:ℕ):R:=(r2 (y+2*h) n-2*r2 (y+h) n+r2 y n)/(2*h^2)
abbrev It:=@Integrable
abbrev mL:=@mul_le_mul_of_nonneg_left
abbrev mR:=@mul_le_mul_of_nonneg_right
abbrev sL:=@Finset.sum_le_sum
abbrev N:=@norm_mul
abbrev nS:=@norm_sum_le
abbrev nB:=@norm_sub_le
abbrev n0:=@norm_nonneg
abbrev v0:=@ArithmeticFunction.vonMangoldt_nonneg
abbrev vs:=@ArithmeticFunction.vonMangoldt_sum
abbrev iF:=@integrable_finsetSum
abbrev iS:=@integral_finsetSum
abbrev iC:=@integral_congr_ae
abbrev iM:=@integral_const_mul
abbrev ao:=@ae_of_all
abbrev lL:=@log_le_log
abbrev eA:=@Complex.exp_add
abbrev eR:=@Real.exp_add
abbrev eP:=@exp_pos
abbrev eE:=@exp_le_exp
abbrev eL:=@Real.exp_log
abbrev mI:=@mem_Icc
abbrev mF:=@mem_filter
abbrev mM:=@Set.indicator_of_mem
abbrev sM:=@Set.mem_Ici
abbrev nP:=@norm_natCast_cpow_of_pos
abbrev nD:=@norm_div
abbrev sA:=@sum_add_distrib
abbrev sD:=@sum_sub_distrib
abbrev dL:=@div_le_iff₀
abbrev aL:=@add_le_add
abbrev mS:=@mul_sum
abbrev mA:=@mul_assoc
abbrev cF:=continuous_fourierChar
abbrev nR:=@Real.norm_of_nonneg
abbrev fN:=@if_neg
abbrev fP:=@if_pos
abbrev dI:=@div_eq_mul_inv
abbrev dv:=@div_nonneg
abbrev mSi {a:R}:=measurableSet_Ici (a:=a)
abbrev lR:=@le_rfl
abbrev aN:=@abs_of_nonneg
abbrev sI:=@sum_Icc_succ_top
abbrev mD:=@mul_one_div
abbrev fV:=@fourierIntegral_convergent_iff
abbrev iI:=@integral_Ici_eq_integral_Ioi
abbrev m2:=@memLp_two_iff_integrable_sq_norm
abbrev iK:=@integrable_indicator_iff
abbrev iO:=@integrableOn_exp_mul_Ioi
abbrev mO:=@mul_one
section
variable {m n k M P X Y:ℕ}{a b c r s t T u x y d z:R}{g h:M0}
lemma O {q:Prop}(h:q:=by omega):q:=h
lemma C {q:Prop}(h:q:=by linarith):q:=h
lemma Q {q:Prop}(h:q:=by positivity):q:=h
lemma n_ {q:Prop}(h:q:=by norm_num):q:=h
lemma r_ {q:Prop}(h:q:=by ring):q:=h
lemma nl {q:Prop}(h:q:=by nlinarith):q:=h
lemma sp {q:Prop}(h:q:=by simp):q:=h
lemma F (h:k∈Icc m n):m<=k∧k<=n:=mI.1 h
lemma B {α β:Type*}[AddCommMonoid β]{S:Finset α}{f g:α->β}(h:∀x∈S,f x=g x):∑ x∈S,f x=∑ x∈S,g x:=sum_congr rfl h
lemma mc (h:m<=n:=by omega):(m:R)<=n:=cast_le.2 h
lemma H (h:1<=n:=by omega):(0:R)<n:=cast_pos.2 h
lemma nn (n:ℕ):(0:R)<=n:=cast_nonneg n
lemma nz (h:r≠0):(r:K)≠0:=ofReal_ne_zero.2 h
lemma nC (h:0<=r):‖(r:K)‖=r:=by rw[norm_real,nR h]
lemma ck (n:ℕ):(n:K)=((n:R):K):=by push_cast;rfl
lemma dm (a b:ℕ)(z:K):((a*b:ℕ):K)^z=(a:K)^z*(b:K)^z:=by rw[ck,cast_mul,ofReal_mul,mul_cpow_ofReal_nonneg (nn a) (nn b),<-ck,<-ck]
lemma b2 (ha:a<=1)(hb0:0<=b)(hb:b<=c):a*b<=c:=nl
lemma ce_ (hn:1<=n)(s y:R):(n:K)^(-((s:K)+I*y))=U (-((s:K)+I*y)*(log n:K)):=by rw[ck,cpow_def_of_ne_zero (nz (H hn).ne'),<-ofReal_log (H hn).le,mul_comm]
lemma s2 (s z:R):‖Z s z‖^2=q_ s z:=by rw[<-normSq_eq_norm_sq,normSq_apply];simp[Z,q_];ring
lemma s0 (hs:0<s) z:Z s z≠0:=λh=>by have:=congrArg Complex.re h;simp[Z] at this;linarith
lemma s_ (s z a:R):Z (s+a) z=Z s z+a:=by dsimp[Z];push_cast;ring
lemma e2_:exp 2<=9:=by rw[(n_:(2:R)=1+1),eR];nlinarith[exp_one_lt_d9,eP 1]
lemma L2 (h:100<=n):2<=log n:=by rw[<-log_exp 2];exact lL (eP 2) (e2_.trans (by norm_cast;omega))
lemma l2 (r:R)(h0:0<r:=by norm_num)(h6:r<=6:=by norm_num):log r<=2:=by rw[<-log_exp 2];exact lL h0 (by rw[(n_:(2:R)=1+1),eR];nlinarith[h6,exp_one_gt_d9])
lemma p6 (M:ℕ):∑ n∈J M,V n<=6*M:=by rw[show J M=Ioc 0 M by ext;simp;omega];have:=Chebyshev.psi_le_const_mul_self (nn M);simp only[Chebyshev.psi,floor_natCast] at this;nlinarith[this,l2 4,nn M]
lemma fC {f:R->K}(h:It f):Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous cF continuous_inner h
lemma n3 {a b c:K}{x:R}(p:‖a‖<=x)(q:‖b‖<=x)(r:‖c‖<=x):‖a-2*b+c‖<=4*x:=by rw[(r_:a-2*b+c=(a-b)+(c-b))];linarith[norm_add_le (a-b) (c-b),nB a b,nB c b]
def tw (g:M0)(t:R):M0 where
 toFun n:=if n=0 then 0 else g n*(n:K)^(-(I*t))
 map_zero':=sp
 map_one':=sp
 map_mul' a b:=by by_cases p:a=0;simp[p];by_cases q:b=0;simp[q];simp only[mul_ne_zero p q,p,q,↓reduceIte,map_mul];rw[dm];ring
lemma tw_ (h:n≠0):tw g t n=g n*(n:K)^(-(I*t)):=fN h
lemma t1 (hg:∀n,‖g n‖<=1)(t:R)(n:ℕ):‖tw g t n‖<=1:=by by_cases q:n=0;simp[q];rw[tw_ q,N,nP (pos_of_ne_zero q),(sp:(-(I*t)).re=0),rpow_zero,mO];exact hg n
lemma iq (h:0<s):It (λz=>1/q_ s z):=((integrable_inv_one_add_sq.comp_mul_left' (Q:2*π/s≠0)).const_mul (1/s^2)).congr (ao _ λz=>by dsimp[q_];field_simp[h.ne'])
lemma fe (h:0<a)(c:K)(u:R):It (E_ a c u)∧∀z,𝓕 (E_ a c u) z=c*U (-Z a z*u)/Z a z:=by
 refine ⟨((iK mSi).2 (ofRealCLM.integrable_comp ((iO (a:=-a) C u).congr_set_ae Ioi_ae_eq_Ici.symm))).const_mul c,λz=>?_⟩;rw[fourier_real_eq_integral_exp_smul];trans ∫ v,c*(Ici u).indicator (λt=>U (-Z a z*t)) v
 · exact iC (ao _ λv=>by dsimp[E_];by_cases q:v∈Ici u;rw[mM q,mM q,ofReal_exp,mul_left_comm,<-eA];congr 2;dsimp[Z];push_cast;ring;simp[q])
 rw[iM,integral_indicator mSi,iI,integral_exp_mul_complex_Ioi (by simp[Z];linarith),div_neg,neg_div,neg_neg];ring
lemma pd (M:ℕ)(c:ℕ->K)(hc:∀n∈J M,‖c n‖<=V n)(hs:1<s):let D z:=∑ n∈J M,c n*A n s z;It (λz=>‖D z/Z s z‖^2)∧∫ z,‖D z/Z s z‖^2<=18/(s-1):=by
 intro D;let h v:=∑ n∈J M,E_ s (c n) (log n) v;have o:0<s:=C;have E n:=fe o (c n) (log n);have i:=iF (J M) λn _=>(E n).1;have f z:𝓕 h z=D z/Z s z:=by dsimp[h];simp_rw[fourier_eq,smul_sum];rw[iS _ λn _=>(fV z).2 (E n).1,sum_div];exact B λn p=>by rw[<-fourier_eq,(E n).2];dsimp[A,Z];rw[ce_ (F p).1]
 have k:It (λz=>‖𝓕 h z‖^2):=((iq o).const_mul ((∑ n∈J M,‖c n‖*(n:R)^(-s))^2)).mono' ((fC i).norm.pow 2).aestronglyMeasurable (ao _ λz=>by rw[f z,nR (sq_nonneg _),nD,div_pow,mD,s2];gcongr;exact (nS _ _).trans (sL λn p=>by rw[N,A,nP (F p).1];simp[Z]));have g v:‖h v‖^2<=36*(Ici (0:R)).indicator (λt=>exp (-(2*(s-1))*t)) v:=by
  by_cases hv:0<=v
  · rw[mM (sM.2 hv)];have e:=(eP (-s*v)).le;set m:=floor (exp v)
    have h0:‖h v‖<=6*(exp v*exp (-s*v)):=(nS _ _).trans ((sL (g:=λn=>if n<=m then V n*exp (-s*v) else 0) λn p=>by
     dsimp[E_];by_cases l:log n<=v
     · rw[fP (le_floor ((eE.2 l).trans_eq' (eL (H (F p).1)))),mM (sM.2 l),N,nC e];exact mR (hc n p) e
     · rw[Set.indicator_of_notMem (mt sM.1 l),mul_zero,norm_zero];split_ifs;exact mul_nonneg v0 e;rfl).trans (by rw[<-sum_filter,<-sum_mul];exact (mR (sum_le_sum_of_subset_of_nonneg (t:=J m) (λn p=>mI.2 ⟨(F (mF.1 p).1).1,(mF.1 p).2⟩) λ_ _ _=>v0) e).trans (by nlinarith[p6 m,floor_le (eP v).le])))
    exact (pow_le_pow_left₀ (n0 _) h0 2).trans_eq (by rw[mul_pow,<-eR,<-Real.exp_nat_mul];congr 1;norm_num;congr 1;ring)
  · have z:h v=0:=sum_eq_zero λn p=>by simp[E_,not_le.2 ((not_le.1 hv).trans_le (log_nonneg (one_le_cast.2 (F p).1)))]
    simp[hv,z]
 have m:=((iK mSi).2 ((iO (a:=-(2*(s-1))) C 0).congr_set_ae Ioi_ae_eq_Ici.symm)).const_mul 36;have j:It (λv=>‖h v‖^2):=m.mono' (i.aestronglyMeasurable.norm.pow 2) (ao _ λv=>by rw[nR (sq_nonneg _)];exact g v);refine ⟨k.congr (ao _ λz=>by dsimp;rw[f z]),?_⟩;simp_rw[<-f]
 open SchwartzMap in
 have a:=(m2 i.aestronglyMeasurable).2 j;have b:=(m2 (fC i).aestronglyMeasurable).2 k;have J {f:R->K}(hf:MemLp f 2)(g:𝓢(R,K)):⟪hf.toLp f,g.toLp 2 _⟫=∫ x,⟪f x,g x⟫:=by rw[L2.inner_def];exact iC (by filter_upwards[hf.coeFn_toLp,g.coeFn_toLp 2 _] with x p q;rw[p,q])
 have u:𝓕 (a.toLp h)=b.toLp (𝓕 h):=ext_inner_right K λv=>DenseRange.induction_on (denseRange_toLpCLM (p:=2) (μ:=volume) ENNReal.ofNat_ne_top) v (isClosed_eq (by fun_prop) (by fun_prop)) λf=>by
  change ⟪𝓕 (a.toLp h),f.toLp 2 _⟫=⟪b.toLp (𝓕 h),f.toLp 2 _⟫;trans ⟪a.toLp h,(𝓕⁻ f:𝓢(R,K)).toLp 2 _⟫
  · symm;rw[<-Lp.inner_fourier_eq,toLp_fourier_eq,fourier_fourierInv_eq]
  · rw[J a,J b,fourierInv_coe];have s:=VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (L:=innerₗ R) (innerSL K) cF continuous_inner i (f.integrable (μ:=volume));rw[show -(innerₗ R).flip=-innerₗ R by ext;simp] at s;exact s.symm
 have q {f:R->K}(hf:MemLp f 2):‖hf.toLp f‖^2=∫ x,‖f x‖^2:=RCLike.ofReal_injective (K:=K) (by rw[<-integral_ofReal,RCLike.ofReal_pow,<-inner_self_eq_norm_sq_to_K,L2.inner_def];exact iC (by filter_upwards[hf.coeFn_toLp] with x p;rw[p,inner_self_eq_norm_sq_to_K,<-RCLike.ofReal_pow]));rw[<-q b,<-u,Lp.norm_fourier_eq,q a];exact (integral_mono j m g).trans (by rw[iM,integral_indicator mSi,iI,integral_exp_mul_Ioi C 0];simp;exact le_of_eq r_)
lemma Kb (hs:1<s)(z:R):‖W s z‖<=1/q_ s z∧∀{T:R},0<T->T < |2*π*z|->‖W s z‖<=(2/T)/q_ s z:=by
 set w:=Z s z;have q:0<q_ s z:=by dsimp[q_];positivity
 have l:‖w‖<=‖w+1‖:=by rw[<-sq_le_sq₀ (n0 _) (n0 _),show w+1=Z (s+1) z by simp[w,s_],s2,s2];dsimp[q_];nlinarith
 have b {a:R}(ha:0<a)(h2:a<=‖w+2‖):‖W s z‖<=(2/a)/q_ s z:=by simp only[W,nD,N,Complex.norm_ofNat];exact (div_le_div_of_nonneg_left zero_le_two (mul_pos q ha) (mul_le_mul (by rw[<-s2,sq];exact mL l (n0 w)) h2 ha.le Q)).trans_eq (by rw[div_div,mul_comm a])
 exact ⟨(b two_pos (by have:=re_le_norm (w+2);simp[w] at this;linarith)).trans_eq n_,λhT hz=>b hT (by rw[show |2*π*z|=|(w+2).im| by simp[w]] at hz;linarith[abs_im_le_norm (w+2)])⟩
lemma rz (hs:1<s)(hx:0<x)(hn:1<=n):It (λz=>Ex x s z*A n s z)∧(r2 x n:K)=∫ z,Ex x s z*A n s z:=by
 let f:=(E_ s 1 0+E_ (s+1) (-2) 0)+E_ (s+2) 1 0;have o:0<s:=C;have e0:=fe o 1 0;have e1:=fe (C:0<s+1) (-2) 0;have e2:=fe (C:0<s+2) 1 0;have i:=(e0.1.add e1.1).add e2.1;have e v:f v=if 0<=v then ((exp (-s*v)*(1-exp (-v))^2:R):K) else 0:=by
  dsimp[f,E_];by_cases h:0<=v;have q:=sM.2 h;rw[fP h,mM q,mM q,mM q,(r_:-(s+1)*v=-s*v+-v),(r_:-(s+2)*v=-s*v+-v+-v),eR,eR,eR];push_cast;ring;simp[h]
 have F z:𝓕 f z=W s z:=by
  have j {a b:R->K}(p:It a volume)(q:It b volume):𝓕 (a+b) z=𝓕 a z+𝓕 b z:=congrFun (VectorFourier.fourierIntegral_add (L:=innerₗ R) cF continuous_inner p q) z;dsimp[f];rw[j (e0.1.add e1.1) e2.1,j e0.1 e1.1,e0.2,e1.2,e2.2];dsimp[U];have h0:=s0 o z;have h1:Z s z+1≠0:=(by simpa[s_] using s0 (C:0<s+1) z);have h2:Z s z+2≠0:=(by simpa[s_] using s0 (C:0<s+2) z);simp only[mul_zero,Complex.exp_zero,mO,s_,ofReal_one,ofReal_ofNat,W];field_simp;ring
 have k:It (𝓕 f):=(iq o).mono' (fC i).aestronglyMeasurable (ao _ λz=>by rw[F z];exact (Kb hs z).1);set u:=log x-log n;have v:=congrFun ((show Continuous f by rw[funext e];exact Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id λv hv=>by rw[<-hv];simp).fourierInv_fourier_eq i k) u;rw[fourierInv_eq] at v;have p:=H hn;set c:=(x:K)^2*U ((s*u:R):K);have l:c*f u=(r2 x n:K):=by
  rw[e u];dsimp[c,U];rw[<-ofReal_pow,<-ofReal_exp,<-ofReal_mul];dsimp[r2];by_cases h:(n:R)<=x
  · rw[fP (sub_nonneg.2 (lL p h)),max_eq_right (sub_nonneg.2 h),<-ofReal_mul];congr 1;rw[<-mA,mA (x^2),<-eR,neg_mul,add_neg_cancel,Real.exp_zero,mO];dsimp[u];rw[neg_sub,Real.exp_sub,eL p,eL hx];field_simp[hx.ne']
  · rw[fN (not_le.2 (sub_neg.2 (log_lt_log hx (not_le.1 h)))),mul_zero,max_eq_left C,zero_pow two_ne_zero,ofReal_zero]
 have t z:c*(𝐞 (inner R z u)•𝓕 f z)=Ex x s z*A n s z:=by
  dsimp[Ex];rw[Circle.smul_def,smul_eq_mul,fourierChar_apply,F z,A,ce_ hn,cpow_def_of_ne_zero (nz hx.ne'),<-ofReal_log hx.le];simp only[c,starRingEnd_apply,star_trivial];rw[mA _ (U _),mul_left_comm (U _) (U _),<-mA (U _),<-eA,mul_right_comm _ (W s z),mA ((x:K)^2),<-eA,<-mA ((x:K)^2)];congr 3;dsimp[u,Z];push_cast;ring
 refine ⟨((((fV (-u)).2 k).congr (ao _ λz=>sp)).const_mul c).congr (ao _ t),?_⟩;rw[<-l,<-congrArg (c*·) v,<-iM];exact iC (ao _ t)
lemma Wb {U_ W_:R}(hh:∀n,‖h n‖<=1)(w:ℕ->R)(hw:∀d∈J M,0<=w d∧w d<=1)(hs:1<s)(hT:0<T)(hx:0<x)(p:∀y,|y|<=T->‖Ds h M s y‖<=U_)(q:∀y,‖Ds h M s y‖<=W_):‖R2 h w M x‖<=x^2*x^s*(U_+2*W_/T)*(18/(s-1)):=by
 let S:=J M;let f z:=Ds h M s (2*π*z);let L z:=∑ k∈S,h k*(V k:K)*A k s z;let G z:=∑ d∈S,h d*(w d:K)*(V d:K)*A d s z;let a d k r:=((w d:K)*(V d:K))*(V k:K)*h (d*(k*r));have e {d k r}(x:d∈S)(y:k∈S)(z:r∈S):=rz hs hx (Nat.mul_pos (F x).1 (Nat.mul_pos (F y).1 (F z).1));have b {d}(x:d∈S){k}(y:k∈S){r}(z:r∈S):=(e x y z).1.const_mul (a d k r);have E z:Ex x s z*f z*L z*G z=∑ d∈S,∑ k∈S,∑ r∈S,a d k r*(Ex x s z*A (d*(k*r)) s z):=by dsimp[f,Ds,L,G,a];simp only[mS,sum_mul];exact B λd _=>B λk _=>B λr _=>by simp only[A,map_mul];rw[dm,dm];ring
 have i {d}(x:d∈S){k}(y:k∈S):=iF S λr z=>b x y z;have j {d}(x:d∈S):=iF S λk y=>i x y;have ⟨i1,v1⟩:=pd M (λk=>h k*(V k:K)) (λk _=>by rw[N,nC v0];exact b2 (hh k) v0 lR) hs;have ⟨i2,v2⟩:=pd M (λd=>h d*(w d:K)*(V d:K)) (λd x=>by rw[N,N,nC (hw d x).1,nC v0];exact b2 (b2 (hh d) (hw d x).1 (hw d x).2) v0 lR) hs;have u:=(n0 _).trans (p 0 (by simp[hT.le]));have v:=(n0 _).trans (q 0);set B_:=U_+2*W_/T;rw[show R2 h w M x=∫ z,Ex x s z*f z*L z*G z by rw[funext E,iS _ @j];exact B λd x=>by rw[iS _ (@i d x),mS];exact B λk y=>by rw[iS _ (@b d x k y),mS];exact B λr z=>by dsimp[a];rw[iM,<-(e x y z).2];ring];refine (norm_integral_le_integral_norm _).trans ((integral_mono (((iF _ @j).norm).congr (ao _ λz=>by dsimp;rw[<-E z])) (((i1.add i2).div_const 2).const_mul (x^2*x^s*B_)) λz=>?_).trans (by rw[iM,integral_div];dsimp only[Pi.add_apply];rw[integral_add i1 i2];exact mL C (by dsimp[B_];positivity)));have o:0<q_ s z:=by dsimp[q_];positivity
 have k:‖f z‖*‖W s z‖<=B_/q_ s z:=by by_cases y:|2*π*z|<=T;exact (mul_le_mul (p _ y) (Kb hs z).1 (n0 _) u).trans (by rw[mD];gcongr;dsimp[B_];linarith[dv (mul_nonneg zero_le_two v) hT.le]);exact (mul_le_mul (q _) ((Kb hs z).2 hT (not_le.1 y)) (n0 _) v).trans (by rw[mul_div_assoc'];gcongr;dsimp[B_];linarith[(r_:W_*(2/T)=2*W_/T)])
 have m:‖L z‖*‖G z‖<=(‖L z/Z s z‖^2+‖G z/Z s z‖^2)/2*q_ s z:=by rw[nD,nD,div_pow,div_pow,s2,<-add_div];field_simp[o.ne'];nlinarith[sq_nonneg (‖L z‖-‖G z‖)]
 dsimp only[Pi.add_apply,Ex];rw[N,N,N,N,N,norm_pow,nC hx.le,norm_cpow_eq_rpow_re_of_pos hx,show (Z s z).re=s by simp[Z]];exact ((mL (mul_le_mul k m Q Q) (Q:0<=x^2*x^s)).trans_eq' r_).trans_eq (by field_simp[o.ne'];ring)
lemma cv {β:Type*}[CommRing β](h:M<=P)(a b f:ℕ->β)(hf:∀n,M<n->f n=0):∑ d∈J P,∑ m∈J P,a d*b m*f (d*m)=∑ n∈J M,f n*∑ d∈n.divisors,a d*b (n/d):=by
 trans ∑ n∈J M,∑ d∈J P,∑ m∈J P,if d*m=n then a d*b m*f n else 0
 · symm;rw[sum_comm];exact B λd hd=>by rw[sum_comm];exact B λm hm=>by rw[sum_ite_eq];split_ifs with q;rfl;rw[hf _ (by have:=Nat.mul_pos (F hd).1 (F hm).1;simp only[mI] at q;omega),mul_zero]
 refine B λn hn=>by
  have ⟨n1,n2⟩:=F hn;rw[mS];trans ∑ d∈J P,if d∣n then f n*(a d*b (n/d)) else 0
  · exact B λd hd=>by by_cases q:d∣n;rw[fP q];simp_rw[show ∀m,d*m=n↔n/d=m from λm=>⟨λe=>e ▸ Nat.mul_div_cancel_left m (F hd).1,λe=>e ▸ Nat.mul_div_cancel' q⟩];rw[sum_ite_eq,fP (mI.2 ⟨Nat.div_pos (le_of_dvd n1 q) (F hd).1,(div_le_self n d).trans (n2.trans h)⟩)];ring;rw[fN q];exact sum_eq_zero λm _=>fN λe=>q ⟨m,e.symm⟩
  · rw[<-sum_filter];congr 1;ext d;simp only[mF,mI,mem_divisors];exact ⟨λ⟨_,q⟩=>⟨q,ne_of_gt n1⟩,λ⟨q,_⟩=>⟨⟨pos_of_dvd_of_pos q n1,(le_of_dvd n1 q).trans (n2.trans h)⟩,q⟩⟩
lemma uP (hh:0<a)(n:ℕ):(0<=u2 y a n∧u2 y a n<=1)∧((n:R)<=y->u2 y a n=1)∧(y+2*a<=(n:R)->u2 y a n=0):=by
 have h2:0<2*a^2:=Q;dsimp[u2,r2];simp only[max_def];split_ifs<;>exact ⟨⟨dv nl h2.le,(div_le_one h2).2 nl⟩,λ_=>(div_eq_one_iff_eq h2.ne').2 nl,λ_=>div_eq_zero_iff.2 (Or.inl nl)⟩
lemma ab_ (hX:1<=X)(hY:X<=Y){M:R}(f:ℕ->K)(hf:∀m∈Icc X Y,‖∑ n∈Icc X m,f n‖<=M):‖∑ n∈Icc X Y,f n*(n:K)⁻¹‖<=M/X:=by
 let S k:=∑ n∈Icc X k,f n;let T k:=∑ n∈Icc X k,f n*(n:K)⁻¹;have h k (a:X<=k)(b:k<=Y):‖T k-S k*(k:K)⁻¹‖<=M*((X:R)⁻¹-(k:R)⁻¹):=by
  induction k,a using le_induction with
  | base => simp[S,T]
  | succ m p i =>
   set w:=(m:R)⁻¹-((m+1:ℕ):R)⁻¹;have d:0<=w:=sub_nonneg.2 (inv_anti₀ H (mc (le_succ m)));rw[show T (m+1)-S (m+1)*((m+1:ℕ):K)⁻¹=(T m-S m*(m:K)⁻¹)+S m*(w:K) by dsimp[S,T,w];rw[sI O,sI O];push_cast;ring];have a:‖S m*(w:K)‖<=M*w:=by rw[N,nC d];exact mR (hf m (mI.2 ⟨p,O⟩)) d
   linarith[(norm_add_le _ _).trans (aL (i O) a)]
 have b:‖S Y*(Y:K)⁻¹‖<=M*(Y:R)⁻¹:=by rw[N,norm_inv,Complex.norm_natCast];exact mR (hf Y (mI.2 ⟨hY,lR⟩)) (inv_nonneg.2 (nn Y))
 rw[dI];linarith[norm_le_insert' (T Y) (S Y*(Y:K)⁻¹),h Y hY lR]
lemma db (hg:∀n,‖g n‖<=1)(hX:100<=X)(t T M:R)(hM:0<=M)(hd:∀u∈Set.Icc (t-T) (t+T),M<=pretDistSq g (λn=>if n=0 then 0 else (n:K)^(I*u)) X):
  ∃P,3*X<=P∧let s:=1+1/log X;let B_:=(exp 175+1)*log X;(∀y,|y|<=T->‖Ds (tw g t) P s y‖<=B_*exp (-M))∧(∀y,‖Ds (tw g t) P s y‖<=B_):=by
 set L:=log X;have l:=L2 hX;let s:=1+1/L;let h:=tw g t;have r:=summable_nat_rpow_inv.2 (lt_add_of_pos_right 1 Q:1<s);obtain ⟨m,w⟩:=Metric.tendsto_atTop.1 r.hasSum.tendsto_sum_nat (exp (-M)) (eP _);let P:=max (3*X) m;have q:=add_left_injective (P+1);have u:∑' k,(((k+(P+1):ℕ):R)^s)⁻¹<=exp (-M):=by have a:=w (P+1) O;rw[Real.dist_eq,abs_lt] at a;linarith[r.sum_add_tsum_nat_add (P+1)]
 have G y M' (o:M'<=M)(p:M'<=pretDistSq (tw g (t+y)) (λ_=>1) X):‖Ds h P s y‖<=(exp 175+1)*L*exp (-M'):=by
  let Y:=Ds h P s y;let f:=tw g (t+y);let c m:=f m/(((m:R)^s:R):K);have e {m}(hm:m≠0):c m=h m*(m:K)^(-((s:K)+I*y)):=by simp only[c,f,h,tw_ hm,dI,ofReal_cpow (nn m),<-ck m,<-cpow_neg,mA,<-cpow_add _ _ (Nat.cast_ne_zero.2 hm)];congr 2;push_cast;ring
  have b m:‖c m‖<=((m:R)^s)⁻¹:=by dsimp[c];rw[nD,nC (rpow_nonneg (nn m) _),dI];exact b2 (t1 hg (t+y) m) Q lR
  have i:=Summable.of_norm_bounded r b;have j:=(i.comp_injective q).norm;have d:‖Y-∑' m,c m‖<=exp (-M'):=by rw[<-i.sum_add_tsum_nat_add (P+1),<-show Y=∑ r∈range (P+1),c r by rw[show range (P+1)=insert 0 (J P) by ext;simp;omega,sum_insert sp,show c 0=0 by simp[c,f,tw],zero_add];exact B λr j=>by rw[e (ne_of_gt (F j).1)],sub_add_cancel_left,norm_neg];exact ((norm_tsum_le_tsum_norm j).trans ((j.tsum_le_tsum (λk=>b _) (r.comp_injective q)).trans u)).trans (eE.2 (neg_le_neg o))
  have ⟨n,z⟩:=euler_product_pretDist_approx f (t1 hg (t+y)) (O:3<=X);have k:=eE.2 (show log ‖_‖<=log L-M'+175 by linarith[(abs_le.1 z).2]);rw[eL (norm_pos_iff.2 n),eR,sub_eq_add_neg,eR,eL C] at k;nlinarith[norm_le_insert' Y (∑' m,c m),d,k,eP (-M')]
 refine ⟨P,le_max_left _ _,λy hy=>G y M lR ?_,λy=>(G y 0 hM (pretDistSq_nonneg (λp _=>t1 hg (t+y) p) (λ_ _=>sp))).trans_eq sp⟩;set u:=t+y;refine (hd u ⟨by linarith[(abs_le.1 hy).1],by linarith[(abs_le.1 hy).2]⟩).trans_eq (B λp j=>by
  have z:=(mem_primesUpTo.1 j).2.ne_zero;have c:=cpow_conj (p:K) (I*u) (by rw[ck,arg_ofReal_of_nonneg (nn p)];exact pi_ne_zero.symm);simp at c;simp only[tw_ z,z,↓reduceIte,star_def,map_one,mO,<-c]).symm
lemma tb (hX:100<=X)(o:0<d)(q:d<1/100)(v:10000<=d*log X):let D:=floor (exp ((1-d)*log X));∑ n∈J (3*X),∑ k∈n.divisors,(if D<k then V k else 0)<=39*d*X*log X:=by
 intro D;set L:=log X;have p:=H (O:1<=X);have l:=L2 hX;have g:(1/2:R)*exp ((1-d)*L)<=D:=by dsimp[D];nlinarith[add_one_le_exp ((1-d)*L),sub_one_lt_floor (exp ((1-d)*L))]
 have a:1<=D:=by exact_mod_cast (by nlinarith[g,add_one_le_exp ((1-d)*L)]:(1:R)<=D)
 have b:D<=3*X:=floor_le_of_le (by have:=(eE.2 (nl:(1-d)*L<=L)).trans_eq (eL p);push_cast;linarith);have h n (j:D<=n):∑ k∈Ioc D n,V k/k<=(∑ j∈J n,V j)/n+6*∑ k∈Ioc D n,1/(k:R):=by
  induction n,j using le_induction with
  | base => simp;exact dv (sum_nonneg λ_ _=>v0) (nn _)
  | succ m _ i =>
   rw[sum_Ioc_succ_top O,sum_Ioc_succ_top O,sI O,add_div,mul_add,mD];set S:=∑ j∈J m,V j;have c:S/m<=S/(m+1:ℕ)+6/(m+1:ℕ):=by rw[<-add_div,div_le_div_iff₀ H H];push_cast;nlinarith[p6 m]
   linarith
 refine (?_ : _<=3*X*∑ k∈Ioc D (3*X),V k/k).trans ?_
 · trans ∑ k∈J (3*X),∑ m∈J (3*X),(if D<k then V k else 0)*1*(if k*m<=3*X then (1:R) else 0)
   · exact le_of_eq (by symm;rw[cv (M:=3*X) lR _ _ (λn=>if n<=3*X then (1:R) else 0) λn q=>fN O];exact B λn j=>by simp[(F j).2])
   rw[show Ioc D (3*X)=(J (3*X)).filter (D<·) by ext;simp;omega,sum_filter,mS];exact sL λk _=>by by_cases c:D<k;have j:0<k:=O;rw[fP c,fP c,<-mS];simp only[mO,sum_boole];rw[(r_:3*(X:R)*(V k/k)=V k*(3*X/k))];exact mL ((mc ((card_le_card (t:=J (3*X/k)) λm q=>mI.2 ⟨(F (mF.1 q).1).1,(le_div_iff_mul_le j).2 (mul_comm k m ▸ (mF.1 q).2)⟩).trans_eq (card_Icc 1 _))).trans ((le_div_iff₀ H).2 (by exact_mod_cast div_mul_le_self (3*X) k))) v0;simp[c]
 · have r:((3*X:ℕ):R)/D<=6*exp (d*L):=by rw[dL (H a)];have:=mL g (eP (d*L)).le;rw[<-mA,mul_comm _ (1/2:R),mA,<-eR,(r_:d*L+(1-d)*L=L),eL p] at this;push_cast;linarith
   have u:=(lL (div_pos H (H a)) r).trans_eq (by rw[log_mul n_ (eP _).ne',log_exp]);nlinarith[h (3*X) b,(dL (H (O:1<=3*X))).2 (p6 (3*X)),sum_inv_Ioc_le_log a b,u,l2 6]
end
end H_
open H_ in
theorem halasz_dyadic_sum:∃ C>0,∀(g:M0),(∀n,‖g n‖<=1)->∀{X:ℕ},100<=X->∀{t T M:R},2<=T->0<=M->(∀u∈Set.Icc (t-T) (t+T),M<=pretDistSq g (λn=>if n=0 then 0 else (n:K)^(I*u)) X)->‖∑ n∈Icc X (2*X),g n*((n:K)^(-(1+I*t)))‖<=C*((exp (-M)+1/T)^(1/6:R)+(1/log X)^(1/3:R)):=by
 refine ⟨35100*(exp 175+2),Q,λg hg {X} hX {t T M} hT hM hd=>?_⟩;let h:=tw g t;have f:=t1 hg t;have o:1<=X:=O;rw[B (g:=λn=>h n*(n:K)⁻¹) λn p=>by have _:=(F p).1;have q:n≠0:=O;rw[tw_ q,mA,<-cpow_neg_one,<-cpow_add _ _ (Nat.cast_ne_zero.2 q)];congr 2;ring];obtain ⟨P,h3,F1,F2⟩:=db hg hX t T M hM hd;set L:=log X;have p:=H o;have l:=L2 hX;have m:0<L:=C;let E:=exp (-M)+1/T;have a:0<E:=Q;set d:=E^(1/6:R)+(1/L)^(1/3:R);have i:0<d:=Q;by_cases ht:1/100<=d
 · have b:‖∑ n∈Icc X (2*X),h n*(n:K)⁻¹‖<=2:=(nS _ _).trans ((sL (g:=λ_=>(X:R)⁻¹) λn j=>by rw[N,norm_inv,Complex.norm_natCast];exact b2 (f n) Q (inv_anti₀ p (mc (F j).1))).trans (by rw[sum_const,nsmul_eq_mul,card_Icc,(O:2*X+1-X=X+1),<-dI,dL p];have:=mc o;push_cast at *;linarith))
   nlinarith only[b,ht,eP 175]
 have j:d<1/100:=not_le.1 ht;have r {x:R}{k:ℕ}(hx:0<=x)(q:x^(1/(k:R))<=d)(e:(k:R)≠0:=by norm_num):x<=d^k:=by rw[<-rpow_one x,<-one_div_mul_cancel e,rpow_mul hx,rpow_natCast];exact pow_le_pow_left₀ Q q k
 have :E<=d^4:=(r a.le (le_add_of_nonneg_right Q)).trans (by have:d^2<=1:=(by nlinarith only[i,j]);nlinarith only[this,sq_nonneg (d^2)]);have b:=(dL m).1 (r Q (le_add_of_nonneg_left Q));have i2:1<=d^2*L:=b.trans (mR (by nlinarith only[i,j]) m.le);have i3:10000<=d*L:=by have:=mR (by nlinarith only[i,j,sq_nonneg d]:10000*d^3<=d) m.le;linarith
 let s:=1+1/L;have s1:1<s:=lt_add_of_pos_right 1 Q;let D:=floor (exp ((1-d)*L));let U:=J D;let w k:=if k∈U then d*L/(L-log k) else 0;have a k (q:k∈U):d*L<=L-log k:=by linarith[(lL (H (F q).1) ((mc (F q).2).trans (floor_le (eP _).le))).trans_eq (log_exp _)]
 have hw k (_:k∈J P):0<=w k∧w k<=1:=by dsimp[w];split_ifs with q;exact ⟨dv C (by linarith[a k q]),(div_le_one (by linarith[a k q])).2 (a k q)⟩;norm_num
 set c:=8748*(exp 175+1);set e:=d*X;let S:=J (3*X);let G:=R2 h w P;have q:0<e:=Q;have l3 {x:R}(a:0<x)(b:x<=3*X):log x<=L+2:=by linarith[(lL a b).trans_eq (log_mul n_ p.ne'),l2 3]
 have r (x:R)(a:0<x)(b:x<=3*X):‖G x‖<=c*X^3*E*L^2:=by
  have y:x^(1/L)<=9:=by rw[rpow_def_of_pos a,mD];exact (eE.2 ((dL m).2 (by linarith[l3 a b]))).trans e2_
  have z:x^2*x^s<=243*X^3:=by dsimp[s];rw[rpow_add a,rpow_one];exact (by gcongr:_<=(3*(X:R))^2*((3*(X:R))*9)).trans_eq r_
  refine (Wb f w hw s1 C a F1 F2).trans ?_;rw[show s-1=1/L by dsimp[s];ring,one_div,div_inv_eq_mul];exact ((by gcongr;dsimp[E];rw[mul_add,mD];linarith[(Q:0<=(exp 175+1)*L*exp (-M))]:_<=(243*X^3)*(2*((exp 175+1)*L)*E)*(18*L))).trans_eq (by dsimp[c];ring)
 let A n:=∑ k∈n.divisors,if k∈U then V k*(log (n/k:ℕ)/(L-log k)) else 0;let u (n:ℕ):=∑ k∈n.divisors,if D<k then V k else 0;let W (y:ℕ):=∑ n∈S,h n*(u2 y e n:K)*(A n:K);let k (y n:ℕ):R:=if n<=y then 1 else 0;let v (y:ℕ):=∑ n∈S,h n*((u2 y e n-k y n:R):K);have M (x:R)(b:x<=3*X):G x=∑ n∈S,(r2 x n:K)*(h n*((d*L:R):K)*(A n:K)):=by
  let g_ n:=h n*(r2 x n:K);have z {n}(h:3*X<n):g_ n=0:=by have:x<(n:R):=lt_of_le_of_lt b (by exact_mod_cast h);simp[g_,r2,max_eq_left (C:x-n<=0)]
  rw[show G x=∑ d∈J P,∑ m∈J P,((w d:K)*(V d:K))*(log m:K)*g_ (d*m) from B λd q=>by rw[cv lR (λk=>(V k:K)) (λ_=>1) (λm=>g_ (d*m)) λm h=>z (by nlinarith[(F q).1]),mS];exact B λm _=>by simp only[mO,<-ofReal_sum,vs];ring,cv h3 _ _ _ @z];exact B λn _=>by dsimp[g_,A,w];rw[ofReal_sum,mS,mS,mS];exact B λk _=>by split_ifs<;>push_cast<;>ring
 have T y (a:1<=y)(b:y<=2*X):‖W y‖<=2*c*d*X*L:=by
  have z:(y:R)+2*e<=3*X:=(by have:=mc b;push_cast at this;nlinarith only[this,j,p]);have y0:=H a;rw[show W y=(G (y+2*e)-2*G (y+e)+G y)/((2*e^2*(d*L):R):K) by rw[M _ z,M _ C,M _ C,mS,<-sD,<-sA,sum_div];exact B λn _=>by dsimp[u2];push_cast;field_simp[nz q.ne',nz i.ne',nz m.ne'],nD,nC Q,dL Q];exact (n3 (r _ C z) (r _ C C) (r _ y0 C)).trans ((by gcongr:_<=4*(c*X^3*d^4*L^2)).trans_eq (by dsimp[e];ring))
 have P y:‖v y‖<=2*e:=by
  let z:=Ioc y (floor ((y:R)+2*e));refine (nS _ _).trans ((sL (g:=λn=>if n∈z then (1:R) else 0) λn _=>?_).trans ?_)
  · have r:=uP (y:=y) q n;by_cases a:n<=y;simp[k,r.2.1 (mc a),a,z,not_lt.2 a];by_cases b:n∈z;simp only[k,fP b,fN a,sub_zero,N,nC r.1.1];exact b2 (f n) r.1.1 r.1.2;simp[k,a,b,r.2.2 (lt_of_floor_lt (by simp[z] at b;exact b O)).le]
  · rw[sum_boole];exact (mc (card_le_card λn q=>(mF.1 q).2)).trans (by rw[card_Ioc,cast_sub (le_floor C)];linarith[floor_le (Q:0<=(y:R)+2*e)])
 have uS:=tb hX i j i3;have E n (y:n∈S)(x:X<=n):|A n-L|<=5*d*L+u n:=by
  have r:=H (F y).1;have lo:=lL p (mc x);have b:=l3 r (by exact_mod_cast (F y).2);have z:|A n-log n|<=2*d*log n+u n:=by
   dsimp[A];rw[<-vs (n:=n),<-sD];refine (abs_sum_le_sum_abs _ _).trans ((sL (g:=λk=>2*d*V k+(if D<k then V k else 0)) λk y=>?_).trans_eq (by rw[sA,<-mS,vs]));have s:=pos_of_mem_divisors y;by_cases c:k<=D
   · have q:=mI.2 ⟨s,c⟩;have t:=H s;have z:0<L-log k:=by linarith[a k q]
     rw[fP q,fN O,add_zero,cast_div (dvd_of_mem_divisors y) t.ne',log_div r.ne' t.ne',<-mul_sub_one,div_sub_one z.ne',sub_sub_sub_cancel_right,aN (mul_nonneg v0 (dv C z.le)),mul_comm (2*d)];exact mL ((dL z).2 (by nlinarith only[b,a k q,i2,i])) v0
   · rw[fN λh=>c (F h).2,fP O,zero_sub,abs_neg,aN v0];exact le_add_of_nonneg_left (mul_nonneg C v0)
  nlinarith only[(abs_sub_le (A n) (log n) L).trans (aL z (aN C).le),b,l,i,i3]
 have b:=ab_ o (O:X<=2*X) (M:=(4*c+58)*d*X) h λY y=>le_of_mul_le_mul_right (by
  have ⟨a,b⟩:=F y;let z n:=u2 Y e n-u2 (X-1:ℕ) e n;let t:=∑ n∈Icc X Y,h n;have l (x:K):‖(L:K)*x‖=‖x‖*L:=by rw[N,nC m.le,mul_comm]
  have g:(W Y-W (X-1))-(L:K)*t=∑ n∈S,h n*(z n:K)*((A n-L:R):K)+(L:K)*(v Y-v (X-1)):=by
   have y:t=∑ n∈S,h n*((k Y n-k (X-1) n:R):K):=(by dsimp[t];rw[<-inter_eq_right.2 (Icc_subset_Icc O O:Icc X Y⊆S),<-sum_ite_mem];exact B λn _=>by dsimp[k];simp only[mI];split_ifs<;>first|omega|simp);dsimp[W,z,v];rw[y,<-sD,<-sD,mS,mS,<-sD,<-sA];exact B λn _=>by push_cast;ring
  have w:‖∑ n∈S,h n*(z n:K)*((A n-L:R):K)‖<=54*d*X*L:=(nS _ _).trans ((sL (g:=λn=>5*d*L+u n) λn y=>by
   have x:=uP (y:=Y) q n;have r:=uP (y:=(X-1:ℕ)) q n;by_cases g:n<X
   · simp[z,x.2.1 mc,r.2.1 mc];exact add_nonneg Q (sum_nonneg λ_ _=>by split_ifs;exact v0;rfl)
   · simp only[N,norm_real,Real.norm_eq_abs];have s:|z n|<=1:=abs_le.2 ⟨by dsimp[z];linarith[x.1.1,r.1.2],by dsimp[z];linarith[x.1.2,r.1.1]⟩
     nlinarith only[b2 (f n) (abs_nonneg _) s,E n y (not_lt.1 g),abs_nonneg (A n-L)]).trans (by rw[sA,sum_const,nsmul_eq_mul,card_Icc];push_cast;nlinarith only[uS,i,m,p]))
  have s:=(mR ((nB (v Y) (v (X-1))).trans (aL (P Y) (P (X-1)))) m.le).trans_eq' (l _).symm;have M:=norm_le_insert (W Y-W (X-1)) ((L:K)*t);rw[l] at M;dsimp[e] at s;linarith[(nB (W Y) (W (X-1))).trans (aL (T Y O b) (T (X-1) O O)),g ▸ norm_add_le _ _,w,s]) m
 rw[mul_div_cancel_right₀ _ p.ne'] at b;exact b.trans (by dsimp[c];nlinarith only[i,eP 175])
end
end EDP.M04b
end
section
open Finset Real
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
open EDP.M02b (sum_prod_factorization_le_prod_sum sieve_rough_Ioc_le card_four_primes_linear_eq_le gRestr sum_div_sq_restricted_le)
open EDP.M03c (zetaG zetaG_apply_ne_one zetaG_one differentiable_zetaG zetaG_ne_zero_of_one_le_re zeta_logDeriv_add_pole_eq riemannZeta_logDeriv_sub_pole_vk_bound liouville_nonpretentious_loglog)
open EDP.M04 (dirPoly WellSpaced dirPoly_one_add cont_mvt prime_large_values halasz_int_dyadic halasz_primes)
open EDP.M04b (halasz_dyadic_sum)
open _root_.Nat hiding log log_pow div_mul_cancel add_le_add div_pos log_pos card_pos div_le_self
open ArithmeticFunction hiding log
open Complex (I)
namespace EDP.M05a
namespace H_
noncomputable section
abbrev R:=ℝ
abbrev K:=ℂ
abbrev Z:=Nat.Prime
abbrev pf:=Nat.primeFactors
abbrev fc:=Nat.factorization
abbrev lv:=liouville
abbrev Pa (u v:R):=(Icc ⌈u⌉₊ ⌊v⌋₊).filter Z
abbrev cW (n:ℕ)(t:R):K:=(n:K)^(-(1+I*(t:K)))
abbrev W:=@le_trans
abbrev B:=@LE.le.trans_eq
abbrev eT:=@Eq.trans_le
abbrev sl:=@sum_le_sum
abbrev ss:=@sum_le_sum_of_subset_of_nonneg
abbrev M:=@mul_le_mul_of_nonneg_left
abbrev mR:=@mul_le_mul_of_nonneg_right
abbrev dR:=@div_le_div_of_nonneg_right
abbrev dD:=@div_le_div_iff₀
abbrev dI:=@div_le_iff₀
abbrev lI:=@le_div_iff₀
abbrev dP:=@div_pos
abbrev pL:=@pow_le_pow_left₀
abbrev pR:=@pow_le_pow_right₀
abbrev rL:=@rpow_le_rpow
abbrev rE:=@rpow_le_rpow_of_exponent_le
abbrev rM:=@rpow_mul
abbrev rN:=@rpow_natCast
abbrev r1:=@rpow_neg_one
abbrev rD:=@rpow_def_of_pos
abbrev lL:=@log_le_log
abbrev lT:=@log_lt_log
abbrev lp:=@Real.log_pos
abbrev eL:=@exp_le_exp
abbrev eP:=@exp_pos
abbrev eG:=@exp_log
abbrev e1:=exp_one_lt_d9
abbrev lE:=@log_exp
abbrev l2:=log_two_lt_d9
abbrev od:=@one_div_le_one_div_of_le
abbrev oD:=@one_div
abbrev oM:=@one_div_mul_eq_div
abbrev ae:=@add_one_le_exp
abbrev fl:=@floor_le
abbrev lf:=@le_floor
abbrev lc:=@le_ceil
abbrev fL:=@lt_of_floor_lt
abbrev pP:=@prime_of_mem_primeFactors
abbrev pD:=@dvd_of_mem_primeFactors
abbrev mF:=@mem_primeFactors
abbrev pE:=@Nat.prime_dvd_prime_iff_eq
abbrev mp:=@Fintype.mem_piFinset
abbrev fI:=@Fintype.piFinset
abbrev cN:=@Complex.norm_natCast
abbrev nM:=@norm_mul
abbrev nD:=@norm_div
abbrev ns:=@norm_sum_le
abbrev cn:=@cast_nonneg R _
abbrev cl:=@cast_le
abbrev p0:=@pow_nonneg
abbrev al:=@add_le_add
abbrev mm:=@mul_le_mul
abbrev lr:=@le_mul_of_one_le_right
abbrev lR:=@le_rfl
abbrev mS:=@mul_sum
abbrev sM:=@sum_mul
abbrev nI:=@nsmul_eq_mul
abbrev dM:=@Nat.div_mul_cancel
abbrev mC:=@mul_comm
abbrev mA:=@mul_div_assoc
abbrev cL:=@card_le_card
abbrev cB:=@card_biUnion_le
abbrev cP:=@card_union_le
abbrev bi:=@mem_biUnion
abbrev mU:=@mem_primesUpTo
abbrev mP:=@mem_product
abbrev sF:=@sum_fiberwise_of_maps_to
abbrev fN:=@if_neg
abbrev pI:=@prod_le_prod
abbrev lS:=@le_self_pow₀
abbrev oP:=@one_le_pow₀
abbrev pw:=@pow_pos
abbrev dL:=@dvd_mul_of_dvd_left
abbrev iC:=@intervalIntegral.integral_congr
abbrev cA:=@congrArg
abbrev cS:=@cast_sub
abbrev c1:=@cast_one
abbrev dF:=@mem_divisors
abbrev mW:=@MonoidWithZeroHom.coe_mk
abbrev Zm:=@ZeroHom.coe_mk
abbrev dv:=@Nat.Coprime.dvd_of_dvd_mul_right
abbrev rr:=@Or.resolve_right
abbrev Dp:=@DecidablePred ℕ
abbrev lA:=@le_add_of_nonneg_right
abbrev eQ:=@Nat.eq_div_of_mul_eq_right
abbrev cnP:=@Complex.norm_natCast_cpow_of_pos
section
variable {α β:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{x:α}
abbrev m_ (h:x∈s.filter p):=mem_filter.1 h
abbrev G (h:x∈s.filter p):=(mem_filter.1 h).1
abbrev J (h:x∈s.filter p):=(mem_filter.1 h).2
abbrev mf (a:x∈s)(b:p x):=mem_filter.2 ⟨a,b⟩
abbrev sc [AddCommMonoid β]{f g:α->β}(h:∀y∈s,f y=g y):=sum_congr rfl h
end
section
variable {a b k n:ℕ}{x y z:R}{p q r:Prop}
lemma O (h:q:=by omega):q:=h
lemma C (h:q:=by linarith):q:=h
lemma Y (h:q:=by positivity):q:=h
lemma n_ (h:q:=by norm_num):q:=h
lemma r_ (h:q:=by ring):q:=h
lemma s_ (h:q:=by simp):q:=h
lemma Nc (h:q:=by norm_cast<;>omega):q:=h
lemma F (h:p)(k:p->q:=by intro a_;exact_mod_cast a_):q:=k h
lemma U (h:p)(k:p->q:=by intro a_;linarith[a_]):q:=k h
lemma U2 (h1:p)(h2:r)(k:p->r->q:=by intro a_ b_;linarith[a_,b_]):q:=k h1 h2
abbrev V (h:k∈Icc a b):=(mem_Icc.1 h).1
abbrev v2 (h:k∈Icc a b):=(mem_Icc.1 h).2
abbrev mi (h1:a<=k)(h2:k<=b):=mem_Icc.2 ⟨h1,h2⟩
abbrev i1 (h:k∈Ioc a b):=(mem_Ioc.1 h).1
abbrev i2 (h:k∈Ioc a b):=(mem_Ioc.1 h).2
abbrev mo (h1:a<k)(h2:k<=b):=mem_Ioc.2 ⟨h1,h2⟩
lemma iP (h:k∈Ioc a b):0<k:=zero_lt_of_lt (i1 h)
lemma D (h:0<n:=by omega):(0:R)<n:=cast_pos.2 h
lemma n0 (h:1<=n:=by omega):n≠0:=O
lemma z2:(0:R)<2:=n_
lemma b2 (h1:x<=1)(h2:0<=y)(h3:y<=z):x*y<=z:=by nlinarith
lemma el (h:exp x<=y):x<=log y:=lE x▸lL (eP x) h
lemma ls (h:0<x):log x<=x:=W (log_le_sub_one_of_pos h) C
lemma pS (h:1<=k):x^k=x^(k-1)*x:=by rw[<-pow_succ,Nat.sub_add_cancel h]
lemma e2 (k:ℕ):(2:R)^k<=exp k:=by rw[<-mul_one (k:R),exp_nat_mul];exact pL Y (U (ae (1:R))) k
lemma e3 (k:ℕ):exp k<=(3:R)^k:=by rw[<-mul_one (k:R),exp_nat_mul];exact pL Y (U e1) k
lemma rg (c:0<=x)(hk:0<k)(h:x^k<=y):x<=y^(1/(k:R)):=by have h1:=rL Y ((rN x k).symm▸h) (Y:0<=1/(k:R));rwa[<-rM c,mul_one_div_cancel (D hk).ne',rpow_one] at h1
lemma cm (a b:ℕ)(z:R):cW (a*b) z=cW a z*cW b z:=by simp only[cW,cast_mul,<-Complex.ofReal_natCast];exact Complex.mul_cpow_ofReal_nonneg Y Y _
lemma wn (h:0<n)(x:R):‖cW n x‖=1/n:=by dsimp[cW];rw[cnP h,(s_:(-(1+I*(x:K))).re=-1),r1,oD]
lemma lb (n:ℕ):‖(lv n:K)‖<=1:=by by_cases h:n=0<;>simp[h,liouville_apply]
lemma sg (h0:0<=x)(h1:x<1)(n:ℕ):∑k∈range n,x^k<=(1-x)⁻¹:=by rw[geom_sum_eq h1.ne,<-neg_div_neg_eq,neg_sub,neg_sub,<-oD];exact dR (U (p0 h0 n)) C
lemma pb (h:k∈Pa x y):Z k/\x<=k/\(k:R)<=y:=⟨J h,W (lc x) (F (V (G h))),W (F (v2 (G h))) (fl (U (floor_pos.1 (W (J h).pos (v2 (G h))))))⟩
lemma m2 (ha:3<=a)(hab:a<=b):∑p∈(Ioc a b).filter Z,(1:R)/p<=log (log b/log a)+25:=U2 (abs_le.1 (mertens_second_Ioc O hab)).2 (div_le_self (n_:(0:R)<=25) (el (U2 e1 (Nc:(3:R)<=a):exp 1<=a)))
lemma q2 (h:2<=x):∑p∈Pa x y,(1:R)/(p:R)^2<=2/x:=by
 let a:=⌈x⌉₊;have h2:2<=(a:R):=W h (lc x);refine W (ss (filter_subset Z _) λ_ _ _=>Y) ?_;rw[<-Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range];let f (i:ℕ):R:=1/((a:R)+i-1);refine W (B (sl (g:=λi=>f i-f (i+1)) λi _=>?_) (sum_range_sub' f _)) ?_
 . have:=cn i;dsimp[f];push_cast;rw[div_sub_div _ _ C C,dD (pw C 2) (mul_pos C C)];nlinarith
 . simp only[f,cast_zero,add_zero];exact W (sub_le_self _ (div_nonneg Y (U (cn (⌊y⌋₊+1-a))))) ((dD C C).2 (U (lc x)))
lemma dp {α:Type*}{s:Finset α}{f:α->ℕ}(h:Z k)(d:k∣∏i∈s,f i):∃i∈s,k∣f i:=(h.prime.dvd_finsetProd_iff _).1 d
lemma ck {S:Finset ℕ}(hx:a≠0)(hy:b≠0)(h1:pf a⊆S)(h2:∀p∈pf b,p∉S):Coprime a b:=coprime_of_dvd λp z d1 d2=>h2 p (mF.2 ⟨z,d2,hy⟩) (h1 (mF.2 ⟨z,d1,hx⟩))
lemma cp (S:Finset ℕ)(hS:∀p∈S,Z p):∀l k,((fI (λ_:Fin l=>S)).filter (λf=>∏i,f i=k)).card<=l.factorial
 | 0,_=>W (card_filter_le _ _) s_
 | m+1,k=>by
  set A:=(fI (λ_:Fin (m+1)=>S)).filter (λf=>∏i,f i=k);rcases A.eq_empty_or_nonempty with h|⟨f0,h0⟩;. simp[h]
  have k0:=mp.1 (G h0);exact W (cL (t:=univ.biUnion (λi:Fin (m+1)=>A.filter (· 0=f0 i))) λf h=>have q:=hS _ (mp.1 (G h) 0);let ⟨i,_,hi⟩:=dp q ((J h0).symm▸(J h)▸dvd_prod_of_mem f (mem_univ 0));bi.2 ⟨i,mem_univ i,mf h ((pE q (hS _ (k0 i))).1 hi)⟩) (W cB (W (sl (g:=λ_=>m.factorial) λi _=>W (card_le_card_of_injOn Fin.tail (λf h=>let ⟨a,b⟩:=m_ h;mf (mp.2 λj=>mp.1 (G a) j.succ) (eQ (hS _ (k0 i)).ne_zero (b▸(Fin.prod_univ_succ f).symm.trans (m_ a).2))) λa ha b hb e=>funext λj=>Fin.cases ((J ha).trans (J hb).symm) (congrFun e) j) (cp S hS m (k/f0 i))) (by simp[factorial_succ])))
lemma fp (h:n≠0):∏p∈pf n,p^fc n p=n:=by simpa[Finsupp.prod,support_factorization] using prod_factorization_pow_eq_self h
lemma sp (S:Finset ℕ)(hn:n≠0):let a:=∏p∈(pf n).filter (·∈S),p^fc n p;let b:=∏p∈(pf n).filter (·∉S),p^fc n p;a*b=n/\0<a/\0<b/\pf a⊆S/\∀p∈pf b,p∉S:=by
 intro a b;have m:a*b=n:=(prod_filter_mul_prod_filter_not _ _ _).trans (fp hn);have f (q:ℕ->Prop)[Dp q] p (h:p∈pf (∏r∈(pf n).filter q,r^fc n r)):q p:=(by obtain ⟨r,hr,d⟩:=dp (pP h) (pD h);rw[(pE (pP h) (pP (G hr))).1 ((pP h).dvd_of_dvd_pow d)];exact J hr);have h0:0<a*b:=m.symm▸pos_of_ne_zero hn;exact ⟨m,Nat.pos_of_mul_pos_right h0,Nat.pos_of_mul_pos_left h0,f (·∈S),f (·∉S)⟩
lemma sm {S A:Finset ℕ}{N:ℕ}(hA:A⊆Icc 1 N)(hf:∀n∈A,pf n⊆S)(t:R)(w:ℕ->R)(w1:∀p∈S,w p<1)(hw:∀p∈S,(p:R)^t<=w p):∑n∈A,(n:R)^t<=∏p∈S,(1-w p)⁻¹:=
 have w0 p (h:p∈S):=W Y (hw p h)
 W (sl (g:=λn=>∏p∈S,(w p)^fc n p) λn h=>by
  have e:=(prod_subset (hf n h) λp _ k=>by rw[Finsupp.notMem_support_iff.1 ((support_factorization n).symm▸k),pow_zero]).symm.trans (fp (n0 (V (hA h))))
  conv_lhs=>rw[<-e,cast_prod,<-finsetProd_rpow _ _ λ_ _=>Y]
  exact pI (λ_ _=>Y) λp x=>by rw[cast_pow,<-rN,<-rM Y,mC,rM Y,rN];exact pL Y (hw p x) _) (W (sum_prod_factorization_le_prod_sum hA hf (λ_=>range N) (λn h p _=>mem_range.2 ((factorization_lt p (n0 (V (hA h)))).trans_le (v2 (hA h)))) (λp k=>(w p)^k) λp hp _ _=>p0 (w0 p hp) _) (pI (λp hp=>sum_nonneg λ_ _=>p0 (w0 p hp) _) λp hp=>sg (w0 p hp) (w1 p hp) N))
end
end
end H_
open H_
noncomputable def mrP (P₁ Q₁ : ℝ) (j : ℕ) : ℝ := Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁)
noncomputable def mrQ (Q₁ : ℝ) (j : ℕ) : ℝ := Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j)
lemma mrP_one {P₁ Q₁ : ℝ} (hP₁ : 0 < P₁) : mrP P₁ Q₁ 1 = P₁ := by simp[mrP,eG hP₁]
lemma mrQ_one {Q₁ : ℝ} (hQ₁ : 0 < Q₁) : mrQ Q₁ 1 = Q₁ := by simp[mrQ,eG hQ₁]
lemma log_mrP_div_log_mrQ {P₁ Q₁ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hQ₁ : 1 < Q₁) : Real.log (mrP P₁ Q₁ j) / Real.log (mrQ Q₁ j) = (1 / (j : ℝ) ^ 2) * (Real.log P₁ / Real.log Q₁) := by simp only[mrP,mrQ,lE];have:=D hj;have:=lp hQ₁;rw[pow_add,pS hj];field_simp
lemma mrP_lt_mrQ {P₁ Q₁ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hP₁ : 2 ≤ P₁) (hPQ : P₁ < Q₁) : mrP P₁ Q₁ j < mrQ Q₁ j := by apply exp_lt_exp.2;rw[pS hj,<-mul_assoc];have:=D hj;have:=lp (U hPQ);exact (mul_lt_mul_of_pos_left (lT C hPQ) Y).trans_le (by gcongr;exact Nc;omega)
lemma mrP_strictMono {P₁ Q₁ : ℝ} (hP₁ : 3 ≤ P₁) (hPQ : P₁ < Q₁) : ∀ {i j : ℕ}, 1 ≤ i → i < j → mrQ Q₁ i < mrP P₁ Q₁ j := by
 have qp {k}(hk:1<=k):mrQ Q₁ k < mrP P₁ Q₁ (k+1):=(by apply exp_lt_exp.2;simp only[Nat.add_sub_cancel];have a:1<log P₁:=lE 1▸lT Y (U e1);have:=a.trans_le (lL C hPQ.le);have:=D hk;exact (lt_mul_of_one_lt_right Y a).trans_le (by gcongr;exact W (pL Y (F (O:k<=k+1)) _) (pR Nc O)))
 intro i j hi hij;induction j,hij using le_induction with | base=>exact qp hi | succ k hk ih=>exact (ih.trans (mrP_lt_mrQ O C hPQ)).trans (qp O)
lemma mr_not_too_close {P₁ Q₁ : ℝ} {j : ℕ} (hj : 2 ≤ j) (hP₁ : Real.exp 1000 ≤ P₁) (hPQ : P₁ ≤ Q₁) : 8 * Real.log (mrQ Q₁ (j - 1)) + 16 * Real.log (j : ℝ) ≤ (1 / (20 * (j : ℝ) ^ 2)) * Real.log (mrP P₁ Q₁ j) := by
 simp only[mrP,mrQ,lE];rw[oM,lI Y];have p:=el hP₁;have q:=W p (lL (U (eP 1000)) hPQ);let e:=4*(j-1)+2;let a:=((j-1:ℕ):R)^e;let b:=(log Q₁)^(j-1);have hl:log j<=a*b:=W (B (log_le_sub_one_of_pos D) (by rw[cS O,c1])) (W (lS Nc (O:e≠0)) (lr Y (oP C)));nlinarith[hl,show a*(j:R)^2*b*1000<=(j:R)^(4*j)*b*log P₁ by gcongr;have t:=mR (pL Y (cl.2 (sub_le j 1)) e) (sq_nonneg (j:R));rwa[<-pow_add,(O:e+2=4*j)] at t,sq_nonneg (j:R),(Y:0<=a*b)]
lemma mr_not_too_far {P₁ Q₁ : ℝ} {j : ℕ} (hj : 2 ≤ j) (hP₁ : Real.exp 1000 ≤ P₁) (hPQ : P₁ ≤ Q₁) (hP₁_logQ : 4000 * Real.log (Real.log Q₁) ≤ Real.log P₁) : Real.log (Real.log (mrQ Q₁ j)) ≤ (1 / (80 * (j : ℝ) ^ 2)) * (Real.log (mrP P₁ Q₁ (j - 1)) - 1) := by
 simp only[mrP,mrQ,lE];have p:=el hP₁;have q:=W p (lL (U (eP 1000)) hPQ);have ll:=el (U e1:exp 1<=log Q₁);rw[log_mul (pw D _).ne' (pw C _).ne',Real.log_pow,Real.log_pow];push_cast;rcases eq_or_ne j 2 with rfl|h3;. norm_num;nlinarith[l2]
 have j3:(3:R)<=j:=Nc;have hl:((4:R)*j+2)*log j+j*log (log Q₁)<=6*(j:R)^2*log (log Q₁):=(by nlinarith only[M (ls (D (n:=j))) (C:(0:R)<=4*j+2),lr (Y:(0:R)<=5*(j:R)^2) ll,j3,ll]);let c:=((j-1:ℕ):R)^(4*(j-1));have hp:(j:R)^4<=16*c:=(by have t:=pL C (by rw[cS O,c1];linarith:(j:R)<=2*((j-1:ℕ):R)) 4;rw[mul_pow] at t;exact U (pR (Nc:(1:R)<=(j-1:ℕ)) (O:4<=4*(j-1))));rw[oM,lI Y];nlinarith[mR (by nlinarith[W q (lS (n:=j-1-1) C O),(Y:0<=c)]:60*(j:R)^4<=c*(log Q₁)^(j-1-1)) (C:0<=log P₁),oP (n:=4) (C:(1:R)<=j)]
noncomputable def mrJ (Q₁ X₀ : ℝ) : ℕ :=
 let S := (Finset.Icc 1 (Nat.ceil (Real.sqrt (Real.log X₀)) + 2)).filter (fun j => mrQ Q₁ j ≤ Real.exp (Real.sqrt (Real.log X₀)))
 if h : S.Nonempty then S.max' h else 1
lemma mrJ_spec {Q₁ X₀ : ℝ} (hQ₁ : Real.exp 2 ≤ Q₁) (hQ₁_le : Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀))) : 1 ≤ mrJ Q₁ X₀ ∧ mrQ Q₁ (mrJ Q₁ X₀) ≤ Real.exp (Real.sqrt (Real.log X₀)) ∧ Real.exp (Real.sqrt (Real.log X₀)) < mrQ Q₁ (mrJ Q₁ X₀ + 1) := by
 let S:=(Icc 1 (⌈sqrt (log X₀)⌉₊+2)).filter (mrQ Q₁ ·<=exp (sqrt (log X₀)));let j:=mrJ Q₁ X₀;have ne:S.Nonempty:=⟨1,mf (mi lR O) (by rwa[mrQ_one (U (eP 2))])⟩;have e:j=S.max' ne:=dif_pos ne;have ⟨m1,m2⟩:=m_ (e▸max'_mem S ne);have j1:1<=(j:R):=F (V m1);have l:=eL.1 m2;refine ⟨V m1,m2,?_⟩;by_contra h;push Not at h;have t:=le_max' S (j+1) (mf (mi O (by have:j<=⌈sqrt (log X₀)⌉₊:=F (W (by nlinarith[lS j1 (O:4*j+2≠0),W (el hQ₁) (lS (U (el hQ₁)) (n0 (V m1)))]:(j:R)<sqrt (log X₀)).le (lc _));omega)) h);rw[<-e] at t;omega
lemma two_pow_mrJ_le : ∃ X₀_min : ℝ, 100 ≤ X₀_min ∧ ∀ {Q₁ X₀ X : ℝ}, Real.exp 2 ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) → 0 < X₀ → X₀ ≤ X → X₀_min ≤ X → (2 : ℝ) ^ (mrJ Q₁ X₀) ≤ (Real.log X) ^ (1 / 10000 : ℝ) := by
 let k:=2^1250;refine ⟨max 100 (exp (((2:R)^k)^10000)),le_max_left _ _,λ{Q₁ X₀ X}hQ hQl hX₀ hXX hX=>?_⟩;have lX:=el (W (le_max_right _ _) hX);have s:=mrJ_spec hQ hQl;let j:=mrJ Q₁ X₀;refine rg Y (O:0<10000) ?_;by_cases hJ:j<=k;. exact W (pL Y (pR one_le_two hJ) 10000) lX
 have t:=pL Y (eT (by rw[<-pow_mul,(r_:j*5000=1250*(4*j)),pow_mul]:((2:R)^j)^5000=((2:R)^1250)^(4*j)) (W (pL Y (F (O:k<=j)) _) (W (W (pR (F s.1) O) (lr Y (oP (U (el hQ))))) (W (eL.1 s.2.1) (sqrt_le_sqrt (lL hX₀ hXX)))))) 2;rw[<-pow_mul,sq_sqrt (W Y lX)] at t;simpa[<-pow_mul,(r_:j*5000*2=j*10000)] using t
lemma mrP_last_ge {P₁ Q₁ X₀ X : ℝ} (hP₁ : Real.exp 1000 ≤ P₁) (hPQ : P₁ ≤ Q₁) (hP₁_logQ : 4000 * Real.log (Real.log Q₁) ≤ Real.log P₁) (hQ₁_le : Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀))) (hX₀ : Real.sqrt X ≤ X₀) (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) : (Real.log X) ^ (20 : ℝ) ≤ mrP P₁ Q₁ (mrJ Q₁ X₀) := by
 let j:=mrJ Q₁ X₀;let lX:=log X;have s:=mrJ_spec (W (eL.2 n_) (W hP₁ hPQ)) hQ₁_le;have hl:=el hX;have z:=(eP _).trans_le hX;have nf:=mr_not_too_far (j:=j+1) O hP₁ hPQ hP₁_logQ;simp only[Nat.add_sub_cancel] at nf;have l1:=W (by rw[log_sqrt C,log_div C z2.ne'];exact U l2:log lX/2-1<=log (sqrt (lX/2))) (W (lL Y (W (sqrt_le_sqrt (by have t:=lL (sqrt_pos.2 z) hX₀;rwa[log_sqrt z.le] at t:lX/2<=log X₀)) (lE _▸lT (eP _) s.2.2).le)) nf);rw[oM,lI Y] at l1;have h3:=eL.2 (by nlinarith[el (W (W (by simpa using e3 10:exp 10<=3^10) n_) hl),pL z2.le (Nc:(2:R)<=(j+1:ℕ)) 2]:20*log lX<=log (mrP P₁ Q₁ j));rwa[eG (by unfold mrP;exact Y),mC,<-rD C] at h3
def inS (P₁ Q₁ X₀ : ℝ) (n : ℕ) : Prop := ∀ j ∈ Finset.Icc 1 (mrJ Q₁ X₀), ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ mrP P₁ Q₁ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ Q₁ j
def inSj (P₁ Q₁ X₀ : ℝ) (j₀ n : ℕ) : Prop := ∀ j ∈ Finset.Icc 1 (mrJ Q₁ X₀), j ≠ j₀ → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ mrP P₁ Q₁ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ Q₁ j
lemma inS_mul_prime_iff {P₁ Q₁ X₀ : ℝ} (hP₁ : 3 ≤ P₁) (hPQ : P₁ < Q₁) {j₀ p m : ℕ} (hj₀ : j₀ ∈ Finset.Icc 1 (mrJ Q₁ X₀)) (hp : p.Prime) (hp_lo : mrP P₁ Q₁ j₀ ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ mrQ Q₁ j₀) : inS P₁ Q₁ X₀ (m * p) ↔ inSj P₁ Q₁ X₀ j₀ m := by
 refine ⟨λS j h n=>?_,λS j h=>if e:j=j₀ then e▸⟨p,hp,dvd_mul_left p m,hp_lo,hp_hi⟩ else let ⟨q,a,b,c,d⟩:=S j h e;⟨q,a,dL b p,c,d⟩⟩;obtain ⟨q,a,b,c,d⟩:=S j h;exact ⟨q,a,rr (a.dvd_mul.1 b) λk=>by rcases (pE a hp).1 k with rfl;rcases lt_or_gt_of_ne n with u|u;exact U (mrP_strictMono hP₁ hPQ (V h) u);exact U (mrP_strictMono hP₁ hPQ (V hj₀) u),c,d⟩
lemma inS_mul_large_prime_iff {P₁ Q₁ X₀ : ℝ} (hP₁ : 3 ≤ P₁) (hPQ : P₁ < Q₁) {p m : ℕ} (hp : p.Prime) (hp_gt : mrQ Q₁ (mrJ Q₁ X₀) < (p : ℝ)) : inS P₁ Q₁ X₀ (m * p) ↔ inS P₁ Q₁ X₀ m := by
 refine ⟨λS j h=>?_,λS j h=>let ⟨q,a,b,c,d⟩:=S j h;⟨q,a,dL b p,c,d⟩⟩;obtain ⟨q,a,b,c,d⟩:=S j h;exact ⟨q,a,rr (a.dvd_mul.1 b) λk=>by rcases (pE a hp).1 k with rfl;rcases eq_or_lt_of_le (v2 h) with rfl|u;exact C;exact U ((mrP_strictMono hP₁ hPQ (V h) u).trans (mrP_lt_mrQ (W (V h) u.le) C hPQ)),c,d⟩
noncomputable def mrIdx (P Q H : ℝ) : Finset ℕ := Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
noncomputable def mrLv (H : ℝ) (v : ℕ) : ℝ := Real.exp ((v : ℝ) / H)
noncomputable def mrPset (P Q H : ℝ) (v : ℕ) : Finset ℕ := ((Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime).filter (fun p => mrLv H v ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H))
noncomputable def mrMset (X : ℕ) (H : ℝ) (v : ℕ) : Finset ℕ := Finset.Ioc ⌊(X : ℝ) / mrLv H v⌋₊ ⌊(2 * (X : ℝ)) / mrLv H v⌋₊
noncomputable def omegaPQ (P Q : ℝ) (n : ℕ) : ℕ := (((Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime).filter (· ∣ n)).card
noncomputable def mrQpoly (f : ℕ → ℂ) (P Q H : ℝ) (v : ℕ) (t : ℝ) : ℂ := EDP.M04.dirPoly f (mrPset P Q H v) (1 + Complex.I * (t : ℂ))
noncomputable def mrRpoly (f : ℕ → ℂ) (S_rem : ℕ → Prop) [DecidablePred S_rem] (X : ℕ) (P Q H : ℝ) (v : ℕ) (t : ℝ) : ℂ := EDP.M04.dirPoly (fun m => if S_rem m then f m / ((omegaPQ P Q m + 1 : ℕ) : ℂ) else 0) (mrMset X H v) (1 + Complex.I * (t : ℂ))
noncomputable def mrFpoly (f : ℕ → ℂ) (S_set : ℕ → Prop) [DecidablePred S_set] (X : ℕ) (t : ℝ) : ℂ := EDP.M04.dirPoly (fun n => if S_set n then f n else 0) (Finset.Ioc X (2 * X)) (1 + Complex.I * (t : ℂ))
theorem ramare_decomp (f : ℕ → ℂ) (hf_bd : ∀ n, ‖f n‖ ≤ 1) (hf_mul : ∀ m p, p.Prime → f (m * p) = f m * f p) (S_set S_rem : ℕ → Prop) [DecidablePred S_set] [DecidablePred S_rem] {X : ℕ} (hX : 100 ≤ X) {P Q H T : ℝ} (hP : 10 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ (X : ℝ) / 4) (hH : 2 ≤ H) (hT : 0 < T) (hS_iff : ∀ p m : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → (S_set (m * p) ↔ S_rem m)) : ∫ t in (-T)..T, ‖mrFpoly f S_set X t - ∑ v ∈ mrIdx P Q H, mrQpoly f P Q H v t * mrRpoly f S_rem X P Q H v t‖ ^ 2 ≤ 20000 * (T / (X : ℝ) + 1) * (1 / H + 1 / P + 1 / (X : ℝ) + ((((Finset.Ioc X (2 * X)).filter (fun n => S_set n ∧ omegaPQ P Q n = 0)).card : ℝ) / (X : ℝ))) := by
 classical
 have z:0<H:=C;have r:0<P:=C;have x:0<(X:R):=D;have hu:1/H<=1/2:=od z2 hH;have h0:0<=1/H:=Y;have e:exp (1/H)<=1+2*(1/H):=(by have t:=ae (-(1/H));rw[exp_neg,<-oD] at t;nlinarith only[(lI (eP _)).1 t,hu,h0]);let A:=Pa P Q;let u:=⌊2*exp (1/H)*(X:R)⌋₊;let S:=Ioc X u;let i:=Ioc X (2*X);let v (p:ℕ):=⌊H*log (p:R)⌋₊;let N:=mrMset X H;let E:=mrPset P Q H;let o:=omegaPQ P Q;let L n:K:=((o n+1:ℕ):K);let Bp n:=A.filter (λp=>p∣n/\n/p∈N (v p))
 have fd {p n}(hp:p∈A)(hd:p∣n):A.filter (·∣n)⊆insert p (A.filter (·∣n/p)):=λq h=>let ⟨a,b⟩:=m_ h;if k:q=p then k▸mem_insert_self _ _ else mem_insert_of_mem (mf a (rr ((J a).dvd_mul.1 (by rw[dM hd];exact b)) λd=>k ((pE (J a) (J hp)).1 d)));have h2:2*X<=u:=lf (by push_cast;nlinarith only[one_le_exp h0,x]);have h4:u<=4*X:=floor_le_of_le (by push_cast;nlinarith only[e,hu,x]);have vk {p}(h:p∈A):v p∈mrIdx P Q H/\p∈E (v p):=let ⟨_,l,k⟩:=pb h;let pp:=r.trans_le l;⟨mi (floor_mono (M (lL r l) Y)) (floor_mono (M (lL pp k) Y)),mf h ⟨B (eL.2 ((dI z).2 (by rw[mC];exact fl (mul_nonneg Y (log_nonneg C))))) (eG pp),(eG pp).symm.trans_lt (exp_lt_exp.2 ((lt_div_iff₀ z).2 (by push_cast;rw[mC];exact lt_floor_add_one _)))⟩⟩;have ve {k p}(h:p∈E k):v p=k:=(floor_eq_iff (mul_nonneg Y (log_nonneg (U (pb (G h)).2.1)))).2 ⟨by rw[mC];exact (dI z).1 (el (J h).1),by rw[mC];exact (lt_div_iff₀ z).1 (by have t:=lT (D (J (G h)).pos) (J h).2;rwa[lE,cast_add,c1] at t)⟩;have pu {p}(h:p∈A):(p:R)<exp (1/H)*mrLv H (v p):=(J (vk h).2).2.trans_eq (by dsimp[mrLv];rw[<-exp_add,<-add_div];push_cast;rw[add_comm]);let a n:K:=∑p∈Bp n,if S_rem (n/p) then f n/L (n/p) else 0;let b n:K:=if n<=2*X/\S_set n then f n else 0;let d n:=b n-a n
 rw[iC λt _=>cA (‖·‖^2) (show _=dirPoly (λn=>d n/n) S (I*(t:K)) by
  rw[<-dirPoly_one_add d S (λ_ h=>iP h) t];dsimp[dirPoly,d];rw[sc λ_ _=>sub_mul _ _ _,sum_sub_distrib];congr 1
  . dsimp[mrFpoly,dirPoly,b];rw[<-sum_subset (Ioc_subset_Ioc_right h2) λn h k=>by simp[show ¬n<=2*X from λm=>k (mo (i1 h) m)]];exact sc λn h=>by simp[i2 h]
  . let z m n:K:=(if S_rem m then f n/L m else 0)*cW n t;rw[sc λk _=>show _=∑p∈E k,∑m∈N (v p),z m (m*p) by dsimp[mrQpoly,mrRpoly,dirPoly,N,L,o,z];rw[sM];exact sc λp h=>by rw[mS,ve h];exact sc λm _=>by rw[cm,hf_mul m p (J (G h))];split_ifs<;>ring,<-sum_biUnion (λ_ _ _ _ n=>disjoint_left.2 λ_ a b=>n ((ve a).symm.trans (ve b))),show (mrIdx P Q H).biUnion E=A by ext p;rw[bi];exact ⟨λ⟨_,_,h⟩=>G h,λh=>⟨v p,vk h⟩⟩,sc λp h=>show _=∑n∈S,if p∣n/\n/p∈N (v p) then z (n/p) n else 0 by
     have pp:=(J h).pos;have l:0 < mrLv H (v p):=eP _;have md m:=Nat.mul_div_cancel m pp;rw[<-sum_filter];refine sum_bij (λm _=>m*p) (λm hm=>mf (mo (F (((div_lt_iff₀ l).1 (fL (i1 hm))).trans_le (M (J (vk h).2).1 Y))) (lf (by push_cast;nlinarith only[(lI l).1 (W (cl.2 (i2 hm)) (fl Y)),M (pu h).le (cn m),eP (1/H)]))) ⟨dvd_mul_left p m,by rwa[md m]⟩) (λ_ _ _ _ k=>mul_right_cancel₀ pp.ne' k) (λn hn=>⟨n/p,(J hn).2,dM (J hn).1⟩) (λm _=>by rw[md m]),sum_comm];exact sc λn _=>by dsimp[a,Bp,z];rw[sM,<-sum_filter])]
 have db n:‖d n‖<=2:=W (norm_sub_le _ _) (B (al (b:=1) (d:=1) (by dsimp[b];split_ifs;exact hf_bd n;simp) (W (ns _ _) (W (sl (g:=λ_=>1/(o n:R)) λp h=>by
  have t:=m_ h;split_ifs;. rw[nD,cN];exact W (dR (hf_bd n) Y) (od (D (card_pos.2 ⟨p,mf t.1 t.2.1⟩)) (F (W (cL (fd t.1 t.2.1)) (card_insert_le _ _))))
  . simp) (by rw[sum_const,nI,mul_one_div];exact div_le_one_of_le₀ (cl.2 (cL λp h=>mf (G h) (m_ h).2.1)) Y)))) n_)
 let g:=Ioc X ⌊exp (1/H)*(X:R)⌋₊;let j:=Ioc (2*X) u;let w:=i.filter (λn=>∃p∈A,p^2∣n);let y:=i.filter (λn=>S_set n/\o n=0);have sp n (hn:n∈S)(h1:n∉g)(h2:n∉j)(h3:n∉w)(hr:n∉y):d n=0:=by
  have n2:n<=2*X:=not_lt.1 λh=>h2 (mo h (i2 hn));have hI:=mo (i1 hn) n2;have nX:=fL (not_le.1 λh=>h1 (mo (i1 hn) h));let k0:=A.filter (·∣n);have fe:Bp n=k0:=filter_congr λp h=>⟨And.left,λd=>⟨d,by have pp:=(J h).pos;have l:0 < mrLv H (v p):=eP _;have dc:=cast_div d (D pp).ne';exact mo ((floor_lt Y).2 (by rw[dc,div_lt_div_iff₀ l (D pp)];exact U2 (mul_lt_mul_of_pos_left (pu h) x) (mul_lt_mul_of_pos_right nX l))) (lf (by rw[dc,dD (D pp) l];gcongr;exact F n2;exact (J (vk h).2).1))⟩⟩;have hf {p}(h:p∈k0):S_set n↔S_rem (n/p):=(by let ⟨a,b⟩:=m_ h;have ⟨z,l,r⟩:=pb a;simpa[dM b] using hS_iff p (n/p) z l r);dsimp[d,b,a];rw[fe];by_cases s:S_set n
  . have o1:o n≠0:=λh=>hr (mf hI ⟨s,h⟩);rw[if_pos ⟨n2,s⟩,sc λp h=>?_];. rw[sum_const,nI,mul_div_cancel₀ _ (cast_ne_zero.2 o1),sub_self]
    rw[if_pos ((hf h).1 s)];congr 1;dsimp[L,o,omegaPQ];exact_mod_cast (by dsimp[k0] at h ⊢;let ⟨a,b⟩:=m_ h;rw[Subset.antisymm (fd a b) (insert_subset h λq z=>let ⟨a',b'⟩:=m_ z;mf a' (b'.trans (div_dvd_of_dvd b))),card_insert_of_notMem (λ(k:p∈A.filter (·∣n/p))=>h3 (mf hI ⟨p,a,(sq p).symm▸dM b▸mul_dvd_mul_right (m_ k).2 p⟩))]:(A.filter (·∣n/p)).card+1=k0.card)
  . rw[fN λh=>s h.2,zero_sub,neg_eq_zero];exact sum_eq_zero λp h=>fN λr=>s ((hf h).2 r)
 have s1:(g.card:R)<=2*(1/H*X):=(by rw[card_Ioc,cS (lf (by nlinarith only[one_le_exp h0,x]))];nlinarith only[fl (Y:0<=exp (1/H)*X),e,x]);have s2:(j.card:R)<=4*(1/H*X):=(by rw[card_Ioc,cS h2];push_cast;nlinarith only[fl (Y:0<=2*exp (1/H)*X),e,x]);have s3:=W (F (W (cL (s:=w) λn h=>let ⟨p,hp,hd⟩:=J h;bi.2 ⟨p,hp,mf (G h) hd⟩) cB):(w.card:R)<=∑p∈A,((i.filter (p^2∣·)).card:R)) (W (B (sl (g:=λ(p:ℕ)=>2*(X:R)*(1/(p:R)^2)) λp hp=>W (cl.2 (W (W (cL (t:=(Ioc 0 (2*X/p^2)).image (·*p^2)) λn h=>mem_image.2 ⟨n/p^2,mo (Nat.div_pos (le_of_dvd (iP (G h)) (J h)) (pw (J hp).pos 2)) (Nat.div_le_div_right (i2 (G h))),dM (J h)⟩) card_image_le) (s_:(Ioc 0 (2*X/p^2)).card<=2*X/p^2))) (B cast_div_le (by push_cast;ring))) (mS _ _ _).symm) (B (M (q2 C) Y) (r_:2*(X:R)*(2/P)=4*(1/P*X))));let q:=S∩(g∪j∪w∪y);let l:=1/H+1/P+1/(X:R)+(y.card:R)/X;have s4:∑n∈S,‖d n/(n:K)‖^2<=(4/(X:R)^2)*(6*X*l):=by
  rw[<-sum_subset (s₁:=q) inter_subset_left λn h b=>by simp only[q,mem_inter,mem_union,not_and,not_or] at b;have k:=b h;simp[sp n h k.1.1.1 k.1.1.2 k.1.2 k.2]];have cb:(q.card:R)<=6*X*l:=(by have h1:(q.card:R)<=g.card+j.card+w.card+y.card:=F (W (cL inter_subset_right) (W (cP _ _) (al (W (cP _ _) (al (cP _ _) lR)) lR)));rw[show 6*(X:R)*l=6*(1/H*X)+6*(1/P*X)+6+6*y.card by dsimp[l];field_simp[x.ne']];linarith[h1,s1,s2,s3,cn y.card,(Y:0<=1/P*X)]);exact W (sl (g:=λ_=>4/(X:R)^2) λn h=>by rw[nD,cN,div_pow];gcongr;exact B (pL Y (db n) 2) n_;exact F (i1 (mem_inter.1 h).1).le) (by rw[sum_const,nI,mC];gcongr)
 exact W (cont_mvt (λn=>d n/n) O (λn h=>mi (iP h) (W (i2 h) h4)) hT) (W (M s4 Y) (eT (by push_cast;field_simp[x.ne'];ring:_=(96*(T/X)+4608)*l) (by nlinarith only[(Y:0<=l),(Y:0<=T/X)])))
theorem prime_power_moment {Y₁ ℓ N_lo N_hi : ℕ} (hY₁ : 2 ≤ Y₁) (hℓ : 1 ≤ ℓ) (hN_lo : 1 ≤ N_lo) (hN_le : N_lo ≤ N_hi) {P_set M_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime ∧ Y₁ ≤ p ∧ p ≤ 2 * Y₁) (hM : ∀ m ∈ M_set, 1 ≤ m) (hprod : ∀ (pt : Fin ℓ → ℕ), (∀ i, pt i ∈ P_set) → ∀ m ∈ M_set, (∏ i, pt i) * m ∈ Finset.Icc N_lo N_hi) (b c : ℕ → ℂ) (hb : ∀ p ∈ P_set, ‖b p‖ ≤ 1) (hc : ∀ m ∈ M_set, ‖c m‖ ≤ 1) {T : ℝ} (hT : 0 < T) : ∫ t in (-T)..T, ‖(EDP.M04.dirPoly b P_set (1 + Complex.I * (t : ℂ))) ^ ℓ * EDP.M04.dirPoly c M_set (1 + Complex.I * (t : ℂ))‖ ^ 2 ≤ 16 * Real.exp 120 * ((ℓ.factorial : ℝ) ^ 2) * (T / (N_lo : ℝ) + 12 * (N_hi : ℝ) / (N_lo : ℝ)) := by
 classical
 let a:=N_lo;have o:1<=a:=hN_lo;let g:=gRestr Y₁;let L:=ℓ.factorial;let Q:=fI (λ_:Fin ℓ=>P_set);let S:=Icc a N_hi;let d n:K:=∑x∈(Q×ˢM_set).filter (λx=>(∏i,x.1 i)*x.2=n),(∏i,b (x.1 i))*c x.2
 have h1 n (hn:n∈S):‖d n‖<=(L:R)*g n:=by
  let A:=(Q×ˢM_set).filter (λx=>(∏i,x.1 i)*x.2=n);let E:=n.divisors.filter (λk=>∀p∈pf k,Y₁<=p/\p<=2*Y₁);have H:=W o (V hn);have u1:A⊆E.biUnion (λk=>A.filter (λx=>∏i,x.1 i=k)):=λx h=>bi.2 ⟨∏i,x.1 i,mf (dF.2 ⟨⟨x.2,(J h).symm⟩,n0 H⟩) λp hp=>by obtain ⟨i,_,hi⟩:=dp (pP hp) (pD hp);have z:=hP _ (mp.1 (mP.1 (G h)).1 i);rw[(pE (pP hp) z.1).1 hi];exact z.2,mf h rfl⟩;have u2 k (hk:k∈E):(A.filter (λx=>∏i,x.1 i=k)).card<=L:=W (W (cL (t:=(Q.filter (λf=>∏i,f i=k)).image (λf=>(f,n/k))) λx h=>by have ⟨a,b⟩:=m_ h;exact mem_image.2 ⟨x.1,mf (mP.1 (G a)).1 b,Prod.ext rfl (eQ (pos_of_mem_divisors (G hk)).ne' (b▸(m_ a).2)).symm⟩) card_image_le) (cp P_set (λp h=>(hP p h).1) ℓ k)
  have u3:(E.card:R)<=g n:=by
   let P:=(pf n).filter (λp=>Y₁<=p/\p<=2*Y₁);have ⟨m,ha,hb,q1,q2⟩:=sp P (n0 H);rw[show g n=((∏p∈P,(fc n p+1):ℕ):R) by simp[g,gRestr,P,prod_filter]]
   exact_mod_cast W (cL (s:=E) λk h=>dF.2 ⟨dv (ck (pos_of_mem_divisors (G h)).ne' (n0 hb) (λp q=>mf (mF.2 ⟨pP q,(pD q).trans (dF.1 (G h)).1,n0 H⟩) (J h p q)) q2) (m.symm▸(dF.1 (G h)).1),n0 ha⟩) (eT (Nat.card_divisors (n0 ha)) (W (prod_le_prod' λp _=>al ((factorization_le_iff_dvd (n0 ha) (n0 H)).2 ⟨_,m.symm⟩ p) lR) (prod_le_prod_of_subset_of_one_le' q1 λ_ _ _=>O)))
  exact W (W (B (W (ns _ _) (sl (g:=λ_=>(1:R)) λx h=>by have hp:=mP.1 (G h);rw[nM,norm_prod];exact mul_le_one₀ (prod_le_one (λ_ _=>Y) λi _=>hb _ (mp.1 hp.1 i)) Y (hc _ hp.2))) (by simp[A]:_=(A.card:R))) (F (W (cL u1) (W cB (W (sl (g:=λ_=>L) u2) (by rw[sum_const,smul_eq_mul,mC])))))) (M u3 Y)
 have h2:∑n∈S,(g n)^2/(n:R)^2<=4*exp 120/a:=by
  let q n:=Nat.log 2 (n/a);rw[<-sF (g:=q) (t:=range (Nat.log 2 N_hi+1)) λn h=>mem_range.2 (lt_succ_of_le (log_mono_right (W (Nat.div_le_self n a) (v2 h))))];refine W (sl (g:=λk=>(2*exp 120/a)*(1/2:R)^k) λk _=>?_) (by rw[<-mS];exact B (M (by simpa using sg (n_:(0:R)<=1/2) n_ _) Y) r_);have h1 {n}(h:n∈S.filter (q ·=k)):2^k*a<=n/\n<=2^(k+1)*a:=(by have:=Nat.div_pos (V (G h)) o;rw[<-J h];exact ⟨W (mul_le_mul_right a (pow_log_le_self 2 O)) (div_mul_le_self n a),W (U (lt_div_mul_add (a:=n) o):n<(n/a+1)*a).le (mul_le_mul_right a (lt_pow_succ_log_self O (n/a)))⟩);exact B (W (B (sl (g:=λn=>(g n)^2/((2^k*a:ℕ):R)^2) λn h=>by gcongr;exact F (h1 h).1) (sum_div _ _ _).symm) (dR (W (ss (λn h=>mi (W o (V (G h))) (h1 h).2) λ_ _ _=>Y) (sum_div_sq_restricted_le (M:=2^(k+1)*a) hY₁)) Y)) (by push_cast;rw[pow_succ,oD,inv_pow];field_simp[(D o).ne',(pw z2 k).ne'])
 rw[iC λt _=>cA (‖·‖^2) (show _=dirPoly (λn=>d n/n) S (I*(t:K)) by
  rw[<-dirPoly_one_add d S (λ_ h=>W o (V h)) t];dsimp[dirPoly];rw[sum_pow',sM];trans ∑x∈Q×ˢM_set,((∏i,b (x.1 i))*c x.2)*cW ((∏i,x.1 i)*x.2) t
  . rw[sum_product];exact sc λf _=>by rw[mS];exact sc λm _=>by have e (s:Finset (Fin ℓ)):cW (∏i∈s,f i) t=∏i∈s,cW (f i) t:=s.induction_on (by simp[cW]) (λa s h k=>by rw[prod_insert h,prod_insert h,cm,k]);rw[cm,e univ,prod_mul_distrib];ring
  . rw[<-sF (g:=λx:(Fin ℓ->ℕ)×ℕ=>(∏i,x.1 i)*x.2) (t:=S) λx h=>hprod x.1 (mp.1 (mP.1 h).1) x.2 (mP.1 h).2];exact sc λn _=>by dsimp[d];rw[sM];exact sc λx h=>by rw[J h])]
 exact W (cont_mvt (λn=>d n/n) (W o hN_le) (Icc_subset_Icc_left o) hT) (B (M (W (B (sl λn h=>by rw[nD,cN,div_pow,<-mA,<-mul_pow];gcongr;exact h1 n h) (mS _ _ _).symm) (M h2 Y)) Y) (by dsimp[a,L];field_simp[(D o).ne'];ring))
def exclHom (E : ℕ → Prop) [DecidablePred E] : ℕ →*₀ ℂ where
 toFun n := if n = 0 then 0 else if ∀ p ∈ n.primeFactors, ¬ E p then 1 else 0
 map_zero' := s_
 map_one' := s_
 map_mul' a b := by by_cases p:a=0;. simp[p];;by_cases q:b=0;. simp[q];;simp only[mul_ne_zero p q,p,q,↓reduceIte,primeFactors_mul p q,mem_union,or_imp,forall_and];split_ifs<;>simp_all
lemma norm_exclHom_le_one (E : ℕ → Prop) [DecidablePred E] (n : ℕ) : ‖exclHom E n‖ ≤ 1 := by change ‖if n=0 then (0:K) else if ∀p∈pf n,¬E p then 1 else 0‖<=1;split_ifs<;>simp
lemma inS_incl_excl (P₁ Q₁ X₀ : ℝ) {M_set : Finset ℕ} (hM : ∀ m ∈ M_set, 1 ≤ m) (a : ℕ → ℂ) :
 letI := Classical.decPred (inS P₁ Q₁ X₀)
 ∑ m ∈ M_set, (if inS P₁ Q₁ X₀ m then a m else 0) = ∑ J_sub ∈ (Finset.Icc 1 (mrJ Q₁ X₀)).powerset, ((-1 : ℂ) ^ J_sub.card) * ∑ m ∈ M_set, (letI := Classical.decPred (fun p : ℕ => ∃ j ∈ J_sub, mrP P₁ Q₁ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ Q₁ j)
  exclHom (fun p : ℕ => ∃ j ∈ J_sub, mrP P₁ Q₁ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ Q₁ j) m) * a m := by
 classical
 let Js:=Icc 1 (mrJ Q₁ X₀);let Ij j (p:ℕ):=mrP P₁ Q₁ j<=(p:R)/\(p:R)<=mrQ Q₁ j;let Ep (s:Finset ℕ) p:=∃j∈s,Ij j p;have hi m (hm:m∈M_set):(if inS P₁ Q₁ X₀ m then (1:K) else 0)=∑s∈Js.powerset,((-1:K)^s.card)*(letI:=Classical.decPred (Ep s);exclHom (Ep s) m):=by
  have z:=n0 (hM m hm);let g j:K:=if ∀p∈pf m,¬Ij j p then 1 else 0;trans ∏j∈Js,(-g j+1)
  . split_ifs with hS
    . exact (prod_eq_one λj h=>by obtain ⟨p,hp,hd,hl,hh⟩:=hS j h;dsimp[g];rw[fN λk=>k p (mF.2 ⟨hp,hd,z⟩) ⟨hl,hh⟩];ring).symm
    . dsimp[inS] at hS;push Not at hS;obtain ⟨j,h,no⟩:=hS;exact (prod_eq_zero h (by dsimp[g];rw[if_pos λp hp k=>not_le.2 (no p (pP hp) (pD hp) k.1) k.2];ring)).symm
  . rw[prod_add];simp only[prod_const_one,mul_one,prod_neg];refine sc λs _=>cA _ ?_;simp only[exclHom,mW,Zm,fN z];split_ifs with ha
    . exact prod_eq_one λj h=>by dsimp[g];rw[if_pos λp hp k=>ha p hp ⟨j,h,k⟩]
    . push Not at ha;obtain ⟨p,hp,j,h,hl,hh⟩:=ha;exact prod_eq_zero h (by dsimp[g];rw[fN λk=>k p hp ⟨hl,hh⟩])
 rw[sc λm hm=>by rw[<-boole_mul,hi m hm]];simp_rw[sM,mul_assoc];rw[sum_comm];exact sc λ_ _=>(mS _ _ _).symm
theorem halasz_weighted_liouville : ∃ C > 0, ∀ (Q_mod : ℕ), 1 ≤ Q_mod → ∃ X₀ : ℕ, 1000 ≤ X₀ ∧ ∀ {X N : ℕ}, X₀ ≤ X → (X : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) → N ≤ 2 * X → ∀ {q : ℕ}, 1 ≤ q → q ≤ Q_mod → ∀ (χ : DirichletCharacter ℂ q), ∀ (E : ℕ → Prop) [DecidablePred E], ∀ {P Q : ℝ}, Real.exp 10 ≤ P → P ≤ Q → Q ≤ Real.exp (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))) → Real.log Q / Real.log P ≤ (Real.log (X : ℝ)) ^ (1 / 200 : ℝ) → ∀ {t : ℝ}, |t| ≤ (X : ℝ) → ‖∑ n ∈ Finset.Icc N (2 * N), exclHom E n * (ArithmeticFunction.liouville n : ℂ) * star (χ n) / ((omegaPQ P Q n + 1 : ℕ) : ℂ) * ((n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))))‖ ≤ C * (Real.log Q / Real.log P) * (Real.log (X : ℝ)) ^ (-(1 / 480 : ℝ)) := by
 classical
 obtain ⟨z,z1,hH⟩:=halasz_dyadic_sum;let Co:R:=exp 29*(z*3+16)+5*exp 1485;refine ⟨Co,Y,λQm hQm=>?_⟩;obtain ⟨Xn,hn⟩:=liouville_nonpretentious_loglog Qm hQm;refine ⟨max (max Xn 1000) ⌈exp (exp (10^5:R))⌉₊,W (le_max_right _ _) (le_max_left _ _),λ{X N}hX hNl hNh {q}hq hqQ χ Ep _ {P Q}hP hPQ hQh hQP {t}ht=>?_⟩;have ⟨⟨Xn,X1⟩,b'⟩:=(max_le_iff.1 hX).imp_left max_le_iff.1;have bX:=W (lc _) (cl.2 b');let L:=log (X:R);let b:=L^(-(1/480:R));let r:=log Q/log P;have o:0<(X:R):=D;have lX:=el bX;have ll:=el lX;have L1:1000<=L:=(by dsimp[L];exact U (ae (10^5:R)));have L1_:1<=L:=C;have s:0<L:=C;have Np:0<N:=F (zero_lt_one.trans ((one_lt_rpow Nc n_).trans_le hNl));have P0:=W (W (n_:(100:R)<=2^10) (by simpa using e2 10)) hP;have lP:=el hP;have lQ:=W lP (lL C hPQ);let A:=Pa P Q;let a1 n:=∏p∈(pf n).filter (·∈A),p^fc n p;let a2 n:=∏p∈(pf n).filter (·∉A),p^fc n p;let mk (E0:ℕ->Prop)[Dp E0]:ℕ→*₀ K:={toFun:=λn=>exclHom E0 n*(lv n:K)*star (χ n),map_zero':=s_,map_one':=by simp[liouville_apply],map_mul':=λa b=>by simp[liouville_apply_mul];ring};have gb (E0:ℕ->Prop)[Dp E0] n:‖mk E0 n‖<=1:=(by simp only[mk,mW,Zm,nM,norm_star];exact b2 (b2 (norm_exclHom_le_one E0 n) Y (lb n)) Y (χ.norm_le_one _));let g:=mk Ep;let E' p:=Ep p\/p∈A;let g':=mk E';let f n:K:=g n/((omegaPQ P Q n+1:ℕ):K)*cW n t;let w n:K:=g' n*cW n t;let c0:=⌊(X:R)^(1/2:R)⌋₊;let In:=Icc N (2*N);let M1:=In.filter (a1 ·<=c0);let M2:=In.filter (¬a1 ·<=c0);let S:=(Icc 1 c0).filter (pf ·⊆A);let j (u:ℕ):=Icc ⌈(N:R)/u⌉₊ ⌊2*(N:R)/u⌋₊;have nO {n}(h:0<n):‖f n‖<=1/n:=(by dsimp[f];rw[nM,nD,cN,wn h];exact b2 ((div_le_one D).2 (W (gb Ep n) Nc)) Y lR);have h2 {k:ℕ}(h:(k:R)<=P/2){p}(x:p∈A):(k:R)/p<=1/2:=(by have:=(pb x).2.1;rw[dD C z2];linarith)
 have sA:∑p∈A,(1:R)/p<=log r+28:=by
  have c:100<=⌈P⌉₊:=F (W P0 (lc P));let a:=⌈P⌉₊-1;let d:=⌊Q⌋₊;by_cases h:⌈P⌉₊<=d
  . have h1:log P/2<=log a:=(by have t:=lL C (by dsimp[a];rw[cS O,c1];exact U (lc P):P/2<=a);rw[log_div C z2.ne'] at t;exact U l2);rw[show A=(Ioc a d).filter Z by dsimp[A,Pa,a,d];rw[<-Icc_add_one_left_eq_Ioc,Nat.sub_add_cancel O]];exact U2 (m2 (a:=a) (b:=d) O O) (W (lL (dP (lp Nc) (lp Nc)) (B (div_le_div₀ C (lL (D (n:=d)) (fl C)) C h1) (by dsimp[r];ring:_=2*r))) (by rw[log_mul z2.ne' (dP C C).ne'];exact U l2:_<=log r+3))
  . dsimp[d] at h;simp[A,Pa,Icc_eq_empty h];exact U (log_nonneg ((one_le_div C).2 (lL C hPQ)))
 have pB (k:ℕ)(hP2:(k:R)<=P/2):∏p∈A,(1-(k:R)/p)⁻¹<=exp (28*k+k^2)*r^k:=by refine W (pI (g:=λ(p:ℕ)=>exp ((k:R)/p+2*((k:R)/p)^2)) (λ_ x=>inv_nonneg.2 (U (h2 hP2 x))) λp x=>by have:=h2 hP2 x;exact (inv_le_iff_one_le_mul₀ C).2 (W (by nlinarith only[this,sq_nonneg ((k:R)/p)]) (mR (ae _) C))) ?_;rw[<-exp_sum,sum_add_distrib];simp_rw[div_eq_mul_inv,mul_pow,inv_pow,<-mul_assoc,<-mS,<-oD];have h1:2*(k:R)^2*∑p∈A,(1:R)/(p:R)^2<=(k:R)^2:=W (M (q2 (C:2<=P)) Y) (eT (r_:_=(4/P)*(k:R)^2) (b2 ((dI C).2 C) Y lR));exact B (eL.2 (by nlinarith only[sA,h1,cn k]:_<=k*log r+(28*k+k^2))) (by rw[exp_add,mC (k:R),<-rD Y,rN,mC])
 have h3:‖∑n∈M2,f n‖<=5*exp 1485*r*b:=W (W (ns _ _) (sl λn h=>nO (W Np (V (G h))))) (by
  let H:=(Ioc c0 (2*N)).filter (pf ·⊆A);have E {n}(h:n∈M2):=sp A (n0 (W Np (V (G h))));trans (∑m∈H,(1:R)/m)*∑k∈Icc 1 (2*N),(1:R)/k
  . rw[sum_mul_sum,<-sum_product',sc (g:=λn=>(1:R)/a1 n*(1/a2 n)) λn h=>by symm;rw[one_div_mul_one_div,<-cast_mul,(E h).1],<-sum_image (f:=λp:ℕ×ℕ=>(1:R)/p.1*(1/p.2)) (g:=λn=>(a1 n,a2 n)) (λa ha b hb e=>by dsimp only[a1,a2] at e;rcases Prod.mk.inj e with ⟨e1,e2⟩;rw[<-(E ha).1,<-(E hb).1,e1,e2])];exact ss (image_subset_iff.2 λn h=>by let ⟨i,j⟩:=m_ h;have ⟨m,ha,hb,q1,_⟩:=E h;exact mP.2 ⟨mf (mo (not_le.1 j) (W (B (Nat.le_mul_of_pos_right _ hb) m) (v2 i))) q1,mi hb (W (B (Nat.le_mul_of_pos_left _ ha) m) (v2 i))⟩) λ_ _ _=>Y
  let a:R:=3/log Q;have ap:0<a:=Y;have v:0<=∏p∈A,(1-(27:R)/p)⁻¹:=prod_nonneg λ_ x=>inv_nonneg.2 (U (h2 (k:=27) C x));trans (((X:R)^(1/2:R))^(-a)*∏p∈A,(1-(27:R)/p)⁻¹)*(5*L)
  . refine mm ?_ ?_ (sum_nonneg λ_ _=>Y) (mul_nonneg Y v)
    . exact W (B (sl λm h=>by rw[oD,<-r1,(r_:(-1:R)=-a+(a-1)),rpow_add (D (iP (G h)))];exact mR (rpow_le_rpow_of_nonpos Y (fL (i1 (G h))).le C) Y) (mS _ _ _).symm) (M (sm (λ_ h=>mi (iP (G h)) (i2 (G h))) (λ_ h=>(m_ h).2) (a-1) (λp=>(27:R)/p) (λ_ x=>U (h2 (k:=27) C x)) λp x=>by rw[rpow_sub_one (D (J x).pos).ne'];exact dR (W (rL Y (pb x).2.2 ap.le) (by rw[rD C,mul_div_cancel₀ 3 C];exact W (by simpa using e3 3) n_)) Y) Y)
    . have h1:=sum_inv_Icc_le_log (a:=1) (b:=2*N) lR O;simp only[c1,div_one] at h1;have h4:=B (lL (D (n:=2*N)) (cl.2 (O:2*N<=4*X))) (by push_cast;exact log_mul n_ o.ne');dsimp[L] at L1 ⊢;linarith only[h1,h4,ls (n_:(0:R)<4),L1]
  trans (L^(-(3/2:R))*(exp 1485*r^27))*(5*L)
  . refine mR (mm ?_ (by simpa[(n_:(28:R)*27+27^2=1485)] using pB 27 C) v Y) Y;rw[<-rM o.le,rD o,rD s];apply eL.2;dsimp[a,L] at *;have:=(lI C).1 (B (lL (C:0<Q) hQh) (lE _));refine le_of_mul_le_mul_right ?_ (C:0<log Q);field_simp[(C:log Q≠0)];linarith only[this]
  exact eT (r_:_=5*exp 1485*r*(L^(-(3/2:R))*r^26*L)) (M (W (B (mR (M (pL Y hQP 26) Y) s.le) (by rw[<-rN,<-rM s.le,<-rpow_add s,<-rpow_add_one s.ne'];congr 1;norm_num:_=L^(-(3/2:R)+26/200+1))) (rE L1_ n_)) Y))
 have hG:∑n∈M1,f n=∑u∈S,f u*∑v∈j u,w v:=by
  rw[<-sF (g:=a1) (t:=S) λn h=>by let ⟨i,j⟩:=m_ h;have ⟨_,ha,_,q1,_⟩:=sp A (n0 (W Np (V i)));exact mf (mi ha j) q1];refine sc λu hu=>?_;have ⟨i,e⟩:=m_ hu;have a:=V i;have c:=n0 a;let p v:=∀q∈pf v,q∉A;have h0 {v}(h:v∈j u):v≠0:=n0 (W (ceil_pos.2 (dP (D Np) (D a))) (V h));have hE {v}(hv:v≠0):exclHom E' v=if p v then exclHom Ep v else 0:=(by simp only[exclHom,mW,Zm,fN hv,p,E',not_or,forall_and];split_ifs<;>tauto);have hj v:v∈j u↔u*v∈In:=(by simp only[j,In,mem_Icc,ceil_le,le_floor_iff (Y:0<=2*(N:R)/u),dI (D a),lI (D a)];rw[mC (v:R)];exact_mod_cast Iff.rfl);symm;rw[mS,<-sum_filter_of_ne (p:=p) λv hv h=>by_contra λk=>h (by dsimp[w,g',mk];rw[hE (h0 hv),fN k];simp)];refine sum_bij (λv _=>u*v) ?_ (λ_ _ _ _ e=>mul_left_cancel₀ c e) ?_ ?_
  . intro v hw;have ⟨x,y⟩:=m_ hw;have hv:=h0 x;have ⟨m,ha,hb,q1,q2⟩:=sp A (mul_ne_zero c hv);have k:a1 (u*v)=u:=dvd_antisymm (dv (ck (n0 ha) hv q1 y) ⟨a2 (u*v),m.symm⟩) (dv (ck c (n0 hb) e q2) ⟨v,m⟩);exact mf (mf ((hj v).1 x) (k.symm▸v2 i)) k
  . intro n hn;have ⟨a,e⟩:=m_ hn;have ⟨m,_,_,_,q2⟩:=sp A (n0 (W Np (V (G a))));dsimp only[a1] at e;rw[e] at m;exact ⟨a2 n,mf ((hj _).2 (m.symm▸G a)) q2,m⟩
  . intro v hw;have ⟨x,y⟩:=m_ hw;dsimp[f,w];rw[show omegaPQ P Q (u*v)=omegaPQ P Q u from cA card (filter_congr (s:=A) λp h=>⟨λd=>rr ((J h).dvd_mul.1 d) λk=>y p (mF.2 ⟨J h,k,h0 x⟩) h,λd=>dL d v⟩),show g' v=g v by dsimp[g',g,mk];rw[hE (h0 x),if_pos y],cm,map_mul g];ring
 let T:=L^(1/16:R);let Mv:=0.014*log L;have T2:=rg z2.le (O:0<16) (by simpa using W (e2 16) (W (eL.2 n_) lX));have TX:=W (B (rE L1_ (n_:(1/16:R)<=1)) (rpow_one _)) (ls o);have h6:=rg n_ (O:0<4) (W (n_:(200:R)^4<=2^31) (W (e2 31) (W (eL.2 n_) (W lX (ls o)))));have p1:(exp (-Mv)+1/T)^(1/6:R)<=b:=(by have h1 (a:R)(ha:a<=-(1/80)*log L-log 2):exp a<=L^(-(1/80:R))/2:=(by rw[lI z2,<-eG z2,<-exp_add,rD s];exact eL.2 (by linarith only[ha]));exact B (rL Y (B (al (h1 (-Mv) (by dsimp[Mv];linarith only[l2,ll])) (eT (by rw[oD,<-rpow_neg s.le,rD s];congr 1;ring:1/T=exp (-(1/16)*log L)) (h1 _ (by linarith only[l2,ll])))) (add_halves _)) n_) (by rw[<-rM s.le];congr 1;norm_num))
 have h4 u (hu:u∈S):‖∑v∈j u,w v‖<=(z*3+16)*b:=by
  have i:=V (G hu);let x:=(N:R)/u;let k:=⌊x⌋₊;have l:=lt_floor_add_one x;have Kg:(X:R)^(1/4:R)/2<=k:=(by have h14:(X:R)^(1/4:R)<=x:=(lI (D i)).2 (W (B (M (W (F (v2 (G hu))) (fl Y)) Y) (by rw[<-rpow_add o];norm_num)) hNl);linarith only[h6,l,h14]);have K1:100<=k:=F (by linarith only[Kg,h6]:(100:R)<=k);have K2:=W (F (W (fl Y) (div_le_self (cn N) (F i:(1:R)<=u))):k<=N) hNh;have lK:(1/8:R)*L<=log k:=(by have t:=lL Y Kg;rw[log_div C z2.ne',log_rpow o] at t;linarith only[t,l2,L1]);have lpK:0<log k:=lt_of_lt_of_le Y lK;have p {a}(h:k<=a):‖w a‖<=1/k:=(by dsimp[w];rw[nM,wn O];exact b2 (gb E' a) Y (od D (F h)));set c:=⌈x⌉₊;set d:=⌊2*(N:R)/u⌋₊;have hx:2*(N:R)/u=2*x:=mA 2 (N:R) u;have:=floor_le_ceil x;have:c<=k+1:=ceil_le.2 (F l.le);have:2*k<=d:=lf (by push_cast;rw[hx];linarith only[fl (Y:0<=x)]);have:=(floor_lt Y).2 (by push_cast;rw[hx];linarith only[l]:2*(N:R)/u<((2*k+2:ℕ):R));have s1:‖∑m∈Icc c d,w m‖<=‖∑m∈Icc k d,w m‖+1/k:=(O:c=k\/c=k+1).elim (λh=>h▸lA Y) λh=>W (by simpa using norm_sub_le (w k+∑m∈Icc c d,w m) (w k)) (al (by rw[h,<-sum_insert (by simp),insert_Icc_add_one_left_eq_Icc O]) (p lR));have s2:‖∑m∈Icc k d,w m‖<=‖∑m∈Icc k (2*k),w m‖+1/k:=(O:d=2*k\/d=2*k+1).elim (λh=>h▸lA Y) λh=>by rw[h,sum_Icc_succ_top O];exact W (norm_add_le _ _) (al lR (p O))
  have HK:=hH g' (gb E') K1 (t:=t) (M:=Mv) T2 (mul_nonneg n_ (log_nonneg L1_)) λy hy=>by
   let f0 n:K:=(lv n:K)*star (χ n);let e (n:ℕ):K:=(n:K)^(I*(y:K));let v n:K:=if n=0 then 0 else e n;have hr {p}(hp:Z p):|(f0 p*star (e p)).re|<=1:=W (Complex.abs_re_le_norm _) (by simp only[f0,e,nM,norm_star,cnP hp.pos,(s_:(I*(y:K)).re=0),rpow_zero,mul_one];exact b2 (lb p) Y (χ.norm_le_one _))
   have hM:pretDistSq f0 e (2*X)<=2*pretDistSq g' v k+82:=by
    unfold pretDistSq;rw[<-sum_sdiff (λp h=>mU.2 ⟨W (mU.1 h).1 K2,(mU.1 h).2⟩),add_comm];refine al ?_ ?_
    . rw[mS];exact sl λp h=>by have z:=(mU.1 h).2;have t0:=abs_le.1 (hr z);rw[<-mA];refine dR ?_ Y;simp only[g',mk,f0,v,exclHom,mW,Zm,fN z.ne_zero] at t0 ⊢;split_ifs<;>simp only[zero_mul,one_mul,Complex.zero_re]<;>linarith only[t0.1,t0.2]
    . have t0:log (log ((2*X:ℕ):R)/log k)<=16:=W (ls (dP (lp Nc) lpK)) ((dI lpK).2 (by push_cast;rw[log_mul z2.ne' o.ne'];dsimp[L] at lK L1;linarith only[l2,lK,L1]));exact W (W (B (sl (g:=λ(p:ℕ)=>2*(1/(p:R))) λp h=>by rw[mul_one_div];exact dR (by linarith only[(abs_le.1 (hr (mU.1 (mem_sdiff.1 h).1).2)).1]) Y) (mS _ _ _).symm) (M (W (ss (t:=(Ioc k (2*X)).filter Z) (λp h=>by simp[mU] at h ⊢;exact ⟨⟨not_le.1 (h.2 · h.1.2),h.1.1⟩,h.1.2⟩) λ_ _ _=>Y) (m2 O K2)) Y)) (by linarith only[t0])
   have hll:=lL s (lL o (cl.2 (O:X<=2*X)));dsimp[Mv,L] at ll hll ⊢;linarith only[hM,ll,hll,hn (X:=2*X) O hq hqQ χ y (by rw[abs_le] at ht ⊢;push_cast;exact ⟨by linarith only[ht.1,hy.1,TX],by linarith only[ht.2,hy.2,TX]⟩)]
  change ‖∑m∈Icc k (2*k),w m‖<=_ at HK;have il:1/log k<=8*L^(-1:R):=B (od Y lK) (by rw[r1];field_simp);have p2:(1/log k)^(1/3:R)<=2*b:=W (rL Y il n_) (by rw[mul_rpow n_ Y,<-rM s.le,(by rw[(n_:(8:R)=2^(3:ℕ)),<-rN,<-rM z2.le];norm_num:(8:R)^(1/3:R)=2)];exact M (rE L1_ n_) Y);have k1:(1:R)/k<=8*b:=W (od lpK (ls (D (n:=k)))) (W il (M (rE L1_ (n_:(-1:R)<=-(1/480))) n_));exact B (W s1 (al (W s2 (al (W HK (M (al p1 p2) z1.le)) k1)) k1)) r_
 have h5:∑u∈S,(1:R)/u<=exp 29*r:=W (eT (sc λu _=>by rw[oD,r1]) (sm (filter_subset _ _) (λ_ h=>(m_ h).2) (-1) (λp=>(1:R)/p) (λ_ h=>U (h2 (k:=1) C h)) λp _=>by rw[r1,oD])) (by simpa[(n_:(28:R)+1=29)] using pB 1 C);exact W (eT (cA norm (sum_filter_add_sum_filter_not In (a1 ·<=c0) f).symm) (norm_add_le _ _)) (B (al (show ‖∑n∈M1,f n‖<=exp 29*(z*3+16)*r*b by rw[hG];exact W (W (ns _ _) (sl λu h=>W (nM _ _).le (mm (nO (V (G h))) (h4 u h) Y Y))) (by rw[<-sM];exact B (mR h5 Y) r_)) h3) (by dsimp[Co];ring))
end EDP.M05a
end
section
open Finset hiding pi
open Real MeasureTheory
open EDP.M05a (mrP mrQ mrP_one mrQ_one log_mrP_div_log_mrQ mrP_lt_mrQ mrP_strictMono mr_not_too_close mr_not_too_far mrJ mrJ_spec two_pow_mrJ_le mrP_last_ge inS inSj inS_mul_prime_iff inS_mul_large_prime_iff mrIdx mrLv mrPset mrMset omegaPQ mrQpoly mrRpoly mrFpoly ramare_decomp prime_power_moment exclHom norm_exclHom_le_one inS_incl_excl halasz_weighted_liouville)
open EDP.M04 (dirPoly WellSpaced dirPoly_one_add cont_mvt prime_large_values halasz_int_dyadic halasz_primes)
open Nat (cast_one cast_mul ceil_pos)
open scoped Real
open Complex (I norm_real ofReal_ne_zero norm_I)
namespace EDP.M05b
noncomputable section
namespace H
abbrev R:=ℝ
abbrev K:=ℂ
abbrev F:=Finset
abbrev DC:=DirichletCharacter K
abbrev DP:=@DecidablePred
abbrev cD:=@Classical.decPred
abbrev MS (s:Set R):=MeasurableSet s
abbrev Io (f:R->R) (s:Set R):=IntegrableOn f s volume
abbrev Ig {a} [NormedAddCommGroup a] (f:R->a):=Integrable f volume
abbrev Ct {c} [TopologicalSpace c] (f:R->c):=Continuous f
abbrev aM:=@Measurable.aestronglyMeasurable
abbrev aC:=@Continuous.aestronglyMeasurable
abbrev lv:=ArithmeticFunction.liouville
abbrev iS:=inS
abbrev Sc (a b:R):=Set.Icc a b
abbrev I1 (n:Nat):=Icc 1 n
abbrev I2 (X:Nat):=Ioc X (2*X)
abbrev I4 (X:Nat):=Ioc X (4*X)
abbrev fn (x:R):=⌊x⌋₊
abbrev cn (x:R):=⌈x⌉₊
abbrev Dp:=dirPoly
abbrev mP:=mrP
abbrev mQ:=mrQ
abbrev Ix:=mrIdx
abbrev Ps:=mrPset
abbrev Ms:=mrMset
abbrev Lv:=mrLv
abbrev wP:=omegaPQ
abbrev Qp:=mrQpoly
abbrev Rp:=mrRpoly
abbrev Fp:=mrFpoly
abbrev CE:=Complex.exp
abbrev iR:=@Set.inter_subset_right
abbrev k1:R:=1-1/2000
abbrev k2:R:=1/2000
abbrev k3:R:=1/3000
abbrev k0:R:=1/1000
abbrev k8:R:=1/480
abbrev k6:R:=0.86
abbrev kh:R:=1/2
abbrev kt:R:=1/3
abbrev k4:R:=1/4
abbrev k7:R:=7/60
abbrev k5:R:=7/5000
abbrev k10:R:=100
abbrev lt {q:Nat} (c:DC q) (n:Nat):K:=(lv n:K)*star (c n)
abbrev A (j:Nat):R:=41/200-1/(40*j)
abbrev Hj (P Q:R) (j:Nat):R:=j^2*P^k7/(log Q)^kt
abbrev PU (X:Nat):R:=exp ((log X)^k1)
abbrev QU (X:Nat):R:=exp (log X/log (log X))
abbrev HU (X:Nat):R:=(log X)^k2
abbrev eQ (P Q:R):R:=(log Q)^kt/P^k7
abbrev mI (P Q:R) (j:Nat):=Ix (mP P Q j) (mQ Q j) (Hj P Q j)
abbrev mQp (f:Nat->K) (P Q:R) (j:Nat):=Qp f (mP P Q j) (mQ Q j) (Hj P Q j)
abbrev mT (P Q:R) (j v:Nat):R:=exp (-A j*v/Hj P Q j)
abbrev mSm (f:Nat->K) (P Q:R) (j:Nat) (t:R):Prop:=∀v∈mI P Q j,‖mQp f P Q j v t‖<=mT P Q j v
abbrev mLg (f:Nat->K) (P Q:R) (j:Nat) (t:R):Prop:=∃r∈mI P Q j,mT P Q j r<‖mQp f P Q j r t‖
abbrev iU (X:Nat):=Ix (PU X) (QU X) (HU X)
abbrev qU (f:Nat->K) (X:Nat):=Qp f (PU X) (QU X) (HU X)
abbrev rU (f:Nat->K) (S:Nat->Prop) [DP S] (X:Nat):=Rp f S X (PU X) (QU X) (HU X)
abbrev HQ (X:Nat):R:=HU X*log (QU X)
abbrev MP (X:Nat) (Y P Q:R):Prop:=√X<=Y/\Y<=X/\exp 1000<=P/\P<Q/\4000*log (log Q)<=log P/\Q<=exp √(log Y)
abbrev D:=@le_trans
abbrev U {a} [Preorder a] {u v w:a} (h:u<=v) (e:v=w):=h.trans_eq e
abbrev V {a} [Preorder a] {u v w:a} (e:u=v) (h:v<=w):=e.trans_le h
abbrev r_:=@le_rfl
abbrev sl:=@sum_le_sum
abbrev sn:=@sum_nonneg
abbrev mU:=@mul_sum
abbrev cL:=@card_le_card
abbrev mn:=@mul_nonneg
abbrev dn:=@div_nonneg
abbrev mp:=@mul_pos
abbrev dp:=@div_pos
abbrev ltL:=@lt_of_lt_of_le
abbrev rA:=@rpow_add
abbrev rM:=@rpow_mul
abbrev rN:=@rpow_natCast
abbrev rNg:=@rpow_neg
abbrev rD:=@rpow_def_of_pos
abbrev eA:=@exp_add
abbrev eM:=@exp_nat_mul
abbrev eL:=@exp_log
abbrev lE:=@log_exp
abbrev lN:=@log_nonneg
abbrev l1:=@log_le_sub_one_of_pos
abbrev l2:=log_two_lt_d9
abbrev E1:=exp_one_lt_d9
abbrev sR:=@sqrt_eq_rpow
abbrev oP:=@one_le_pow₀
abbrev ae:=@add_one_le_exp
abbrev s0:=@sq_nonneg R _
abbrev Q0 {a} {f:a->R} (x:a):=s0 (f x)
abbrev p0:=@pow_nonneg
abbrev n0:=@norm_nonneg
abbrev nM:=@norm_mul
abbrev nD:=@norm_div
abbrev nR:=@Real.norm_of_nonneg
abbrev nS:=@norm_sum_le
abbrev mW:=@mul_pow
abbrev mC:=@mul_comm
abbrev mA:=@mul_assoc
abbrev oD:=@one_div
abbrev oM:=@one_mul
abbrev m1:=@mul_one
abbrev kN:=@Complex.norm_natCast
abbrev dI:=@div_le_div_iff₀
abbrev dL:=@div_le_div_of_nonneg_left
abbrev dR:=@div_le_div_of_nonneg_right
abbrev r0:=@rpow_nonneg
abbrev rP:=@rpow_pos_of_pos
abbrev r1:=@one_le_rpow
abbrev aL:=@add_le_add
abbrev lM:=@le_max_left
abbrev uM:=@le_max_right
abbrev fl:=@Nat.floor_le
abbrev fL:=@Nat.lt_floor_add_one
abbrev lF:=@Nat.le_floor
abbrev ce:=@Nat.le_ceil
abbrev cE:=@Nat.ceil_lt_add_one
abbrev cO:=@Nat.card_Ioc
abbrev cI:=@Nat.card_Icc
abbrev sM:=@setIntegral_mono_on
abbrev iC:=@integral_const_mul
abbrev iE:=@integral_congr_ae
abbrev iI:=@intervalIntegral.integral_const_mul
abbrev iM:=@intervalIntegral.integral_mono_on
abbrev iA:=@intervalIntegral.integral_add_adjacent_intervals
abbrev iCg:=@intervalIntegral.integral_congr
abbrev iO:=@intervalIntegral.integral_of_le
abbrev ch:=@Classical.choose
abbrev cS:=@Classical.choose_spec
abbrev WS:=@WellSpaced
abbrev dD:=@div_div_eq_mul_div
abbrev dM:=@div_mul_eq_mul_div
abbrev dS:=@div_le_self
abbrev sQ:=@sq_pos_of_pos
abbrev sL:=@sqrt_le_left
abbrev lR:=@le_mul_of_one_le_right
abbrev dO:=@dirPoly_one_add
abbrev sN:=@setIntegral_nonneg
abbrev iS':=@integral_finsetSum
abbrev iF:=@integrable_finsetSum
abbrev iU':=@integrableOn_finset_iUnion
abbrev sM':=@smul_eq_mul
abbrev mS:=@measurableSet_Icc
abbrev mO:=@measurableSet_Ioc
abbrev mJ:=@measurableSet_Ico
abbrev u2:=@Set.mem_iUnion₂
abbrev sD:=@Set.sdiff_subset
abbrev cC:=@continuous_const
abbrev eP:=@exp_pos
abbrev ep (x:R):=(eP x).le
abbrev z1:(0:R)<=1:=zero_le_one
abbrev z2:(0:R)<2:=two_pos
abbrev nn (n:Nat):=(Nat.cast_nonneg n:0<=(n:R))
lemma O {q:Prop} (h:q:=by omega):q:=h
lemma C {q:Prop} (h:q:=by linarith):q:=h
lemma W {q:Prop} (h:q:=by first|positivity|linarith):q:=h
lemma N {q:Prop} (h:q:=by norm_num):q:=h
lemma Z {q:Prop} (h:q:=by ring):q:=h
lemma Fs {q:Prop} (h:q:=by field_simp):q:=h
lemma Fr {q:Prop} (h:q:=by field_simp;ring):q:=h
lemma Nc {q:Prop} (h:q:=by norm_cast<;>omega):q:=h
lemma Em {p q:Prop} (h:p) (k:p->q:=by intro i;exact_mod_cast i):q:=k h
lemma E {p q:Prop} (h:p) (k:p->q:=by intro i;linarith[i]):q:=k h
lemma Pc {p q:Prop} (h:p) (k:p->q:=by intro i;push_cast at i ⊢;linarith[i]):q:=k h
lemma C2 {p r q:Prop} (a:p) (b:r) (k:p->r->q:=by intro i j;linarith[i,j]):q:=k a b
lemma C3 {p r s q:Prop} (a:p) (b:r) (c:s) (k:p->r->s->q:=by intro i j l;linarith[i,j,l]):q:=k a b c
lemma N1 {a q:Prop} (u:a) (h:a->q:=by intro i;nlinarith only[i]):q:=h u
lemma N2 {a b q:Prop} (u:a) (v:b) (h:a->b->q:=by intro i j;nlinarith only[i,j]):q:=h u v
lemma N3 {a b c q:Prop} (u:a) (v:b) (w:c) (h:a->b->c->q:=by intro i j l;nlinarith only[i,j,l]):q:=h u v w
lemma N4 {a b c d q:Prop} (u:a) (v:b) (w:c) (z:d) (h:a->b->c->d->q:=by intro i j l m;nlinarith only[i,j,l,m]):q:=h u v w z
lemma N5 {a b c d e q:Prop} (u:a) (v:b) (w:c) (z:d) (t:e) (h:a->b->c->d->e->q:=by intro i j l m o;nlinarith only[i,j,l,m,o]):q:=h u v w z t
section
variable {c b:Type*} {s:F c} {p:c->Prop} [DP p] {f:c->R} {x:c}
abbrev G (h:x∈s.filter p):=mem_filter.1 h
abbrev F2 (a:x∈s) (b:p x):=mem_filter.2 ⟨a,b⟩
abbrev sc [AddCommMonoid b] {u v:c->b} (h:∀y∈s,u y=v y):=sum_congr rfl h
lemma sI (k:R) (h:∀y∈s,f y<=k):∑y∈s,f y<=s.card*k:=U (sl h) (by rw[sum_const,nsmul_eq_mul])
lemma nI {u:c->K} (k:R) (h:∀y∈s,‖u y‖<=k):‖∑y∈s,u y‖<=s.card*k:=D (nS _ _) (sI k h)
abbrev ev {m:Measure R} {q:R->Prop} (h:∀u,q u):=ae_of_all m h
end
section
variable {a b k n:Nat} {x y z w:R}
abbrev v1 (h:k∈Icc a b):=(mem_Icc.1 h).1
abbrev v2 (h:k∈Icc a b):=(mem_Icc.1 h).2
abbrev mi (h1:a<=k) (h2:k<=b):=mem_Icc.2 ⟨h1,h2⟩
abbrev i1 (h:k∈Ioc a b):=(mem_Ioc.1 h).1
abbrev i2 (h:k∈Ioc a b):=(mem_Ioc.1 h).2
abbrev mo (h1:a<k) (h2:k<=b):=mem_Ioc.2 ⟨h1,h2⟩
lemma c1 (h:k∈Ioc a b):1<=k:=by have:=i1 h;omega
lemma L (h:x<=y) (hz:0<=z:=by exact W):z*x<=z*y:=mul_le_mul_of_nonneg_left h hz
lemma B (h:x<=y) (hz:0<=z:=by exact W):x*z<=y*z:=mul_le_mul_of_nonneg_right h hz
lemma mm (h1:x<=y) (h2:z<=w) (hz:0<=z:=by exact W) (hy:0<=y:=by exact W):x*z<=y*w:=mul_le_mul h1 h2 hz hy
lemma dd (h1:x<=y) (h2:w<=z) (hy:0<=y:=by exact W) (hw:0<w:=by exact W):x/z<=y/w:=div_le_div₀ hy h1 hw h2
lemma od (h:x<=y) (hx:0<x:=by exact W):1/y<=1/x:=one_div_le_one_div_of_le hx h
lemma dl (h:x<=z*y) (hy:0<y:=by exact W):x/y<=z:=(div_le_iff₀ hy).2 h
abbrev lD (h:x*y<=z) (hy:0<y):=(le_div_iff₀ hy).2 h
lemma d1_ (hy:0<y) (h:x<=y:=by linarith):x/y<=1:=(div_le_one hy).2 h
lemma rL (h:x<=y) (hx:0<=x:=by exact W) (hz:0<=z:=by norm_num):x^z<=y^z:=rpow_le_rpow hx h hz
lemma re (hx:1<=x:=by linarith) (h:y<=z:=by norm_num):x^y<=x^z:=rpow_le_rpow_of_exponent_le hx h
abbrev rE (hx:1<=x) (h:y<=1):=U (re hx h) (rpow_one x)
lemma rA_ (hx:0<x) (h:y+z=w:=by norm_num):x^y*x^z=x^w:=by rw[<-rA hx,h]
lemma rA1 (hx:0<x) (h:y+z=1:=by norm_num):x^y*x^z=x:=by rw[<-rA hx,h,rpow_one]
lemma rAe (hx:0<x) (h1:1<=x:=by linarith) (h:y+z<=w:=by norm_num):x^y*x^z<=x^w:=V (rA hx y z).symm (re h1 h)
lemma rpn (hx:0<=x):(x^y)^n=x^(y*n):=by rw[<-rN,<-rM hx]
lemma rpn' (hx:0<=x) (h:y*n=z:=by norm_num):(x^y)^n=x^z:=by rw[rpn hx,h]
lemma eR (hx:0<x):exp (y*log x)=x^y:=by rw[rD hx,mC]
lemma pL (h:x<=y) (hx:0<=x:=by exact W):x^n<=y^n:=pow_le_pow_left₀ hx h n
lemma qL (h:x<=y) (hx:0<=x:=by exact W):x^2<=y^2:=pL h hx
lemma e2:exp x^2=exp (2*x):=by rw[<-eM];simp
lemma E0 (h:0<=x:=by norm_num):1<=exp x:=one_le_exp h
abbrev el (h:x<=y):=exp_le_exp.2 h
lemma lL (h:x<=y) (hx:0<x:=by exact W):log x<=log y:=log_le_log hx h
abbrev lG (h:exp x<=y):=V (lE x).symm (lL h (eP x))
abbrev eLL (h:x<=log y) (hb:0<y):=U (el h) (eL hb)
abbrev lEL (h:log x<=y) (ha:0<x):=V (eL ha).symm (el h)
lemma np (h:0<n:=by omega):(0:R)<n:=Nat.cast_pos.2 h
lemma nc (h:a<=b:=by omega):(a:R)<=b:=Nat.cast_le.2 h
abbrev nci (h:(a:R)<=b):=Nat.cast_le.1 h
lemma n1 (h:1<=n:=by omega):(1:R)<=n:=Nc
lemma cB (h:1<=a):((a-1:Nat):R)=a-1:=by rw[Nat.cast_sub h,cast_one]
abbrev io {g:R->R} (hg:Ct g) {s:Set R} (hs:s⊆Sc x y):Io g s:=hg.continuousOn.integrableOn_Icc.mono_set hs
abbrev ii {g:R->R} (hg:Ct g) (u v:R):IntervalIntegrable g volume u v:=hg.intervalIntegrable u v
lemma sS {f:R->R} {s t:Set R} (hi:Io f t) (h0:∀u,0<=f u) (hs:s⊆t):∫u in s,f u<=∫u in t,f u:=setIntegral_mono_set hi (ev h0) (ae_le_set.2 (by rw[Set.sdiff_eq_empty.2 hs];simp))
lemma lRi (h:x^k<=y) (ha:0<=x:=by norm_num) (hk:0<k:=by norm_num):x<=y^(1/(k:R)):=by have t:=rL (z:=1/(k:R)) h (p0 ha k) (dn z1 (nn k));rwa[<-rN,<-rM ha,mul_one_div_cancel (np hk).ne',rpow_one] at t
lemma cRp (hx:0<x) (h:z<=y*log x+1):z<=x^y:=by rw[<-eR hx];exact E (ae (y*log x))
lemma cSq (hx:y^2<=x) (hc:0<=y:=by norm_num):y<=√x:=(le_sqrt hc (E (s0 y))).2 hx
lemma cL1 (x y:R) (h:y^2<=x) (h1:1<=x:=by linarith) (hc:0<=y:=by norm_num):y<=x^k1:=D (U (cSq h hc) (sR _)) (re h1 N)
lemma lLe (hx:0<x) (ha:0<y) (h:1/y<=x^y):log x<=x^(2*y):=U (D (lD (by have:=l1 (rP hx y);rw[log_rpow hx] at this;linarith[mC y (log x)]) ha) (V (div_eq_mul_one_div _ _) (L h (r0 hx.le y)))) (by rw[<-rA hx,two_mul])
lemma l2l (ha:0<x) (h:x<=y^2):log x<=2*log y:=U (lL h ha) (by rw[log_pow];simp)
lemma q4 (hx:0<x) (hl:100<=log x) (hy:y<=log x/2):exp y<=x/4:=by have:=el (C2 hy (l1 (N:(0:R)<4)):y+log 4<=log x);rw[eA,eL N,eL hx] at this;linarith
lemma nMq {u v:K}:‖u*v‖^2=‖u‖^2*‖v‖^2:=by rw[nM,mW]
lemma nV (hc:0<x) (z:K):‖(1/(x:K))*z‖=(1/x)*‖z‖:=by rw[nM,nD,norm_one,norm_real,nR hc.le]
lemma nC (hn:0<n) (t:R):‖(n:K)^(-(1+I*t))‖=(n:R)⁻¹:=by rw[Complex.norm_natCast_cpow_of_pos hn,show (-(1+I*t)).re=-1 by simp,rpow_neg_one]
lemma kE (c:K):Ct λx:R=>CE (c*x):=Complex.continuous_exp.comp (cC.mul Complex.continuous_ofReal)
lemma nE (x:R):‖CE (I*x)‖=1:=by rw[mC];exact Complex.norm_exp_ofReal_mul_I x
lemma cN2 {f:R->K} (h:Ct f):Ct λt=>‖f t‖^2:=h.norm.pow 2
lemma nD2 {u:K} (h:‖u‖<=1) (hx:0<x) (hn:x<=n):‖u/(n:K)‖^2<=1/x^2:=by rw[nD,kN,div_pow];exact dd (N2 h (n0 u)) (qL hn hx.le)
lemma mSc (hx:exp (exp y)<=x):0<x/\1<=x/\exp y<=log x/\y<=log (log x)/\0<log x/\y<=log x:=have a:=ltL (eP _) hx;have b:=lG hx;⟨a,C3 (ae (log x)) (eL a) (eP y),b,lG b,ltL (eP _) b,E (ae y)⟩
lemma pqB (hP:exp 1000<=x) (hPQ:x<y):0<x/\3<=x/\0<y/\10<=y/\exp 2<=y/\1000<=log x/\1000<=log y/\0<log y:=have a:=ltL (eP 1000) hP;have c:=lG hP;⟨a,E (ae 1000),a.trans hPQ,E (ae 1000),D (el N) (D hP hPQ.le),c,D c (lL hPQ.le),E (lL hPQ.le)⟩
lemma mLb (hx:1<=x) (hM:0<y) (hMQ:y<=x^k0) (h2:2<=x^(999/1000-z)) (he:0<=z:=by norm_num):x^z<=fn (x/y):=by have p:0<x:=C;exact C3 (lD (U (L hMQ) (rA1 p (y:=999/1000))) hM) (fL (x/y)) (N3 (rA_ p (y:=z) (z:=999/1000-z) (w:=999/1000) Z).symm (r1 hx he) h2:x^z+1<=x^(999/1000:R))
end
lemma Ab {j:Nat} (h:1<=j):0<=A j/\2*A j<=41/100:=by dsimp[A];exact ⟨E (od (E (n1 h):(40:R)<=40*j)),E (dn z1 (mn (N:(0:R)<=40) (nn j)))⟩
lemma t1 {q:Nat} (c:DC q) (n:Nat):‖lt c n‖<=1:=by rw[nM,norm_star];exact mul_le_one₀ (by rcases eq_or_ne n 0 with rfl|h;simp;simp[ArithmeticFunction.liouville_apply h]) (n0 _) (c.norm_le_one n)
lemma tM {q:Nat} (c:DC q) (m n:Nat):lt c (m*n)=lt c m*lt c n:=by dsimp[lt];rw[ArithmeticFunction.liouville_apply_mul,Int.cast_mul,cast_mul,map_mul,map_mul];ring
lemma nR' {f:Nat->K} (hf:∀n,‖f n‖<=1) (P Q:R) (S:Nat->Prop) [DP S] (m:Nat):‖if S m then f m/(↑(wP P Q m+1):K) else 0‖<=1:=by split_ifs;rw[nD,kN];exact d1_ np (D (hf m) n1);simp
lemma eH {H:R} (h:2<=H):exp (1/H)<=1+2/H:=by nlinarith only[ae (-(1/H)),od h,show exp (1/H)*exp (-(1/H))=1 by rw[<-eA];simp,(Z:(1+2/H)*(1-1/H)-1=1/H*(1-2*(1/H))),eP (1/H),dn z1 (C:0<=H)]
lemma qT {u v:K}:‖u‖^2<=2*‖u-v‖^2+2*‖v‖^2:=N3 (by simpa using norm_add_le (u-v) v:‖u‖<=‖u-v‖+‖v‖) (s0 (‖u-v‖-‖v‖)) (n0 u)
section
variable {x a b:R} (hx:exp (exp a)<=x) (hA:10^6<=a:=by norm_num) (hb:0<b:=by norm_num)
include hx hA hb
lemma lRp {c:R} (hi:1/b<=50000:=by norm_num) (hc:c<=10^6:=by norm_num):c<=(log x)^b:=by obtain ⟨_,_,_,ll,p,_⟩:=mSc hx;exact D (D hc (D (N:(10^6:R)<=(2:R)^20) (U (pL (E (ae 1))) (by rw[<-eM];norm_num:exp 1^20=exp 20)))) (U (el (N4 hA ll hb ((div_le_iff₀ hb).1 hi))) (eR p))
lemma llR (hi:1/b<=25000:=by norm_num):log (log x)<=(log x)^b:=by have b':=dp hb z2;have u:1/(b/2)<=50000:=(by rw[dD];exact E (Z:(1:R)*2/b=2*(1/b)));exact U (lLe (mSc hx).2.2.2.2.1 b' (lRp (b:=b/2) hx hA b' u (E u))) (by congr 1;ring)
end
lemma lvS (H:R) (v:Nat):exp (↑(v+1)/H)=exp (1/H)*Lv H v:=by rw[Lv,mrLv,<-eA];congr 1;push_cast;ring
section
variable {P Q H:R} {v:Nat}
lemma mLo (hH:0<H) (hv:v∈Ix P Q H):log P-1/H<=v/H:=by have:=ltL (fL (H*log P)) (Pc (nc (v1 hv)):(fn (H*log P):R)+1<=v+1);rw[sub_le_iff_le_add,<-add_div];exact lD C hH
lemma mHi (hH:0<H) (hQ:1<=Q) (hv:v∈Ix P Q H):v/H<=log Q:=dl (by rw[mC];exact D (nc (v2 hv)) (fl (mn hH.le (lN hQ))))
lemma mLv (hH:0<H) (hQ:1<=Q) (hv:v∈Ix P Q H):Lv H v<=Q:=eLL (mHi hH hQ hv) (C:0<Q)
lemma cIx (h1:1<=H*log Q):(Ix P Q H).card<=2*H*log Q:=by rw[Ix,mrIdx,cI];exact C2 (nc (Nat.sub_le _ _)) (Pc (fl (a:=H*log Q) C):(↑(fn (H*log Q)+1):R)<=H*log Q+1)
lemma mPs {p:Nat} (hH:4<=H) (hp:p∈Ps P Q H v):p.Prime/\Lv H v<=p/\(p:R)<3/2*Lv H v:=by have h:=G hp;have h2:=h.2.2;rw[lvS] at h2;exact ⟨(G h.1).2,h.2.1,N3 h2 (C3 (od hH) (eH (C:2<=H)) (Z:2/H=2*(1/H)):exp (1/H)<=3/2) (eP _)⟩
end
lemma msD {X v:Nat} {H B':R} (g:Nat->K) (hg:∀m,⌊X/Lv H v⌋₊<=m->‖g m‖<=B'):‖(∑m∈Ms X H v,g m)-∑m∈Icc ⌊X/Lv H v⌋₊ (2*⌊X/Lv H v⌋₊),g m‖<=2*B':=by
 dsimp[Ms,mrMset,Lv,mrLv] at hg ⊢;set M:=⌊↑X/exp (v/H)⌋₊;set N:=⌊2*↑X/exp (v/H)⌋₊;have d0:=dn (nn X) (ep (v/H));have:2*M<=N/\N<=2*M+1:=(by dsimp[N];rw[mul_div_assoc];exact ⟨lF (Pc (fl d0)),by have:=(Nat.floor_lt (mn z2.le d0)).2 (Pc (fL (↑X/exp (v/H))):2*(↑X/exp (v/H))<↑(2*M+2));omega⟩);have ic:Icc M (2*M)=insert M (Ioc M (2*M)):=by ext;simp;omega
 have:=D (n0 _) (hg M r_);rcases (O:N=2*M\/N=2*M+1) with h|h
 . rw[h,ic,sum_insert (by simp),sub_add_cancel_right,norm_neg];exact E (hg M r_)
 . rw[h,show Ioc M (2*M+1)=insert (2*M+1) (Ioc M (2*M)) by ext;simp;omega,ic,sum_insert (by simp),sum_insert (by simp),add_sub_add_right_eq_sub];exact D (norm_sub_le _ _) (C2 (hg (2*M+1) O) (hg M r_))
lemma pqU {X:Nat} {a:R} (hA:10^6<=a) (hX:exp (exp a)<=X):10<=PU X/\PU X<=QU X/\2<=HU X/\QU X<=↑X^k0/\log (QU X)/log (PU X)<=(log X)^k2:=by obtain ⟨p,_,_,ll,lp,_⟩:=mSc hX;have:=cL1 (log X) 10 C;refine ⟨E (ae _),el (lD (U (L (llR (b:=k2) hX hA)) (rA1 lp)) C),lRp hX hA,by rw[QU,rD p];exact el (dl (by dsimp[k0];exact N3 lp hA ll)),?_⟩;rw[PU,QU,lE,lE];exact U (dR (dS lp.le C) W) (by rw[div_eq_iff (rP lp _).ne',rA1 lp])
lemma uMv {X v:Nat} {a:R} (hA:10^6<=a) (hX:exp (exp a)<=X) (hv:v∈iU X):0<Lv (HU X) v/\Lv (HU X) v<=QU X/\(log X)^k1<=2*log (Lv (HU X) v)/\2<=Lv (HU X) v:=by obtain ⟨_,_,_,ll,lp,_⟩:=mSc hX;obtain ⟨_,_,H2,_,_⟩:=pqU hA hX;have p:=eP (v/HU X);have h0:0<HU X:=C;have h4:=cL1 (log X) 4 C;have lo:(log X)^k1<=2*log (Lv (HU X) v):=(by rw[Lv,mrLv,lE];have:=mLo h0 hv;rw[PU,lE] at this;dsimp[k1] at h4 ⊢ this;exact E (d1_ h0 (C:1<=HU X)));exact ⟨p,mLv h0 (E0 (dn lp.le C)) hv,lo,C2 (eLL (C:2<=log (Lv (HU X) v)) p) (ae 2)⟩
lemma sIu {f:R->R} {s t:Set R} (hf:∀x,0<=f x) (hs:MS s) (ht:MS t) (his:Io f s) (hit:Io f t):∫x in s∪t,f x<=(∫x in s,f x)+∫x in t,f x:=by rw[<-Set.union_sdiff_self,setIntegral_union disjoint_sdiff_self_right (ht.diff hs) his (hit.mono_set sD)];exact E (sS (s:=t\s) hit hf sD)
lemma sIb {c} [DecidableEq c] {S:F c} {u:c->Set R} {g:R->R} (h0:∀x,0<=g x) (hm:∀i∈S,MS (u i)) (hi:∀i∈S,Io g (u i)):∫x in ⋃i∈S,u i,g x<=∑i∈S,∫x in u i,g x:=by induction S using Finset.induction_on with | empty => simp | insert a s ha ih => have h1 i h:=hm i (mem_insert_of_mem h);have h2 i h:=hi i (mem_insert_of_mem h);rw[set_biUnion_insert,sum_insert ha];exact D (sIu h0 (hm a (mem_insert_self a s)) (MeasurableSet.biUnion s.countable_toSet h1) (hi a (mem_insert_self a s)) (iU'.2 h2)) (aL r_ (ih h1 h2))
lemma sIi {g:R->R} {s:Set R} {T:R} (hg:Ct g) (h0:∀t,0<=g t) (hT:0<T) (hs:s⊆Sc (-T) T):∫t in s,g t<=∫t in (-T)..T,g t:=by rw[iO C,<-integral_Icc_eq_integral_Ioc];exact sS hg.continuousOn.integrableOn_Icc h0 hs
lemma cDp (a:Nat->K) (S:F Nat) (hS:∀n∈S,1<=n):Ct λt:R=>Dp a S (1+I*t):=continuous_finsetSum S λn hn=>cC.mul (cC.cpow (cC.add (cC.mul Complex.continuous_ofReal)).neg λ_=>Or.inl (by simp[np (hS n hn)]))
section
variable (f:Nat->K) (S:Nat->Prop) [DP S] (X:Nat) (P Q H:R) (v:Nat)
lemma cF:Ct (Fp f S X):=cDp _ (I2 X) λ_=>c1
lemma cQ:Ct (Qp f P Q H v):=cDp f (Ps P Q H v) λ_ h=>(G (G h).1).2.one_le
lemma cR:Ct (Rp f S X P Q H v):=cDp _ (Ms X H v) λ_=>c1
lemma cQR:Ct λt=>‖Qp f P Q H v t*Rp f S X P Q H v t‖^2:=cN2 ((cQ f P Q H v).mul (cR f S X P Q H v))
end
lemma mvI {N:Nat} {a:Nat->K} {S:F Nat} {T B':R} (hN:1<=N) (hS:S⊆I1 N) (ha:∀n∈S,‖a n‖<=1) (hB:0<B') (hL:∀n∈S,B'<=n) (hT:0<T):∫t in (-T)..T,‖Dp a S (1+I*t)‖^2<=4*(T+12*N)*(S.card/B'^2):=by rw[(iCg λt _=>congrArg (‖·‖^2) (dO a S (λn hn=>v1 (hS hn)) t):∫t in (-T)..T,‖Dp a S (1+I*t)‖^2=∫t in (-T)..T,‖Dp (λn=>a n/(n:K)) S (I*t)‖^2)];exact D (cont_mvt _ hN hS hT) (L (U (sI (1/B'^2) λn hn=>nD2 (ha n hn) hB (hL n hn)) (mul_one_div ..)))
lemma rSp (f:Nat->K) (Ss Sr:Nat->Prop) [DP Ss] [DP Sr] (X:Nat) (P Q H T:R) (hT:0<T) {s:Set R} (hm:MS s) (hs:s⊆Sc (-T) T):
 let J:=Ix P Q H;∫t in s,‖Fp f Ss X t‖^2<=2*(∫t in (-T)..T,‖Fp f Ss X t-∑v∈J,Qp f P Q H v t*Rp f Sr X P Q H v t‖^2)+2*J.card*∑v∈J,∫t in s,‖Qp f P Q H v t*Rp f Sr X P Q H v t‖^2:=by
 intro J;let g v t:=Qp f P Q H v t*Rp f Sr X P Q H v t;have cd:Ct λt=>‖Fp f Ss X t-∑v∈J,g v t‖^2:=cN2 ((cF f Ss X).sub (continuous_finsetSum J λv _=>(cQ f P Q H v).mul (cR f Sr X P Q H v)));have iD:=io cd hs;have iQ v (_:v∈J):=io (cQR f Sr X P Q H v) hs
 have h1:=sM (io (cN2 (cF f Ss X)) hs) ((iD.const_mul 2).add ((iF J iQ).const_mul (2*J.card))) hm λt _=>by dsimp[Pi.add_apply,g];exact C2 (D (qL (nS J λv=>g v t)) (by simpa using sq_sum_le_card_mul_sum_sq (s:=J) (f:=λv=>‖g v t‖))) (qT (u:=Fp f Ss X t) (v:=∑v∈J,g v t))
 change ∫t in s,‖Fp f Ss X t‖^2<=∫t in s,(2*‖Fp f Ss X t-∑v∈J,g v t‖^2+2*J.card*∑v∈J,‖g v t‖^2) at h1;rw[integral_add (iD.const_mul 2) ((iF J iQ).const_mul _),iC,iC,iS' J iQ] at h1;exact E (sIi cd Q0 hT hs)
section
variable {P Q:R} {j:Nat} (hP:exp 1000<=P) (pQ:P<Q)
include hP pQ
lemma hG4 (hj:1<=j) (lQ:4000*log (log Q)<=log P):4<=Hj P Q j:=by obtain ⟨Pp,_,_,_,_,_,_,lq⟩:=pqB hP pQ;exact lD (D (mm (cRp Pp C:(4:R)<=P^(1/10:R)) (by rw[rD lq,rD Pp];exact el C:(log Q)^kt<=P^(1/100:R))) (D (rAe Pp) (le_mul_of_one_le_left (r0 Pp.le _) (oP n1)))) (rP lq _)
lemma mPG (hj:1<=j):P<=mP P Q j/\Q<=mQ Q j:=by obtain ⟨Pp,P3,qP,_,_,_,_,_⟩:=pqB hP pQ;rcases eq_or_lt_of_le hj with rfl|g;rw[mP,mQ,mrP_one Pp,mrQ_one qP];exact ⟨r_,r_⟩;have:=mrP_strictMono P3 pQ r_ g;rw[mrQ_one qP] at this;exact ⟨C,(this.trans (mrP_lt_mrQ hj C pQ)).le⟩
lemma e1P:1/P<=eQ P Q:=by obtain ⟨Pp,_,_,_,_,_,_,lq⟩:=pqB hP pQ;exact dd (r1 C N) (rE C N)
lemma jS (hj:2<=j) (lQ:4000*log (log Q)<=log P):
 4<=Hj P Q j/\4<=Hj P Q (j-1)/\P<=mP P Q (j-1)/\mP P Q (j-1)< mQ Q (j-1)/\mQ Q (j-1)< mP P Q j/\mP P Q j< mQ Q j/\0< mQ Q (j-1)/\1000<=log (mP P Q (j-1))/\1000<=log (mQ Q (j-1))/\1000<=log (mP P Q j)/\1000<=log (mQ Q j)/\log (log (mQ Q j))<=1/(80*j^2)*(log (mP P Q (j-1))-1):=by
 obtain ⟨Pp,P3,_,_,_,l1',_,_⟩:=pqB hP pQ;have pg:=(mPG hP pQ (O:1<=j-1)).1;have a:=mrP_lt_mrQ (O:1<=j-1) C pQ;have b:=mrP_strictMono P3 pQ (O:1<=j-1) (O:j-1<j);have d:=mrP_lt_mrQ (O:1<=j) C pQ;have lp:=l1'.trans (lL pg);have lq:=lp.trans (lL a.le);have lP:=lq.trans (lL b.le);exact ⟨hG4 hP pQ O lQ,hG4 hP pQ O lQ,pg,a,b,d,(Pp.trans_le pg).trans a,lp,lq,lP,lP.trans (lL d.le),mr_not_too_far hj hP pQ.le lQ⟩
end
lemma d2 {g:R->R} (hg:Ct g) (h0:∀t,0<=g t) {T B':R} {s:Set R} (hm:MS s) (hs:s⊆Sc (-T) T) (hB:∀{S:F R},WS S->(∀t∈S,t∈s)->∑t∈S,g t<=B'):∫t in s,g t<=4*B':=by
 classical
 let M:=cn T+1;let J:=range M;let c (k:Nat):=s∩Sc (-T+k) (-T+k+1);let u o:=⋃i∈J,c (2*i+o)
 have e k (u:(c k).Nonempty):∃t∈c k,∫x in c k,g x<=2*g t:=(by by_contra h;push Not at h;obtain ⟨z,hz⟩:=u;have k':MS (c k):=hm.inter mS;have h1:=sM (io hg iR) (io cC iR) k' λt ht=>(E (h t ht):g t<=(∫x in c k,g x)/2);rw[setIntegral_const,sM'] at h1;exact N5 h1 (sN (μ:=volume) k' λt _=>h0 t) (U (measureReal_mono (iR (t:=Sc (-T+k) (-T+k+1))) (by rw[volume_Icc];simp)) (by simp[measureReal_def]):volume.real (c k)<=1) (h0 z) (h z hz))
 let p k:=if h:(c k).Nonempty then ch (e k h) else 0;have hp k (h:(c k).Nonempty):p k∈c k/\∫x in c k,g x<=2*g (p k):=by simp[p,h];exact cS (e k h)
 have mk o:∑i∈J,∫x in c (2*i+o),g x<=2*B':=(by let q i:=p (2*i+o);let K':=J.filter λi=>(c (2*i+o)).Nonempty;have sp a (h1:a∈K') b (h2:b∈K') (ne:a≠b):1<=|q a-q b|:=(by wlog h:a<b generalizing a b;rw[abs_sub_comm];exact this b h2 a h1 ne.symm (lt_of_le_of_ne (not_lt.1 h) ne.symm);have:=(hp _ (G h1).2).1.2.2;have:=(hp _ (G h2).2).1.2.1;have:(↑(2*a+o):R)+2<=↑(2*b+o):=Nc;exact le_abs.2 (Or.inr C));rw[<-sum_filter_of_ne (p:=λi=>(c (2*i+o)).Nonempty) λi _ h0=>Set.nonempty_iff_ne_empty.2 λhe=>h0 (by simp[he])];exact D (U (sl λi hi=>(hp _ (G hi).2).2) (by rw[<-mU,<-sum_image (λa h1 b h2 e=>by_contra λne=>by have:=sp a h1 b h2 ne;simp[q,e] at this;linarith)])) (L (hB (λ_ h1 _ h2 ne=>by rcases mem_image.1 h1 with ⟨a,ha,rfl⟩;rcases mem_image.1 h2 with ⟨b,hb,rfl⟩;exact sp a ha b hb (ne_of_apply_ne q ne)) (λ_ ht=>by rcases mem_image.1 ht with ⟨i,hi,rfl⟩;exact (hp _ (G hi).2).1.1))))
 have cov:s⊆u 0∪u 1:=(λx hx=>by let k:=fn (x+T);have:=fl (a:=x+T) (E (hs hx).1);have:=(fL (x+T)).le;have:k<2*M:=(Nat.floor_lt (E (hs hx).1)).2 (by dsimp[M];push_cast;exact C2 (ce T) (hs hx).2);rcases Nat.even_or_odd' k with ⟨i,hk|hk⟩ <;> [left;right] <;> exact u2.2 ⟨i,mem_range.2 O,hx,by (try rw[add_zero]);rw[<-hk];exact C,by (try rw[add_zero]);rw[<-hk];exact C⟩)
 have ui o:Io g (u o):=iU'.2 λ_ _=>io hg iR;have um o:MS (u o):=MeasurableSet.biUnion J.countable_toSet λ_ _=>hm.inter mS;have sI' o:=sIb (S:=J) (u:=λi=>c (2*i+o)) h0 (λ_ _=>hm.inter mS) (λ_ _=>io hg iR)
 exact C3 (D (sS ((ui 0).union (ui 1)) h0 cov) (D (sIu h0 (um 0) (um 1) (ui 0) (ui 1)) (aL (sI' 0) (sI' 1)))) (mk 0) (mk 1)
section
variable {q X:Nat} (c:DC q) (hX:100<=X) {Y P Q T:R} (hM:MP X Y P Q) (hT:0<T)
include hX hM hT
lemma rJ {j:Nat} (hj:j∈I1 (mrJ Q Y)) (qX:mQ Q j<=X/4) {s:Set R} (ms:MS s) (hs:s⊆Sc (-T) T):
 letI:=cD (iS P Q Y);letI:=cD (inSj P Q Y j);let f:=lt c
 ∫t in s,‖Fp f (iS P Q Y) X t‖^2<=40000*(T/X+1)*(1/Hj P Q j+1/mP P Q j+1/X)+2*(mI P Q j).card*∑v∈mI P Q j,∫t in s,‖mQp f P Q j v t*Rp f (inSj P Q Y j) X (mP P Q j) (mQ Q j) (Hj P Q j) v t‖^2:=by
 classical
 obtain ⟨_,_,hP,pQ,lQ,_⟩:=hM;have P3:=(pqB hP pQ).2.1;set P1:=mP P Q j;set Q1:=mQ Q j;set H:=Hj P Q j
 have hr:=ramare_decomp (H:=H) (lt c) (t1 c) (λm p _=>tM c m p) (iS P Q Y) (inSj P Q Y j) hX (C2 (ae 1000) (mPG hP pQ (v1 hj)).1) (mrP_lt_mrQ (v1 hj) C pQ).le qX (E (hG4 hP pQ (v1 hj) lQ)) hT λp m hp a b=>inS_mul_prime_iff P3 pQ hj hp a b
 have r0:((I2 X).filter λn=>iS P Q Y n/\wP P1 Q1 n=0).card=0:=card_eq_zero.2 (eq_empty_iff_forall_notMem.2 λn h=>by obtain ⟨p,hp,hd,lo,hi⟩:=(G h).2.1 j hj;have:0<wP P1 Q1 n:=card_pos.2 ⟨p,F2 (F2 (mi (Nat.ceil_le.2 lo) (lF hi)) hp) hd⟩;have:=(G h).2.2;omega)
 rw[r0,Nat.cast_zero,zero_div,add_zero] at hr;exact C2 (rSp (lt c) (iS P Q Y) (inSj P Q Y j) X P1 Q1 H T hT ms hs) hr
lemma bE1 (qX:Q<=X/4) {s:Set R} (ms:MS s) (hs:s⊆Sc (-T) T) (sm:∀t∈s,mSm (lt c) P Q 1 t):letI:=cD (iS P Q Y);∫t in s,‖Fp (lt c) (iS P Q Y) X t‖^2<=10^6*(T/(X/Q)+1)*eQ P Q:=by
 classical
 have ⟨_,_,hP,pQ,lQ,qY⟩:=hM;obtain ⟨Pp,_,qP,_,Q2,_,lQ1,lq⟩:=pqB hP pQ;set x:R:=↑X;set TQ:=T/(x/Q)+1;set H:=Hj P Q 1;set J:=Ix P Q H;have H4:4<=H:=hG4 hP pQ r_ lQ;have Hp:0<H:=C;have xp:0<x:=np O;let f:=lt c
 have hr:=rJ c hX hM hT (mi r_ (mrJ_spec Q2 qY).1) (by rwa[mQ,mrQ_one qP]) ms hs;dsimp only[mI,mQp] at hr;dsimp only[mSm,mI,mQp,mT] at sm;rw[mP,mQ,mrP_one Pp,mrQ_one qP] at hr sm
 have vb v (hv:v∈J):=(by have LQ:=mLv Hp C hv;set M:=Lv H v;have m0:0<M:=eP _;have Rc:=cN2 (cR f (inSj P Q Y 1) X P Q H v);have h1:=sM (io (cQR f _ X P Q H v) hs) ((io Rc hs).const_mul (3*P^(-9/25:R))) ms (λt ht=>by rw[nMq];exact B (D (qL (sm t ht v hv) (n0 _)) (by rw[e2,show 2*(-A 1*v/H)=(-9/25:R)*(v/H) by dsimp[A];ring];exact D (U (el (C2 (mLo Hp hv) (od H4):(-9/25:R)*(v/H)<=1+(-9/25)*log P)) (by rw[eA,eR Pp])) (B (E E1)))));rw[iC] at h1;have hL:M<=x/4:=D LQ qX;exact D h1 (L (D (D (sIi Rc Q0 hT hs) (U (D (mvI (lF (by rw[cast_one];exact lD (E (nc hX)) m0)) (λm hm=>mi (c1 hm) (i2 hm)) (λm _=>nR' (t1 c) P Q _ m) (dp xp m0) (λm hm=>(Nat.lt_of_floor_lt (i1 hm)).le) hT) (mm (E (fl (a:=2*x/M) W)) (dR (by rw[mrMset,cO];exact D (nc (Nat.sub_le _ _)) (fl W)) W))) (Fr:4*(T+12*(2*x/M))*(2*x/M/(x/M)^2)=8*(T*M/x+24)))) (by dsimp[TQ];rw[dD];exact E (dR (L LQ hT.le) xp.le):8*(T*M/x+24)<=8*(TQ+23)))))
 have Hd:H^2*(log Q)^2*P^(-9/25:R)<=eQ P Q:=(by dsimp[H,Hj,eQ];simp only[cast_one,one_pow,oM,div_pow,rpn Pp.le,rpn lq.le];rw[dM,dM,dI (rP lq _) (rP Pp _),<-rA lq,(N:kt+kt*(2:Nat)=1),rpow_one];exact D (V (Z:_=log Q*(log Q*(P^(k7*(2:Nat))*P^(-9/25:R)*P^k7))) (L (U (B (U (lEL (C:log (log Q)<=1/100*log P) lq) (eR Pp))) (by rw[<-rA Pp,<-rA Pp,<-rA Pp,(N:1/100+(k7*(2:Nat)+(-9/25)+k7)=0),rpow_zero])))) (E (m1 (log Q))))
 have hK:=cIx (P:=P) (Q:=Q) (H:=H) (N2 H4 lQ1);have T1:1<=TQ:=by dsimp[TQ];exact E (dn hT.le (dn xp.le qP.le))
 exact D hr (D (aL (U (mm (by dsimp[TQ];rw[dD];exact E (dR (lR hT.le (C:1<=Q)) xp.le):40000*(T/x+1)<=40000*TQ) (C3 (show 1/H=eQ P Q by dsimp[H,Hj,eQ];simp only[cast_one,one_pow,oM,one_div_div]) (e1P hP pQ) (od (C:P<=x)):1/H+1/P+1/x<=3*eQ P Q) W C) (Z:_=120000*TQ*eQ P Q)) (D (U (mm (C:2*J.card<=2*(2*H*log Q)) (D (sI _ vb) (B hK)) (sn λ_ _=>sN ms λ_ _=>s0 _)) Z) (mm (C:192*(TQ+23)<=20000*TQ) Hd))) (E (W:0<=TQ*eQ P Q)))
lemma bEjP {j:Nat} (hj:2<=j) {v r:Nat} (hv:v∈mI P Q j) (hr:r∈mI P Q (j-1)) [DP (inSj P Q Y j)]:
 let P1:=mP P Q j;let Q1:=mQ Q j;let p:=mP P Q (j-1);let q0:=mQ Q (j-1);let H:=Hj P Q j;let h:=Hj P Q (j-1);let k:=cn ((v/H)/(r/h))
 exp (-2*A j*v/H)*exp (A (j-1)*r/h)^(2*k)*(∫t in (-T)..T,‖(Qp (lt c) p q0 h r t)^k*Rp (lt c) (inSj P Q Y j) X P1 Q1 H v t‖^2)<=1000*exp 122*(T/X+1)*q0^2*(log Q1)^2*exp (-1/(40*j^2)*log P1):=by
 classical
 intro P1 Q1 p q0 H h k;have ⟨_,_,hP,pQ,lQ,_⟩:=hM;obtain ⟨hH,hh,pg,PQ1,QP,PQj,qp,lp,lq,lP,l0,nf⟩:=jS hP pQ hj lQ;set x:R:=↑X;let f:=lt c
 have P1':(1:R)<=P:=E (ae 1000);have xp:0<x:=np O;have Hp:0<H:=C;have hp:0<h:=C;have jR:(2:R)<=j:=Em hj
 set a:=v/H;set b:=r/h;set c4:=1/(40*(j:R)^2);have rl:log p-1<=b:=C2 (mLo hp hr) (d1_ hp (C:1<=h));have bp:0<b:=C;have ap:0<a:=C2 (mLo Hp hv) (d1_ Hp (C:1<=H))
 have hk:1<=k:=ceil_pos.2 (dp ap bp);have kl:=(cE (a:=a/b) W).le;set Lr:=Lv h r;set L0:=Lv H v;have L1:10<=Lr:=D (E (ae 10)) (el (C:10<=b));set Y1:=fn Lr;have Y0:10<=Y1:=lF L1;set N':=cn ((2:R)^(k+1)*Lr*x)
 have hm:=prime_power_moment (P_set:=Ps p q0 h r) (M_set:=Ms X H v) (O:2<=Y1) hk (O:1<=X) (nci (D (N2 (mm (oP (N:(1:R)<=2) (n:=k+1)) L1) xp:x<=(2:R)^(k+1)*Lr*x) (ce _)))
  (λz hz=>by obtain ⟨u,w,h3⟩:=mPs hh hz;exact ⟨u,nci (D (fl (ep _)) w),Em (by dsimp[Y1];push_cast;linarith[h3,nc Y0,fL Lr]:(z:R)<=↑(2*Y1))⟩)
  (λ_=>c1) (λpt hpt m hm=>by
   have p1:Lr^k<=↑(∏i,pt i):=by rw[Nat.cast_prod];exact V (by dsimp[Lr,Lv,mrLv];simp[Fintype.card_fin]) (prod_le_prod (λ_ _=>ep _) λi _=>(G (hpt i)).2.1)
   have ⟨Lg,Ll⟩:L0<=Lr^k/\Lr^k<=L0*Lr:=(by dsimp[L0,Lr,Lv,mrLv];rw[<-eM,<-eA];exact ⟨el (E ((div_le_iff₀ bp).1 (ce (a/b)))),el (by have:=B kl bp.le;rw[add_mul,oM,div_mul_cancel₀ _ bp.ne'] at this;linarith)⟩)
   refine mi (le_of_lt (Em (by rw[cast_mul];have:=mul_lt_mul_of_pos_left (Nat.lt_of_floor_lt (i1 hm)) (eP a);rw[mrLv,mul_div_cancel₀ _ (eP _).ne'] at this;have z:exp a<=↑(∏i,pt i):=Lg.trans p1;exact N3 this z (nn m):(X:R)<↑((∏i,pt i)*m)))) (nci (D (?_:↑((∏i,pt i)*m)<=(2:R)^(k+1)*Lr*x) (ce _)))
   have p2:↑(∏i,pt i)<=(2*Lr)^k:=by rw[Nat.cast_prod];exact U (prod_le_prod (λ_ _=>nn _) λi _=>(E (mPs hh (hpt i)).2.2:(pt i:R)<=2*Lr)) (by simp[Fintype.card_fin])
   rw[cast_mul];exact D (U (mm p2 (D (nc (i2 hm)) (fl (dn (mn z2.le xp.le) (ep _))))) (by rw[mW,pow_succ];ring:(2*Lr)^k*(2*x/L0)=(2:R)^(k+1)*x*(Lr^k/L0))) (U (L (dl (U Ll (mC ..)) (eP _))) Z))
  f (λm=>if inSj P Q Y j m then f m/(↑(wP P1 Q1 m+1):K) else 0) (λz _=>t1 c z) (λm _=>nR' (t1 c) P1 Q1 _ m) hT
 have f1:T/x+12*N'/x<=48*(T/x+1)*((2:R)^k*q0):=by have hN:(N':R)<=2*((2:R)^k*Lr*x)+1:=U (cE (a:=(2:R)^(k+1)*Lr*x) W).le (by rw[pow_succ];ring);rw[<-add_div];exact dl (by rw[(Fs:48*(T/x+1)*((2:R)^k*q0)*x=48*T*((2:R)^k*q0)+48*((2:R)^k*q0*x))];nlinarith only[hN,B (L (mLv hp C hr) (p0 z2.le k)) xp.le,mm (oP (N:(1:R)<=2) (n:=k)) (C:1<=q0),n1 (O:1<=X),hT,xp]) xp
 have hf:(2:R)^k*(k.factorial:R)^2<=(log Q1)^2*exp (c4*a):=(by set L1:=log Q1;set M:=log L1;have u:=log_pos (C:1<L1);exact D (L (qL (Em (Nat.factorial_le_pow k)))) (V (by rw[mW,<-pow_mul,mC k 2,pow_mul]:(2:R)^k*(↑k^k)^2=(2*k^2)^k) (D (pL (N2 l0 (qL (C2 kl (dd (mHi Hp C hv) (C:999<=b)):(k:R)<=L1/10)):2*(k:R)^2<=L1^2)) (V (by rw[eM,<-e2,eL (C:0<L1)]:(L1^2)^k=exp (k*(2*M))) (U (el (N4 (B (C:2*(k:R)<=2*(a/b+1)) u.le) (L (D (dL u.le C rl) (dl nf)) (mn z2.le ap.le)) (Z:2*(a/b)*M=2*a*(M/b)) (by dsimp[c4];ring:2*a*(1/(80*j^2))=c4*a):k*(2*M)<=2*M+c4*a)) (by rw[eA,<-e2,eL (C:0<L1)]))))))
 let E0:=exp (-2*A j*v/H)*exp (A (j-1)*r/h)^(2*k)
 have hc:E0*exp (c4*a)<=exp 2*q0*exp (-c4*log P1):=(by have d:2*(A (j-1)-A j)+c4<=-c4:=(by dsimp[A,c4];rw[cB O];have:0<(j:R):=C;have:0<(j:R)-1:=C;exact V (Fr:_=-(1/(20*(j:R)*(j-1)))+1/(40*j^2)) (U (aL (neg_le_neg (od (N1 jR:20*(j:R)*(j-1)<=20*j^2) (N1 jR))) r_) Fr));dsimp[E0];rw[<-eM,<-eA,<-eA];have ⟨a0,a2⟩:=Ab (O:1<=j-1);have h1:k*b<=a+b:=(by have:=B kl bp.le;rwa[add_mul,oM,div_mul_cancel₀ _ bp.ne'] at this);exact U (el (by linarith[(C3 (mm (E a2:2*A (j-1)<=1) (mHi hp C hr)) (L h1 (E a0:0<=2*A (j-1))) (by push_cast;dsimp[b];ring:↑(2*k)*(A (j-1)*r/h)=2*A (j-1)*(k*b)):↑(2*k)*(A (j-1)*r/h)<=2*A (j-1)*a+log q0),(N4 (by dsimp[a,P1];exact mLo Hp hv:log P1-1/H<=a) (d1_ Hp (C:1<=H)) (d1_ W (N1 jR):c4<=1) (W:0<=c4):-c4*a<=1-c4*log P1),B d ap.le,show -2*A j*v/H+2*A (j-1)*a+c4*a=(2*(A (j-1)-A j)+c4)*a by dsimp[a];ring]:-2*A j*v/H+↑(2*k)*(A (j-1)*r/h)+c4*a<=2+log q0+(-c4*log P1))) (by rw[eA,eA,eL qp]))
 calc E0*(∫t in (-T)..T,‖(Qp f p q0 h r t)^k*Rp f (inSj P Q Y j) X P1 Q1 H v t‖^2)<=768*exp 120*(T/x+1)*q0*(E0*((2:R)^k*(k.factorial:R)^2)):=U (L (D hm (L f1))) Z
  _<=1000*exp 120*(T/x+1)*q0*(log Q1)^2*(E0*exp (c4*a)):=U (mm (B (B (B (N:(768:R)<=1000)))) (L hf)) Z
  _<=_:=U (L hc) (by dsimp[c4,x];rw[(N:(122:R)=120+2),eA,<-neg_div];ring)
lemma bEj {j:Nat} (hj:2<=j) (jJ:j<=mrJ Q Y) (qX:mQ Q j<=X/4) {s:Set R} (ms:MS s) (hs:s⊆Sc (-T) T) (sm:∀t∈s,mSm (lt c) P Q j t) (lg:∀t∈s,mLg (lt c) P Q (j-1) t):
 letI:=cD (iS P Q Y);∫t in s,‖Fp (lt c) (iS P Q Y) X t‖^2<=10^6*exp 130*(T/X+1)*((1/j^2)*eQ P Q):=by
 classical
 have ⟨_,_,hP,pQ,lQ,_⟩:=hM;obtain ⟨Pp,_,_,_,_,l1',_,_⟩:=pqB hP pQ;obtain ⟨hH,hh,pg,PQ1,QP,PQj,qp,_,lq,lP,l0,nf⟩:=jS hP pQ hj lQ;set x:R:=↑X;set P1:=mP P Q j;set Q1:=mQ Q j;set p:=mP P Q (j-1);set q0:=mQ Q (j-1);set H:=Hj P Q j;set h:=Hj P Q (j-1)
 have xp:0<x:=np O;have jR:(2:R)<=j:=Em hj;have jp:0<(j:R):=C;let f:=lt c;have n0':=mr_not_too_close hj hP pQ.le;have hr:=rJ c hX hM hT (mi O jJ) qX ms hs
 set I':=Ix P1 Q1 H;set J':=Ix p q0 h;let B':=1000*exp 122*(T/x+1)*q0^2*(log Q1)^2*exp (-1/(40*j^2)*log P1)
 have sQ':∑v∈I',∫t in s,‖Qp f P1 Q1 H v t*Rp f (inSj P Q Y j) X P1 Q1 H v t‖^2<=I'.card*J'.card*B':=U (sI (J'.card*B') (s:=I') λv hv=>by let Rv:=Rp f (inSj P Q Y j) X P1 Q1 H v;let tm (r:Nat) (t:R):=let k:=cn ((v/H)/(r/h));exp (-2*A j*v/H)*exp (A (j-1)*r/h)^(2*k)*‖(Qp f p q0 h r t)^k*Rv t‖^2;have tc r:Ct (tm r):=cC.mul (cN2 (((cQ f p q0 h r).pow _).mul (cR f _ X P1 Q1 H v)));have iT r (_:r∈J'):=io (tc r) hs;have hi:=sM (io (cQR f _ X P1 Q1 H v) hs) (iF J' iT) ms (λt ht=>by obtain ⟨r,hr,rl⟩:=lg t ht;let k:=cn ((v/H)/(r/h));have g1:=oP (V (by rw[<-eA,(Z:A (j-1)*r/h+-A (j-1)*r/h=0),exp_zero]) (L rl.le)) (n:=2*k);rw[mW] at g1;exact D (by dsimp[tm];rw[nMq,nMq,norm_pow,<-pow_mul,mC k 2];exact D (U (B (U (qL (sm t ht v hv) (n0 _)) (by rw[e2];congr 1;ring:exp (-A j*v/H)^2=exp (-2*A j*v/H)))) (m1 _).symm) (U (L g1) Z):‖Qp f P1 Q1 H v t*Rv t‖^2<=tm r t) (single_le_sum (f:=λr=>tm r t) (λ_ _=>by dsimp[tm];positivity) hr));rw[iS' J' iT] at hi;exact D (D hi (sl λr _=>sIi (tc r) (λ_=>by dsimp[tm];positivity) hT hs)) (sI B' λr hr=>by dsimp[tm];rw[iI];exact bEjP c hX hM hT hj hv hr)) (mA ..).symm
 have cI':=cIx (P:=P1) (Q:=Q1) (H:=H) (N2 hH l0);have cJ':(J'.card:R)<=2*H*log Q1:=C2 (cIx (P:=p) (Q:=q0) (H:=h) (N2 hh lq)) (mm (dR (B (qL (nc (Nat.sub_le j 1)))) W) (lL (QP.trans PQj).le):h*log q0<=H*log Q1)
 have q5:(log Q1)^5<=q0^(1/8:R):=U (pL (U (lEL (D nf (mm (od (N1 jR:(40:R)<=80*j^2)) (E (lL PQ1.le)))) C) (eR qp))) (rpn' qp.le)
 have H3:H^3<=j^6*q0^(3/5:R):=U (pL (D (dS W (r1 C N)) (L (D (rL (pg.trans PQ1.le)) (re (z:=1/5)))))) (by rw[mW,rpn' qp.le (z:=3/5)];ring)
 have cr:exp (-1/(40*j^2)*log P1)<=1/(j^8*q0^4):=U (el (by rw[log_mul W W,log_pow,log_pow];exact C2 n0' (Z:-1/(40*j^2)*log P1=-(1/2)*(1/(20*j^2)*log P1)):-1/(40*j^2)*log P1<=-log (j^8*q0^4))) (by rw[exp_neg,eL W,oD])
 have er:1/H+1/P1+1/x<=3*((1/j^2)*eQ P Q):=(by have Pg:(j:R)^2*P<=P1:=(by rw[<-eL (mp (sQ jp) Pp)];exact eLL (by rw[log_mul (sQ jp).ne' Pp.ne',log_pow];push_cast;nlinarith only[n0',d1_ W (N1 jR:1<=20*(j:R)^2),lP,lq,l1',lL (pg.trans PQ1.le),lN (n1 (n:=j))]) (qp.trans QP));exact C3 (show 1/H=(1/j^2)*eQ P Q by dsimp[H,Hj,eQ];exact Fs) (D (U (od Pg) (one_div_mul_one_div _ _).symm) (L (e1P hP pQ))) (od (C:P1<=x)))
 refine D hr (D (aL (L er) (D (D (L sQ') (U (by dsimp[B'];exact mm (L cI') (mm (mm cI' cJ') (L cr))) (Z:_=16000*exp 122*(T/x+1)*(H^3*q0^2*(log Q1)^5*(1/(j^8*q0^4)))))) (L (D (B (mm (mm H3 (r_ (a:=q0^2))) q5) W) (D (V (Z:_=j^6*(q0^(3/5:R)*q0^2*q0^(1/8:R))*(1/(j^8*q0^4))) (B (L (U (V (by rw[rA qp,rA qp,rpow_two]) (re:q0^(3/5+2+1/8:R)<=q0^(3:R))) (by rw[<-rN];exact N))))) (V (Fs:j^6*q0^3*(1/(j^8*q0^4))=1/j^2*(1/q0)) (L (D (od (pg.trans PQ1.le)) (e1P hP pQ))))))))) ?_)
 dsimp[x];nlinarith only[el (N:(122:R)<=130),E0 (x:=130),(W:0<=(T/x+1)*((1/j^2)*eQ P Q))]
end
def cD1:=ch halasz_int_dyadic
def cX2:=ch two_pow_mrJ_le
def cP0:=ch halasz_primes
def cP1:=ch (cS halasz_primes).2.2
def cW0:=ch halasz_weighted_liouville
def aQ0:R:=max (10^8) ((10^6/cP0)^(10:Nat))
def xW0 (m:Nat) (h:1<=m):=ch ((cS halasz_weighted_liouville).2 m h)
def cS1:R:=100*cD1+100
def cQ1:R:=288*cP1*exp 60
def cR1:R:=cW0+4
def cU:R:=cS1+cQ1*cR1^2
lemma hD1:0<cD1:=(cS halasz_int_dyadic).1
lemma hP1:0<cP1:=(cS (cS halasz_primes).2.2).1
lemma hW0:0<cW0:=(cS halasz_weighted_liouville).1
section
variable {X:Nat} {T:R} (hT2:2<=T) (hTX:T<=X) {q:Nat} (c:DC q) {Ts:F R} (ws:WS Ts) (hT:∀t∈Ts,|t|<=T)
include hT2 hTX ws hT
omit hTX in
lemma plv {M v0:R} {S:F Nat} {Tu:F R} (M2:2<=M) (hX:exp (exp (10^8))<=X) (hv:1<=v0) (hS:∀p∈S,p.Prime/\M<=p/\(p:R)<=2*M) (MX:M<=X) (hTu:Tu⊆Ts) (hl:∀t∈Tu,v0⁻¹<=‖Dp (lt c) S (1+I*t)‖) (k8:80*(↑(max 1 (cn (log T/log M))):R)<=log X):
 let k:=max 1 (cn (log T/log M));(Tu.card:R)<=v0^(2*k)*(log X)^(k:R)*(log X)^(4:R):=by
 set x:R:=↑X;obtain ⟨xp,_,_,_,lp,l8⟩:=mSc hX;set l:=log x;intro k
 have pv:(Tu.card:R)<=v0^(2*k)*((80:R)^k*k^k)*(10^6*(k*log (2*M)+1)):=U (prime_large_values (V:=v0) (Tset:=Tu) (lt c) (t1 c) M2 hT2 hv hS (λa ha b hb=>ws a (hTu ha) b (hTu hb)) (λt ht=>hT t (hTu ht)) hl) Z
 exact D pv (mm (mm r_ (by rw[<-mW,<-rN];exact rL k8 W (nn k):(80:R)^k*k^k<=l^(k:R))) (D (N3 (mm (E (nn k):(k:R)<=l) (l2l (mp z2 (C:0<M)) (N2 MX (C2 (ae l) (eL xp):12<=x):2*M<=x^2)) (lN (C:1<=2*M)) lp.le) (qL l8) (Z:l^4=(l^2)^2)) (by norm_cast:l^(4:Nat)<=l^(4:R))) (mn W (E (mn (nn k) (lN (C:1<=2*M))))))
section
variable {Y P Q:R} (hJ2:(2:R)^mrJ Q Y<=(log X)^(1/10000:R)) (Xb:exp (exp (10^8))<=X) (hM:MP X Y P Q) (ul:∀t∈Ts,mLg (lt c) P Q (mrJ Q Y) t)
include hJ2 Xb hM ul
lemma bUc:(Ts.card:R)<=(X:R)^(49/100:R):=by
 classical
 obtain ⟨Yl,Yh,hP,pQ,lQ,qY⟩:=hM;obtain ⟨_,_,_,_,Q2,_,_,_⟩:=pqB hP pQ;set x:R:=↑X;obtain ⟨xp,_,_,_,lp,l8⟩:=mSc Xb;set l:=log x;set ll:=log l
 set J:=mrJ Q Y;have hJ:=mrJ_spec Q2 qY;set P1:=mP P Q J;set Q1:=mQ Q J;set H:=Hj P Q J;set I':=Ix P1 Q1 H;let f:=lt c
 have H4:=hG4 hP pQ hJ.1 lQ;have Qp:0<Q1:=eP _;have Qg:=(mPG hP pQ hJ.1).2;have Pg:l^(20:R)<=P1:=mrP_last_ge hP pQ.le lQ qY Yl ((el (E (ae (10^8)))).trans Xb);have Ql:Q1<=exp √l:=hJ.2.1.trans (el (sqrt_le_sqrt (lL Yh (ltL (sqrt_pos.2 xp) Yl))))
 have q4:Q1*l^(4:R)<=x^(1/200:R):=D (U (mm Ql (V (by rw[<-eR lp]:l^(4:R)=exp (4*ll)) r_)) (eA ..).symm) (U (el (by have h1:=llR (b:=kh) Xb N;rw[<-sR] at h1;exact N3 h1 (cSq (C:(1000:R)^2<=l)) (sq_sqrt lp.le))) (eR xp))
 have QX:Q1<=x:=D Ql (eLL (by rw[sL lp.le];exact N1 l8) xp)
 let Tr r:=Ts.filter λt=>mT P Q J r<‖mQp f P Q J r t‖
 have cr r (hr:r∈I'):(Tr r).card<=x^(48/100:R):=(by
  set M':=Lv H r;set m:=log M';let a:=A J;have Hp:0<H:=C;have mQ':=mLv Hp (C2 (Q2.trans Qg) (ae 2)) hr
  have lM':19*ll<=m:=(by dsimp[m,M',Lv,mrLv];rw[lE];have h3:=lL Pg;rw[log_rpow lp] at h3;exact C2 (mLo Hp hr) (d1_ Hp (C:1<=H)))
  have M2:2<=M':=C2 (eLL (C:2<=m) (eP _)) (ae 2);let v0:=exp (a*r/H);let k:=max 1 (cn (log T/m))
  have kl:(k:R)<=l/m+1:=(by dsimp[k];rw[Nat.cast_max];exact max_le (Pc (dn lp.le (C:0<=m))) (C2 (cE (dn (lN (C:1<=T)) (C:0<=m))).le (dR (lL hTX) (C:0<=m))))
  have ks:(k:R)<=1/18*l/ll:=by linarith[kl,dL lp.le C lM',(lD (N4 (llR (b:=kh) Xb N:ll<=l^kh) (rA1 lp (y:=kh) (z:=kh)) (U (cSq (C:(342:R)^2<=l)) (sR _)) (rP lp kh)) (C:0<ll):1<=1/342*l/ll),(Z:l/(19*ll)+1/342*l/ll=1/18*l/ll)]
  have pv:=plv (v0:=v0) (Tu:=Tr r) hT2 c ws hT M2 Xb (E0 (dn (mn (Ab hJ.1).1 (nn r)) Hp.le)) (λp hp=>by obtain ⟨u,w,_⟩:=mPs H4 hp;exact ⟨u,w,C⟩) (mQ'.trans QX) (filter_subset _ Ts) (λt ht=>by dsimp[v0];rw[<-exp_neg,(Z:-(A J*r/H)=-A J*r/H)];exact (G ht).2.le) (by have:=L (d1_ (C:0<ll) (C:80*(1/18:R)<=ll)) lp.le;exact E (Z:l*(80*(1/18:R)/ll)=80*(1/18*l/ll)))
  have vk:v0^(2*k)<=x^(41/100:R)*Q1:=(by dsimp[v0];rw[<-eM];have h1:k*(r/H)<=l+m:=(by have hl:m=r/H:=lE _;rw[<-hl];have:=B kl (C:0<=m);rwa[add_mul,oM,div_mul_cancel₀ _ (C:m≠0)] at this);exact U (el (y:=41/100*l+log Q1) (by push_cast;rw[(Z:2*↑k*(a*r/H)=2*a*(k*(r/H)))];exact D (mm (Ab hJ.1).2 h1) (E (lL mQ'):(41/100:R)*(l+m)<=41/100*l+log Q1))) (by rw[eA,eR xp,eL Qp]))
  have lk:l^(k:R)<=x^(6/100:R):=V (eR lp).symm (U (el (by have:=B ks (C:0<=ll);rw[div_mul_cancel₀ _ C] at this;linarith:k*ll<=6/100*l)) (eR xp))
  exact D (U (D (U (D pv (B (mm vk lk))) (Z:_=x^(41/100:R)*x^(6/100:R)*(Q1*l^(4:R)))) (L q4)) (by rw[<-rA xp,<-rA xp];exact N:x^(41/100:R)*x^(6/100:R)*x^(1/200:R)=x^(475/1000:R))) re)
 have Hle:H<=l^2*Q1:=D (D (dS W (r1 C N)) (L (D (rE C N) (pQ.le.trans Qg)))) (B (qL (D (Em (Nat.lt_two_pow_self (n:=J)).le:(J:R)<=(2:R)^J) (D hJ2 (rE C N)))))
 have Ic:(I'.card:R)<=x^(1/100:R):=D (U (D (cIx (P:=P1) (Q:=Q1) (H:=H) (N2 H4 (lG (Q2.trans Qg)))) (U (mm (mm (C:2<=l) Hle) (D (U (lL Ql) (lE _)) (by rw[sL lp.le];exact N1 l8):log Q1<=l) (E (lG (Q2.trans Qg)))) (Z:l*(l^2*Q1)*l=Q1*l^4))) (by norm_cast)) (D q4 re)
 exact U (D (D (U (nc ((cL (t:=I'.biUnion Tr) λt ht=>by obtain ⟨r,hr,h⟩:=ul t ht;exact mem_biUnion.2 ⟨r,hr,F2 ht h⟩).trans card_biUnion_le)) (Nat.cast_sum ..)) (sI _ cr)) (B Ic (r0 xp.le (48/100)))) (rA_ xp (y:=1/100) (z:=48/100) (w:=49/100))
lemma bUS {v:Nat} (hv:v∈iU X):
 letI:=cD (iS P Q Y);(HQ X)^2*∑t∈Ts.filter λt=>‖qU (lt c) X v t‖<(log X)^(-k10),‖qU (lt c) X v t*rU (lt c) (iS P Q Y) X v t‖^2<=cS1*(log X)^(-k0):=by
 classical
 have hC:=hD1;set x:R:=↑X;let f:=lt c;obtain ⟨xp,X1,_,_,lp,l8⟩:=mSc Xb;obtain ⟨_,_,_,qX,_⟩:=pqU N Xb;obtain ⟨Mp,MQ,_,_⟩:=uMv N Xb hv
 set l:=log x;set p0:=PU X;set q0:=QU X;set h0:=HU X;let Qv:=qU f X v;let Rv:=rU f (iS P Q Y) X v;let TS:=Ts.filter λt=>‖Qv t‖<l^(-k10);set M:=fn (x/Lv h0 v)
 have Mg:=mLb X1 Mp (MQ.trans qX) (cRp xp C) (z:=998/1000);have M1:1<=M:=Em ((r1 X1 N).trans Mg);have Mp':0<(M:R):=np M1
 let cR:Nat->K:=λm=>if iS P Q Y m then f m/(↑(wP p0 q0 m+1):K)/(m:K) else 0
 have hR m (hm:M<=m):‖cR m‖<=1/M:=(by dsimp[cR];split_ifs;rw[nD,kN];exact D (dR (by simpa only[if_true] using nR' (t1 c) p0 q0 (λ_=>True) m) W) (od (nc hm) Mp');simp)
 have Rs t:‖Rv t‖^2<=2*‖Dp cR (Icc M (2*M)) (I*t)‖^2+8/M^2:=(by have hd:=msD (X:=X) (H:=h0) (v:=v) (λm=>cR m*(m:K)^(-(I*t))) (B':=1/M) (λm hm=>by rw[nM,Complex.norm_natCast_cpow_of_pos (M1.trans hm)];simpa using hR m hm);change ‖Dp cR (Ms X h0 v) (I*t)-Dp cR (Icc M (2*M)) (I*t)‖<=_ at hd;rw[(by dsimp[Rv,rU,Rp,mrRpoly];rw[dO _ (Ms X h0 v) (λ_ h=>c1 h) t];exact sc λm _=>by dsimp[cR,wP,p0,q0];split_ifs <;> simp:Rv t=Dp cR (Ms X h0 v) (I*t))];exact C3 (qT (u:=Dp cR (Ms X h0 v) (I*t)) (v:=Dp cR (Icc M (2*M)) (I*t))) (qL hd) (Z:2*(2*((1:R)/M))^2=8/(M:R)^2))
 have Tc:(TS.card:R)*√T*log (2*T)<=M:=D (U (mm (mm (D (nc (cL (filter_subset _ Ts))) (bUc hT2 hTX c ws hT hJ2 Xb hM ul)) (by rw[sR];exact rL hTX:√T<=x^kh)) (D (l2l C (N2 hTX (C2 (ae l) (eL xp):2<=x):2*T<=x^2)) (U (mm (cRp xp C:(2:R)<=x^(2/1000:R)) (lLe xp (y:=3/1000) N (cRp xp C))) (rA_ xp (y:=2/1000) (z:=2*(3/1000)) (w:=8/1000)))) (lN C)) (by rw[<-rA xp,<-rA xp];exact N)) Mg
 have sR':∑t∈TS,‖Rv t‖^2<=10*cD1+8:=(by have h2:=D ((cS halasz_int_dyadic).2 cR M1 Subset.rfl hT2 (Tset:=TS) (λa ha b hb=>ws a (G ha).1 b (G hb).1) (λt ht=>hT t (G ht).1)) (U (mm (L (C:M+TS.card*√T*log (2*T)<=2*M)) (D (sI ((1/M)^2) λm hm=>qL (hR m (v1 hm))) (U (B (by norm_cast;rw[cI];omega:((Icc M (2*M)).card:R)<=(2:R)*M)) (Fs:(2:R)*M*(1/M)^2=2/M))) (sn λ_ _=>s0 _)) (Fr:cD1*(2*M)*(2/M)=4*cD1));have h3:TS.card*((8:R)/M^2)<=8:=(by rw[<-mul_div_assoc];exact dl (N2 (N3 Tc (V (oM 1).symm (mm (cSq (C:(1:R)^2<=T)) (lG (E E1:exp 1<=2*T)))) (nn TS.card):(TS.card:R)<=M) (n1 M1)) W);exact E (U (sl (s:=TS) λt _=>Rs t) (by rw[sum_add_distrib,<-mU,sum_const,nsmul_eq_mul])))
 have Hq:(HQ X)^2<=l^(4:R):=by dsimp[HQ,QU];rw[lE];exact U (qL (U (mm (rE C N) (dS lp.le (C:1<=log l))) (sq l).symm)) (by rw[<-pow_mul,<-rN];exact N)
 exact D (U (mm Hq (D (U (sl λt ht=>by rw[nMq];exact B (U (qL (G ht).2.le) (rpn' lp.le (z:=-200)))) (mU ..).symm) (L sR')) (sn λ_ _=>s0 _)) (by rw[<-mA,<-rA lp]:l^(4:R)*(l^(-(200:R))*(10*cD1+8))=l^(4+-(200:R))*(10*cD1+8))) (U (mm (re (y:=4+-(200:R)) (z:=-k0)) (by dsimp[cS1];linarith:10*cD1+8<=cS1)) (mC ..))
end
lemma uQ (Xb:exp (exp aQ0)<=X) {v:Nat} (hv:v∈iU X):
 (HQ X)^2*∑t∈Ts.filter λt=>(log X)^(-k10)<=‖qU (lt c) X v t‖,‖qU (lt c) X v t‖^2<=cQ1*(log X)^(3/2000:R):=by
 classical
 have hc0:0<cP0:=(cS halasz_primes).1;have:=hP1;have hA:(10^6:R)<=aQ0:=D N (lM _ _)
 set x:R:=↑X;obtain ⟨xp,X1,_,llA,lp,lAb⟩:=mSc Xb;obtain ⟨_,_,_,qX,_⟩:=pqU hA Xb;obtain ⟨Mp,MQ,Ml,M2⟩:=uMv hA Xb hv
 set l:=log x;set ll:=log l;set p0:=PU X;set q0:=QU X;set h0:=HU X;let Qv:=qU (lt c) X v;let TL:=Ts.filter λt=>l^(-k10)<=‖Qv t‖;set M:=Lv h0 v
 have l8:(10^8:R)<=l:=(lM _ _).trans lAb;have H4:4<=h0:=lRp Xb hA;have H0:0<h0:=C;have lk:(2000:R)<=l^kh:=U (cSq (C:(2000:R)^2<=l)) (sR _);have l1':l^kh<=l^k1:=re;have lm:100<=log M:=C
 have Sp p (hp:p∈Ps p0 q0 h0 v):p.Prime/\M<=p/\(p:R)<=2*M:=by obtain ⟨u,w,_⟩:=mPs H4 hp;exact ⟨u,w,C⟩
 have Tc:(TL.card:R)<=exp (1000*l^k2*ll):=(by let k:=max 1 (cn (log T/log M));have kl:(k:R)<=3*l^k2:=(by dsimp[k];rw[Nat.cast_max];exact max_le (Pc (r1 C N:(1:R)<=l^k2)) (C2 (cE (dn (lN (C:1<=T)) (C:0<=log M))).le (dl (D (lL hTX C) (V (rA1 lp (y:=k2) (z:=k1)).symm (U (L Ml) (Z:l^k2*(2*log M)=(2*l^k2)*log M)))))));have pv:=plv (v0:=l^k10) (Tu:=TL) hT2 c ws hT M2 (D (el (el (lM _ _))) Xb) (r1 C N) Sp (MQ.trans (qX.trans (rE X1 N))) (filter_subset _ Ts) (λt ht=>by have:=(G ht).2;rwa[<-rNg lp.le]) (N5 kl lk l1' (rA1 lp (y:=k2) (z:=k1)) (rP lp k2));exact D (U pv (by rw[rpn lp.le,<-rA lp,<-rA lp,<-eR lp]:(l^k10)^(2*k)*l^(k:R)*l^(4:R)=exp ((k10*↑(2*k)+↑k+4)*ll))) (el (B (by push_cast;dsimp[k10];linarith[kl,(r1 C N:(1:R)<=l^k2)]) (lN C))))
 set S':=log (M+T+12);have l2':ll<=l^k2:=llR (b:=k2) Xb hA;have l1'':=U (L l2' (r0 lp.le k2)) (rA_ lp (y:=k2) (z:=k2) (w:=k0))
 have dc:TL.card*(S'^(0.87:R)*exp (-cP0*log M*S'^(-k6)))<=1:=(by
  have lS:S'<=2*l:=l2l C (N3 (MQ.trans (qX.trans (rE X1 N))) hTX (C2 (ae l) (eL xp):12<=x));have Sn:=lN (C:1<=M+T+12)
  have h2:(cP0/4)*l^(1/10:R)<=cP0*log M*S'^(-k6):=D (U (L (D (re (by linarith only[l8])) (V (rA lp k1 (-k6)) r_))) (Z:(cP0/4)*(l^k1*l^(-k6))=(cP0/2*l^k1)*(1/2*l^(-k6)))) (D (U (mm (L Ml (dn hc0.le z2.le)) (B (V (by rw[oD,<-rpow_neg_one]) (re N N):1/2<=(2:R)^(-k6)))) (by rw[mul_rpow z2.le lp.le];ring)) (L (rpow_le_rpow_of_nonpos (log_pos C) lS N)))
  have bc:=lRi (k:=10) ((uM _ _).trans (llA.trans (llR (b:=kh) Xb hA))) W;rw[<-rM lp.le,(N:kh*(1/↑(10:Nat))=1/20)] at bc
  have rhs:=L (D (B bc) (rAe lp (y:=1/20) (z:=k0) (w:=1/10))) (dn hc0.le (N:(0:R)<=4));rw[<-mA,show cP0/4*(10^6/cP0)=250000 by field_simp;norm_num] at rhs
  exact U (D (U (mm Tc (mm (D (D (rL lS Sn) (rE (C:1<=2*l) N)) (U (B (E (ae 1):(2:R)<=exp 1)) (by rw[eA,show exp ll=l from eL lp,mC]):(2*l)<=exp (ll+1))) (el (E h2:-cP0*log M*S'^(-k6)<=-((cP0/4)*l^(1/10:R)))))) (by rw[<-eA,<-eA];congr 1;ring:_=exp (1000*l^k2*ll+(ll+1)-(cP0/4)*l^(1/10:R)))) (el (C3 (C3 l1'' (D l2' (re (y:=k2) (z:=k0))) (r1 (C:1<=l) (N:(0:R)<=k0)):1000*l^k2*ll+(ll+1)<=2000*l^k0) rhs (rP lp k0)))) exp_zero)
 have sp:∑p∈Ps p0 q0 h0 v,‖lt c p/(p:K)‖^2/log p<=24*exp 60/(M*h0*(log M)^2):=(by
  have HL:h0<=M^k4:=(by rw[<-eR Mp];refine lEL ?_ W;dsimp[h0,HU];change log (l^k2)<=_;rw[log_rpow lp];have ll2:ll<=l^kh:=llR (b:=kh) Xb hA;dsimp[k4,k2];exact C3 Ml ll2 l1')
  have MH:=lD (U (L HL) (rA1 Mp (y:=3/4))) H0;have M3:(75:R)<=M^(3/4:R):=cRp Mp C;let x0:=fn M-1;let y0:=cn (2*(M/h0))+2;let q:=fn ((y0:R)^k4)
  have Yl:(y0:R)<=3*(M/h0):=(by dsimp[y0,cn];exact Pc (cE (a:=2*(M/h0)) W).le);have Y1:M^(3/4:R)<=y0:=(by dsimp[y0,cn];exact Pc (ce (2*(M/h0))))
  have Qc:q^3<=y0:=nci (by push_cast;exact D (U (pL (fl W)) (rpn (nn y0))) (rE (C:(1:R)<=y0) N))
  have QM:(q:R)<M:=lt_of_pow_lt_pow_left₀ 3 Mp.le (N5 (by simpa using nc Qc:(q:R)^3<=y0) Yl (dL Mp.le z2 (C:2<=h0)) (C2 (ae (log M)) (eL Mp):100<=M) (s0 M))
  have hs:=EDP.M02b.sieve_rough_Ioc_le (X:=x0) (Y:=y0) (P:=2) (Q:=q) r_ (lF (lRi (k:=4) (C:(2:R)^4<=(y0:R)))) Qc;rw[Nat.cast_ofNat] at hs
  have lQ:log M/8<=log q:=(by have h1:M^(3/16:R)<=(y0:R)^k4:=V (by rw[<-rM Mp.le];exact N) (rL Y1 (r0 Mp.le _) (N:(0:R)<=k4));have:=lL (N5 (fL ((y0:R)^k4)) h1 (cRp Mp C:(2:R)<=M^(1/16:R)) (r1 (C:1<=M) (N:(0:R)<=1/8)) (rA_ Mp (y:=1/8) (z:=1/16) (w:=3/16)):M^(1/8:R)<=q);rw[log_rpow Mp] at this;linarith)
  have pc:(Ps p0 q0 h0 v).card<=24*exp 60*(M/h0)/log M:=(by refine D (D (nc (cL (t:=(Ioc x0 (x0+y0)).filter λn=>∀r∈Icc 2 q,r.Prime->¬r∣n) λp h=>?_)) (V (by congr 2;ext;simp) hs)) (U (dd (mm (L Yl) (E l2:log 2<=1)) lQ) Z);have h':=G h;have h2:=h'.2.2;rw[lvS] at h2;have m1:1<=⌊M⌋₊:=lF (Pc (C:1<=M));have:=cB m1;simp only[mem_filter];refine ⟨mo (by have:=nci (D (fl Mp.le) h'.2.1);dsimp[x0,fn];omega) (le_of_lt (Em (by dsimp[y0,x0,fn,cn];push_cast;exact C3 (fL M) (ce (2*(M/h0))) (by dsimp[M] at *;exact (N3 h2 (eH (C:2<=h0)) Mp:(p:R)<(1+2/h0)*M).trans_eq (Z:(1+2/h0)*M=M+2*(M/h0))):(p:R)<↑(x0+y0)))),λr hr rp hd=>?_⟩;have e:=(Nat.prime_dvd_prime_iff_eq rp (G h'.1).2).1 hd;subst e;exact C2 (nc (v2 hr)) h'.2.1)
  exact U (D (sI (1/(M^2*log M)) λp hp=>U (dd (nD2 (t1 c p) Mp (Sp p hp).2.1) (lL (Sp p hp).2.1)) (div_div ..)) (B pc)) (by dsimp[M];exact Fs))
 have fh:M+TL.card*(M*S'^(0.87:R)*exp (-cP0*log M*S'^(-k6))+1)<=3*M:=(by rw[mA M,mul_add,m1,mul_left_comm (TL.card:R) M];exact C2 (L dc Mp.le) (D Tc (eLL (N5 Ml l1'' lk (rAe lp (y:=kh) (z:=k0) (w:=k1)) (rP lp k0)) Mp)))
 have Q0':∑t∈TL,‖Qv t‖^2<=72*cP1*exp 60/(h0*(log M)^2):=U (D (V (sc λt _=>by dsimp[Qv,qU,Qp,mrQpoly];rw[dO _ _ (λp hp=>(Sp p hp).1.one_le) t]) ((cS (cS halasz_primes).2.2).2 (λp=>lt c p/(p:K)) M2 hT2 Sp (Tset:=TL) (λa ha b hb=>ws a (G ha).1 b (G hb).1) (λt ht=>hT t (G ht).1))) (mm (L fh) sp (sn λp hp=>dn (s0 _) (lN (n1 (Sp p hp).1.one_le))))) (by dsimp[cP1];exact Fr)
 have hr:(log q0/log M)^2<=4*l^(2/2000:R):=U (qL (dl (D (U (by rw[lE];exact dS lp.le (C:1<=ll)) (rA1 lp (y:=k2) (z:=k1)).symm) (U (L Ml) (Z:l^k2*(2*log M)=(2*l^k2)*log M)))) (dn (by rw[lE];exact dn lp.le C) C)) (by rw[mW,rpn' lp.le (z:=2/2000)];exact N)
 exact U (D (U (L Q0' (s0 _)) (by dsimp[HQ,h0,q0];exact Fs:(HQ X)^2*(72*cP1*exp 60/(h0*(log M)^2))=72*cP1*exp 60*(h0*(log q0/log M)^2))) (L (L hr))) (by dsimp[h0,HU,cQ1];rw[<-rA_ lp (y:=k2) (z:=2/2000) (w:=3/2000)];ring)
end
lemma uR {Qm X:Nat} (hQ:1<=Qm) (hXw:xW0 Qm hQ<=X) {Y P Q T:R} (hJ2:(2:R)^mrJ Q Y<=(log X)^(1/10000:R)) (Xb:exp (exp (10^8))<=X) (hTX:T<=X) {q:Nat} (hq:1<=q) (qQ:q<=Qm) (c:DC q) {v:Nat} (hv:v∈iU X) {t:R} (ht:|t|<=T):
 letI:=cD (iS P Q Y);‖rU (lt c) (iS P Q Y) X v t‖<=cR1*(log X)^(-k5):=by
 classical
 obtain ⟨xp,X1,_,_,lp,l8⟩:=mSc Xb;obtain ⟨_,pq,_,qX,ql⟩:=pqU N Xb;obtain ⟨Mp,MQ,_,M2⟩:=uMv N Xb hv;set x:R:=↑X;set l:=log x;set p0:=PU X;set q0:=QU X;set h0:=HU X;set M:=Lv h0 v;set M0:=fn (x/M)
 have Mg:=mLb X1 Mp (MQ.trans qX) (cRp xp C) (z:=3/4);have M1:1<=M0:=Em ((r1 X1 N).trans Mg);have Mx:M0<=X:=nci (D (fl (dn xp.le Mp.le)) (dS xp.le (C:1<=M)))
 have m2:2/M0<=4*l^(-k8):=D (U (dL N lp (D (by have:=lLe xp (N:(0:R)<1/4) (cRp xp C);rwa[(N:(2:R)*(1/4)=kh)] at this:l<=x^kh) (D re Mg))) (by rw[div_eq_mul_inv,<-rpow_neg_one])) (N2 (re (x:=l) (y:=-1) (z:=-k8)) (rP lp (-k8)))
 have cR0:0<=cR1:=by have:=hW0;dsimp[cR1];linarith
 refine D (U (?_ :‖rU (lt c) (iS P Q Y) X v t‖<=l^(1/10000:R)*(cR1*l^k2*l^(-k8))) (Z:_=cR1*(l^(1/10000:R)*l^k2*l^(-k8)))) (by rw[<-rA lp,<-rA lp];exact L re)
 let Ep (Js:F Nat) (p:Nat):=∃j∈Js,mP P Q j<=p/\(p:R)<=mQ Q j
 rw[show rU (lt c) (iS P Q Y) X v t=∑Js∈(I1 (mrJ Q Y)).powerset,((-1:K)^Js.card)*∑m∈Ms X h0 v,(letI:=cD (Ep Js);exclHom (Ep Js) m)*(lt c m/(↑(wP p0 q0 m+1):K)*(m:K)^(-(1+I*t))) by dsimp[rU,Rp,mrRpoly,dirPoly];simp_rw[ite_mul,zero_mul];exact inS_incl_excl P Q Y (λ_=>c1) _]
 refine D (nI (cR1*l^k2*l^(-k8)) λJs _=>?_) (B (by rw[card_powerset,cI];simp only[Nat.add_sub_cancel];push_cast;exact hJ2:(((I1 (mrJ Q Y)).powerset).card:R)<=l^(1/10000:R)))
 rw[nM,norm_pow,norm_neg,norm_one,one_pow,oM];have hH:=(cS ((cS halasz_weighted_liouville).2 Qm hQ)).2 hXw Mg (O:M0<=2*X) hq qQ c (Ep Js) (el (cL1 l 10 C)) pq r_ (D ql (re (y:=k2) (z:=1/200))) (ht.trans hTX)
 let u:Nat->K:=λm=>exclHom (Ep Js) m*(lv m:K)*star (c m)/(↑(wP p0 q0 m+1):K)*(m:K)^(-(1+I*t))
 rw[(sc λm _=>by rw[congrArg (λinst=>@exclHom (Ep Js) inst m) (Subsingleton.elim _ _)];dsimp[u,lt];ring:∑m∈Ms X h0 v,_=∑m∈Ms X h0 v,u m)]
 have d2':=msD (X:=X) (H:=h0) (v:=v) u (B':=1/M0) λm hm=>by dsimp[u];rw[nM,nD,kN,nC (M1.trans hm)];exact D (B (d1_ np (D (by rw[mA,nM];exact mul_le_one₀ (norm_exclHom_le_one (Ep Js) m) (n0 _) (t1 c m)) n1))) (by rw[oM,<-oD];exact od (nc hm) (np M1))
 rw[<-sub_add_cancel (∑m∈Ms X h0 v,u m) (∑m∈Icc M0 (2*M0),u m)]
 change ‖∑m∈Icc M0 (2*M0),u m‖<=cW0*(log q0/log p0)*l^(-k8) at hH;change ‖(∑m∈Ms X h0 v,u m)-(∑m∈Icc M0 (2*M0),u m)‖<=2*(1/M0) at d2'
 dsimp[cR1];nlinarith only[norm_add_le ((∑m∈Ms X h0 v,u m)-(∑m∈Icc M0 (2*M0),u m)) (∑m∈Icc M0 (2*M0),u m),d2',hH,m2,B (L ql hW0.le) (r0 lp.le (-k8)),r1 (C:1<=l) (N:(0:R)<=k2),rP lp (-k8),(Z:2*((1:R)/M0)=2/(M0:R))]
lemma iSq (J:Nat):∑j∈Icc 2 J,(1:R)/j^2<=1:=by
 suffices ∀n:Nat,1<=n->∑k∈Icc 2 n,(1:R)/k^2<=1-(1:R)/n by rcases J with _|n;simp;exact C2 (this (n+1) O) (dn z1 (nn _))
 intro n hn;induction n,hn using Nat.le_induction with | base => simp | succ m hm ih => rw[sum_Icc_succ_top O];have m1:=n1 hm;exact C2 ih (by push_cast;rw[div_sub_div _ _ C C,dI (sQ C) (mp C C)];exact N1 m1:(1:R)/↑(m+1)^2<=1/m-1/↑(m+1))
lemma crU {X:Nat} (S:Nat->Prop) [DP S] (hX:exp (exp (10^6))<=X):((I2 X).filter λn=>S n/\wP (PU X) (QU X) n=0).card/X<=exp 60*(log X)^(-k3):=by
 classical
 set x:R:=↑X;obtain ⟨xp,_,_,l6',lp,l6⟩:=mSc hX;obtain ⟨P10,PQ,_,_,_⟩:=pqU r_ hX;set l:=log x;set ll:=log l;set p:=PU X;set q:=QU X;have pp:0<p:=eP _
 have lP:log p=l^k1:=lE _;have lQ:log q=l/ll:=lE _;have l12:ll<=l^(1/12000:R):=llR (b:=1/12000) hX r_;have P2:2<=log p:=(by rw[lP];exact cL1 l 2 C)
 have pq2:2*p<=q:=(by have:2*ll<=l^k2:=D (mm (lRp hX r_:(2:R)<=l^k3) l12) (rAe lp);have:2*log p<=log q:=(by rw[lP,lQ];exact lD (V Z (U (L this) (rA1 lp))) C);have:=el (E l2:log 2+log p<=log q);rwa[eA,eL z2,eL pp,eL (eP _)] at this)
 have hs:=EDP.M02b.sieve_rough_Ioc_le (X:=X) (Y:=X) (P:=cn p) (Q:=fn q) (nci (Pc (ce p))) (lF (E (cE (a:=p) pp.le).le)) (nci (by push_cast;exact D (pL (fl (ep _))) (by dsimp[q,QU];rw[<-eM];exact eLL (by rw[mul_div_assoc'];exact dl (by push_cast;exact N2 lp l6') C) xp:q^3<=x)))
 have bP:log (cn p)<=2*log p:=(by have:=lL (E (cE (a:=p) pp.le).le:(cn p:R)<=2*p) (np (ceil_pos.2 pp));rw[log_mul z2.ne' pp.ne'] at this;exact E l2)
 have bQ:log q/2<=log (fn q):=(by have:=lL (E (fL q):q/2<=fn q) (dp (eP _) z2);rw[log_div (eP _).ne' z2.ne'] at this;exact C2 l2 (D P2 (lL PQ pp)))
 refine D (U (dR (D (nc (cL (t:=(Ioc X (X+X)).filter λn=>∀r∈Icc (cn p) (fn q),r.Prime->¬r∣n) λn h=>by have h':=G h;refine F2 (by rw[<-two_mul];exact h'.1) λr hr rp hd=>?_;have:0<wP p q n:=card_pos.2 ⟨r,F2 (F2 hr rp) hd⟩;omega)) (V (by congr 2) hs)) xp.le) (Fs:exp 60*x*log (cn p)/log (fn q)/x=exp 60*(log (cn p)/log (fn q)))) (L (D (U (dd bP bQ (by rw[lP];positivity) (by rw[lQ];positivity)) (by rw[lP,lQ,(Fr:2*l^k1/(l/ll/2)=4*ll*(l^k1/l)),<-rpow_sub_one lp.ne',(N:k1-1=-k2)])) (D (B (mm (lRp hX r_ (b:=1/24000) (c:=4)) l12 C)) (by rw[<-rA lp,<-rA lp];exact re))))
def cMS:R:=10^7*exp 130+10^6*exp 60+200*cU
def xMS (m:Nat) (h:1<=m):Nat:=max (max (xW0 m h) (cn cX2)) (cn (exp (exp aQ0)))
lemma cUp:0<cU:=by have:=hD1;have:=hP1;have:=hW0;dsimp[cU,cS1,cQ1,cR1];positivity
lemma cMSp:0<cMS:=by have:=cUp;dsimp[cMS];positivity
lemma mMS {Qm X:Nat} (hQm:1<=Qm) (hX:xMS Qm hQm<=X) {Y P Q T:R} (M0:MP X Y P Q) (hTp:0<T) (hTX:T<=X) {q:Nat} (hq:1<=q) (qQ:q<=Qm) (c:DC q):letI:=cD (iS P Q Y)
 ∫t in (-T)..T,‖Fp (lt c) (iS P Q Y) X t‖^2<=cMS*(T/(X/Q)+1)*(eQ P Q+(log X)^(-k3)):=by
 classical
 have ⟨Yl,Yh,hP,pQ,lQ,qY⟩:=M0;obtain ⟨Pp,P3,qP,_,Q2,_,_,lQp⟩:=pqB hP pQ;set x:R:=↑X;have hU:=cUp
 have Xw:xW0 Qm hQm<=X:=D (lM _ _) (D (lM _ _) hX);have XbA:exp (exp aQ0)<=x:=D (ce _) (nc (D (uM _ _) hX))
 have X8:exp (exp (10^8))<=x:=D (el (el (lM _ _))) XbA;have Xb:exp (exp (10^6))<=x:=D (el (el N)) X8;have X0:100<=X:=nci (by have h:=(C3 (ae (exp (10^6))) (ae (10^6)) Xb:(100:R)<=x);dsimp[x] at h;push_cast;linarith)
 obtain ⟨xp,_,_,l6',lp,l6⟩:=mSc Xb;set l:=log x;set ll:=log l;set e0:=eQ P Q;set e3:=l^(-k3);set TQ:=T/(x/Q)+1
 have hJ:=mrJ_spec Q2 qY;set J:=mrJ Q Y;have hJ2:=(cS two_pow_mrJ_le).2 Q2 qY (ltL (sqrt_pos.2 xp) Yl) Yh (D (ce _) (nc (D (uM _ _) (D (lM _ _) hX))))
 set T':=max T 2;have T2:2<=T':=uM _ _;have Tp:0<T':=C;have TX:T'<=x:=max_le hTX (nc (O:2<=X))
 have Q4 j (hj:j∈I1 J):mQ Q j<=x/4:=D (by rcases eq_or_lt_of_le (v2 hj) with rfl|g;rfl;exact ((mrP_strictMono P3 pQ (v1 hj) g).trans (mrP_lt_mrQ hJ.1 C pQ)).le) (D (D hJ.2.1 (el (sqrt_le_sqrt (lL Yh (ltL (sqrt_pos.2 xp) Yl))))) (q4 xp C ((sL C).2 (N1 l6))))
 have QX:Q<=x/4:=V (mrQ_one qP).symm (Q4 1 (mi r_ hJ.1));let f:=lt c;let S:=iS P Q Y;let F0:=Fp f S X;have Fc:=cN2 (cF f S X);let sm j:Set R:={t∈Sc (-T') T'|mSm f P Q j t};let Us:=Sc (-T') T'\sm J
 have sm' j:MS (sm j):=(by rw[show sm j=Sc (-T') T'∩⋂v∈mI P Q j,{t:R|‖mQp f P Q j v t‖<=mT P Q j v} by ext t;simp[sm,mSm]];exact mS.inter (MeasurableSet.biInter (countable_toSet _) λv _=>measurableSet_le (cQ f _ _ _ v).norm.measurable measurable_const))
 let d j:=sm j\sm (j-1);have dm j:MS (d j):=(sm' j).diff (sm' (j-1));have Um:MS Us:=mS.diff (sm' J)
 have cov:Sc (-T') T'⊆sm 1∪(⋃j∈Icc 2 J,d j)∪Us:=(by have h (n:Nat) (hn:1<=n):sm n⊆sm 1∪⋃j∈Icc 2 n,d j:=(by induction n,hn using Nat.le_induction with | base => simp | succ m hm ih => intro t ht;by_cases h':t∈sm m;rcases ih h' with a|a;exact Or.inl a;obtain ⟨j,hj,htj⟩:=u2.1 a;exact Or.inr (u2.2 ⟨j,mi (v1 hj) (D (v2 hj) O),htj⟩);exact Or.inr (u2.2 ⟨m+1,mi O r_,ht,h'⟩));intro t ht;by_cases hJ':t∈sm J;exact Or.inl (h J hJ.1 hJ');exact Or.inr ⟨ht,hJ'⟩)
 have pt:∫t in (-T)..T,‖F0 t‖^2<=(∫t in sm 1,‖F0 t‖^2)+(∑j∈Icc 2 J,∫t in d j,‖F0 t‖^2)+∫t in Us,‖F0 t‖^2:=(by have i1':=io Fc (s:=sm 1) λ_ h=>h.1;have i2':=iU'.2 λj (_:j∈Icc 2 J)=>io Fc (s:=d j) λ_ h=>h.1.1;have iU:=io Fc (s:=Us) sD;have m2:=MeasurableSet.biUnion (Icc 2 J).countable_toSet λj _=>dm j;exact D (by rw[iO C,<-integral_Icc_eq_integral_Ioc];exact sS Fc.continuousOn.integrableOn_Icc Q0 (Set.Icc_subset_Icc (E (lM T 2)) (lM T 2))) (D (D (sS ((i1'.union i2').union iU) Q0 cov) (sIu Q0 ((sm' 1).union m2) Um (i1'.union i2') iU)) (aL (D (sIu Q0 (sm' 1) m2 i1' i2') (aL r_ (sIb (S:=Icc 2 J) Q0 (λj _=>dm j) (λj _=>io Fc λ_ h=>h.1.1)))) r_)))
 have Tf:T'/(x/Q)+1<=2*TQ:=by dsimp[TQ];exact C2 (dn hTp.le (dp xp qP).le) (U (dR (max_le (E (dp xp qP)) (E (lD (C:4*Q<=x) qP)):T'<=T+x/Q) (dp xp qP).le) (by rw[add_div,div_self (dp xp qP).ne']))
 have Tf2:T'/x+1<=2*TQ:=E (by rw[dD];exact dR (lR Tp.le C) xp.le:T'/x<=T'/(x/Q))
 have mlg j t (h1:t∈Sc (-T') T') (h2:t∉sm j):mLg f P Q j t:=(by dsimp[mLg,sm,mSm] at *;contrapose! h2;exact ⟨h1,h2⟩)
 have sT:(∫t in sm 1,‖F0 t‖^2)+(∑j∈Icc 2 J,∫t in d j,‖F0 t‖^2)<=4*10^6*exp 130*TQ*e0:=U (aL (D (D (bE1 c X0 M0 Tp QX (sm' 1) (λ_ h=>h.1) (λt ht=>ht.2)) (B (L Tf))) (V (m1 _).symm (L (E0 (x:=130))))) (D (D (U (sl (s:=Icc 2 J) (g:=λj:Nat=>10^6*exp 130*(T'/x+1)*e0*(1/(j:R)^2)) λj hj=>by have:=v1 hj;exact U (bEj c X0 M0 Tp this (v2 hj) (Q4 j (mi O (v2 hj))) (dm j) (λ_ h=>h.1.1) (λt ht=>ht.1.2) (λt ht=>mlg (j-1) t ht.1.1 ht.2)) (by dsimp[x,e0];ring)) (mU ..).symm) (U (L (iSq J)) (m1 _))) (B (L Tf2)))) (by dsimp[e0,eQ];ring)
 have Ubd:∫t in Us,‖F0 t‖^2<=(10^6*exp 60+200*cU)*TQ*e3:=(by
  set p0:=PU X;set q0:=QU X;set h0:=HU X;obtain ⟨P10,PQ,H2,_,_⟩:=pqU r_ Xb;have H0:0<h0:=C;have lP:log p0=l^k1:=lE _;have lQ':log q0=l/ll:=lE _;have lq:0<log q0:=(by rw[lQ'];exact dp lp C)
  have Q4':q0<=x/4:=q4 xp C (dl (N2 l6 l6') C);have Pg:mQ Q J<p0:=(D hJ.2.1 (el (sqrt_le_sqrt (lL Yh (ltL (sqrt_pos.2 xp) Yl))))).trans_lt (exp_lt_exp.2 (by rw[sR];exact rpow_lt_rpow_of_exponent_lt C N))
  have rm:=ramare_decomp (H:=h0) f (t1 c) (λm p _=>tM c m p) S S X0 P10 PQ Q4' H2 Tp λp m hp hlo _=>inS_mul_large_prime_iff P3 pQ hp (Pg.trans_le hlo)
  have sp:=rSp f S S X p0 q0 h0 T' Tp Um sD;set IU:=iU X;let QR v t:=qU f X v t*rU f S X v t
  have Ic:=cIx (P:=p0) (Q:=q0) (H:=h0) (N2 H2 (by rw[lQ',one_le_div C];exact E (l1 lp):1<=log q0))
  have vU v (hv:v∈IU):=U (d2 (cQR f _ X _ _ _ v) Q0 Um sD (B':=cU*l^(-k0)/(HQ X)^2) λ{Tk} w hm=>by
   refine (le_div_iff₀' (sQ (mp H0 lq))).2 ?_
   let qv:=qU f X v;let TL:=Tk.filter λt=>l^(-k10)<=‖qv t‖;let R2:=(cR1*l^(-k5))^2;have sp':=sum_filter_add_sum_filter_not Tk (λt=>‖qv t‖<l^(-k10)) (f:=λt=>‖QR v t‖^2);simp only[not_lt] at sp'
   have h1:=bUS T2 TX c w (λt ht=>abs_le.2 (hm t ht).1) hJ2 X8 M0 (λt ht=>mlg J t (hm t ht).1 (hm t ht).2) hv
   have hrb:∑t∈TL,‖QR v t‖^2<=R2*∑t∈TL,‖qv t‖^2:=by rw[mU];exact sl λt ht=>by rw[nMq,mC R2];exact L (qL (uR hQm Xw hJ2 X8 TX hq qQ c hv (abs_le.2 (hm t (G ht).1).1)))
   have h2:(HQ X)^2*∑t∈TL,‖QR v t‖^2<=cQ1*cR1^2*l^(-k0):=D (U (D (U (L hrb (s0 _)) (Z:_=R2*((HQ X)^2*∑t∈TL,‖qv t‖^2))) (L (uQ T2 TX c w (λt ht=>abs_le.2 (hm t ht).1) XbA hv))) (by dsimp[R2];rw[mW,rpn lp.le];dsimp[l,x];ring)) (L (rAe lp (y:=-k5*(2:Nat)) (z:=3/2000) (w:=-k0)) (by have:=hP1;dsimp[cQ1];positivity))
   change (HQ X)^2*∑t∈Tk,‖QR v t‖^2<=_;rw[<-sp',mul_add];dsimp[QR,qv,TL,cU] at h1 h2 ⊢;exact C2 h1 h2) (mul_div_assoc ..).symm
  have eU:1/h0+1/p0+1/x+((I2 X).filter λn=>S n/\wP p0 q0 n=0).card/x<=4*exp 60*e3:=(by have h1:1/h0<=e3:=(by dsimp[h0,HU,e3];rw[oD,<-rNg lp.le];exact re);have h2:1/p0<=1/h0:=od (D (by dsimp[h0,HU];rw[lP];exact re:h0<=log p0) (C2 (ae (log p0)) (eL (eP _))));nlinarith only[h1,h2,od (D PQ (D Q4' (C:x/4<=x))) (eP _),crU S Xb,E0 (x:=60),rP lp (-k3)])
  exact D sp (U (aL (N4 (D rm (L eU)) Tf2 (W:0<=exp 60*e3) (W:0<=exp 60*TQ*e3) : _<=10^6*exp 60*TQ*e3) (D (U (mm (C:2*IU.card<=2*(2*(h0*log q0))) (D (sI _ vU) (B Ic)) (sn λ_ _=>sN Um λ_ _=>s0 _)) (by dsimp[HQ,h0,q0] at H0 lq ⊢;exact Fr) : _<=32*cU*l^(-k0)) ((by dsimp[e3];exact N3 (L (re (x:=l) (y:=-k0) (z:=-k3)) (W:0<=32*cU)) (by dsimp[TQ];exact E (dn hTp.le (dp xp qP).le):(1:R)<=TQ) (W:0<=cU*l^(-k3))):_<=200*cU*TQ*e3))) Z))
 dsimp[f,S,F0,TQ,e0,e3,cMS] at pt sT Ubd ⊢;nlinarith only[pt,sT,Ubd,mn (W:0<=T/(x/Q)+1) (dn (r0 lQp.le _) (r0 Pp.le _):0<=eQ P Q),mn (W:0<=T/(x/Q)+1) (r0 lp.le (-k3)),eP 130,eP 60,hU]
abbrev In (d:R) (n:Nat):=Set.Ico (log n-d) (log n)
def sF (a:Nat->K) (S:F Nat) (d v:R):K:=∑n∈S,(a n/(n:K))*(In d n).indicator (λ_=>(1:K)) v
def sH (a:Nat->K) (S:F Nat) (d t:R):K:=∫v:R,sF a S d v*CE (-(I*t*v))
lemma sFm (a:Nat->K) (S:F Nat) (d:R):Measurable (sF a S d):=measurable_sum S λ_ _=>measurable_const.mul (measurable_const.indicator mJ)
section
variable {a:Nat->K} {S:F Nat} {d:R} (hS:∀n∈S,1<=n)
include hS
lemma sFi:Ig (sF a S d)/\Ig (λv:R=>‖sF a S d v‖^2):=by
 have f1:Ig (sF a S d):=iF S λn _=>((integrableOn_const (by rw[volume_Ico];exact ENNReal.ofReal_ne_top):IntegrableOn (λ_=>a n/(n:K)) (In d n) volume).integrable_indicator mJ).congr (ev λv=>by by_cases h:v∈In d n <;> simp[h])
 exact ⟨f1,(f1.norm.const_mul (∑n∈S,‖a n‖)).mono' (aM ((sFm a S d).norm.pow_const 2)) (ev λv=>by rw[nR (s0 _),sq];exact B (D (nS _ _) (sl λn hn=>by rw[nM,nD,kN];by_cases h:v∈In d n <;> simp[h];exact dS (n0 _) (n1 (hS n hn)))))⟩
lemma sHc:Ct (sH a S d):=continuous_of_dominated (bound:=λv=>‖sF a S d v‖) (λt=>aM ((sFm a S d).mul ((kE (-(I*t))).congr λ_=>by rw[neg_mul,mA]).measurable)) (λt=>ev λv=>by rw[nM,show -(I*t*v)=I*((-t*v:R):K) by push_cast;ring,nE,m1]) (sFi hS).1.norm (ev λv=>cC.mul ((kE (-(I*v))).congr λ_=>by ring))
section
variable (hd:0<d)
include hd
lemma sHe (t:R):sH a S d t=Dp a S (1+I*t)*∫u in (0:R)..d,CE (I*t*u):=by
 dsimp[sH,sF,Dp,dirPoly];have hi n v:(a n/(n:K))*(In d n).indicator (λ_=>(1:K)) v*CE (-(I*t*v))=(In d n).indicator (λv=>(a n/(n:K))*CE (-(I*t*v))) v:=by by_cases hv:v∈In d n <;> simp[hv]
 have i1 n:Ig (λv=>(In d n).indicator (λv=>(a n/(n:K))*CE (-(I*t*v))) v):=((cC.mul ((kE (-(I*t))).congr λ_=>by rw[neg_mul,mA])).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator mJ
 simp_rw[sum_mul,hi];rw[iS' S λn _=>i1 n];refine sc λn hn=>?_
 rw[integral_indicator mJ,integral_Ico_eq_integral_Ioc,<-iO (C:log n-d<=log n),iI]
 rw[(by have h1:=intervalIntegral.integral_comp_sub_left (f:=λv:R=>CE (-(I*t*v))) (a:=0) (b:=d) (log n);rw[sub_zero] at h1;rw[<-h1,<-iI];exact iCg λu _=>by rw[Complex.ofReal_sub,<-Complex.exp_add];congr 1;ring:∫v in (log n-d)..(log n),CE (-(I*t*v))=CE (-(I*t*(log n:K)))*∫u in (0:R)..d,CE (I*t*u)),(by have p:=np (hS n hn);rw[<-Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 p.ne'),<-Complex.ofReal_log p.le,mC,(Z:-(1+I*t)*(log n:K)=-(log n:K)+-(I*t*(log n:K))),Complex.exp_add,Complex.exp_neg,<-Complex.ofReal_exp,eL p]:(n:K)^(-(1+I*t))=(n:K)⁻¹*CE (-(I*t*(log n:K)))),div_eq_mul_inv];ring
lemma sHb (t:R):‖sH a S d t‖^2<=‖Dp a S (1+I*t)‖^2*d^2/\(t≠0->‖sH a S d t‖^2<=‖Dp a S (1+I*t)‖^2*(4/t^2)):=by
 rw[sHe hS hd t,nMq];refine ⟨L (qL (by simpa[sub_zero,abs_of_pos hd] using intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) (a:=0) (b:=d) (f:=λu:R=>CE (I*t*u)) λu _=>by rw[show I*t*u=I*((t*u:R):K) by push_cast;ring,nE])),λht=>L (U (qL (?_ :‖∫u in (0:R)..d,CE (I*t*u)‖<=2/|t|)) (by rw[div_pow,sq_abs];exact N))⟩
 have hc:I*t≠0:=mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.2 ht)
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=λy:R=>CE (I*t*y)/(I*t)) (λx _=>by have h:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul (I*t):HasDerivAt (λy:R=>I*t*y) (I*t) x).cexp.div_const (I*t);rwa[mul_div_cancel_right₀ _ hc] at h) ((kE (I*t)).intervalIntegrable 0 d),<-sub_div,Complex.ofReal_zero,mul_zero,show CE 0=1 from Complex.exp_zero,nD,nM,norm_I,oM,norm_real,norm_eq_abs];exact dR (U (norm_sub_le _ _) (by rw[show I*t*d=I*((t*d:R):K) by push_cast;ring,nE,norm_one];exact N)) (abs_nonneg t)
lemma sHi:Ig (λt:R=>‖sH a S d t‖^2):=by
 let M:R:=∑n∈S,‖a n‖;refine (integrable_inv_one_add_sq.const_mul (M^2*(2*d^2+8))).mono' (aC (cN2 (sHc hS))) (ev λt=>?_);rw[nR (s0 _),mA]
 have hdp:‖Dp a S (1+I*t)‖<=M:=D (nS _ _) (sl λn hn=>by rw[nM,nC (hS n hn)];exact N2 (inv_le_one_of_one_le₀ (n1 (hS n hn))) (n0 (a n)))
 rcases le_or_gt |t| 1 with ht|ht
 . exact D (D (sHb hS hd t).1 (B (qL hdp))) (L ((le_mul_inv_iff₀ (E (s0 t))).2 (N2 (N3 ht (sq_abs t) (abs_nonneg t):t^2<=1) (s0 d))))
 . exact D (D ((sHb hS hd t).2 λh=>by simp[h] at ht;linarith) (B (qL hdp))) (L ((le_mul_inv_iff₀ (E (s0 t))).2 (by rw[dM];exact D (dl (N3 ht (sq_abs t) (abs_nonneg t)) (N2 ht (sq_abs t):0<t^2):4*(1+t^2)/t^2<=8) (E (s0 d)))))
lemma sPv:∫v:R,‖sF a S d v‖^2<=(1/(2*π))*∫t:R,‖sH a S d t‖^2:=by
 open FourierTransform in
 let f:=sF a S d;let g:R->K:=λu=>sH a S d (2*π*u);have p2:=mp z2 pi_pos
 obtain ⟨f1,f2i⟩:=sFi (a:=a) (S:=S) (d:=d) hS;have f2:=(memLp_two_iff_integrable_sq_norm (aM (sFm a S d))).2 f2i
 have g2:MemLp g 2 volume:=(memLp_two_iff_integrable_sq_norm (aC ((sHc (a:=a) hS).comp (cC.mul continuous_id)))).2 ((sHi (a:=a) hS hd).comp_mul_left' p2.ne')
 have feq:fourier (f2.toLp f)=g2.toLp g:=(by apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot;ext q;change (Lp.toTemperedDistribution (fourier (f2.toLp f))) q=(Lp.toTemperedDistribution (g2.toLp g)) q;simp only[<-Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply];calc _=∫x,(fourier (q:R->K)) x•f x:=iE (by filter_upwards[f2.coeFn_toLp] with x hx;rw[hx,SchwartzMap.fourier_coe])
  _=∫u,q u•fourier f u:=by have fl:=VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ R) continuous_fourierChar continuous_inner (q.integrable (μ:=volume)) f1;rwa[(LinearMap.ext λx=>LinearMap.ext λy=>real_inner_comm x y:(innerₗ R).flip=innerₗ R)] at fl
  _=∫u,q u•g u:=iE (ev λu=>congrArg (q u•·) (by rw[fourier_eq'];exact iE (ev λv=>by dsimp only;rw[sM',mC];congr 2;simp only[RCLike.inner_apply,conj_trivial];push_cast;ring)))
  _=_:=iE (by filter_upwards[g2.coeFn_toLp] with x hx;rw[hx]))
 have L2 {u:R->K} (hu:MemLp u 2 volume):‖hu.toLp u‖^2=∫x,‖u x‖^2:=Complex.ofReal_injective (by rw[show ((‖hu.toLp u‖^2:R):K)=inner K (hu.toLp u) (hu.toLp u) by rw[inner_self_eq_norm_sq_to_K];simp,L2.inner_def,show ((∫x,‖u x‖^2:R):K)=∫x,((‖u x‖^2:R):K) from integral_ofReal.symm];exact iE (by filter_upwards[hu.coeFn_toLp] with x hx;rw[hx,inner_self_eq_norm_sq_to_K];simp))
 have hc:=Measure.integral_comp_mul_left (λt=>‖sH a S d t‖^2) (2*π);rw[sM',abs_of_pos (inv_pos.2 p2),<-oD] at hc
 exact ((by rw[<-L2 f2,<-L2 g2,<-feq,Lp.norm_fourier_eq]:∫v,‖f v‖^2=∫u,‖g u‖^2).trans hc).le
end
end
lemma sL2 {X:Nat} {C0 Q e0 d:R} {a:Nat->K} (hX:10000<=X) (hC:0<C0) (Q0':10<=Q) (hE:0<e0) (ha:∀n,‖a n‖<=1)
 (hMS:∀{T:R},0<T->T<=X->∫t in (-T)..T,‖Dp a (I4 X) (1+I*t)‖^2<=6*C0*(T/(X/Q)+1)*e0) (dl':Q/(4*X)<=d):
 ∫v:R,‖(1/(d:K))*sF a (I4 X) d v‖^2<=2*10^5*(C0+1)*(e0+1/Q):=by
 set x:R:=↑X;set Sa:=I4 X;let F0 (t:R):=‖sH a Sa d t‖^2;let d0 (t:R):=‖Dp a Sa (1+I*t)‖^2;set M:=C0*d^2*e0+d/x
 have xp:0<x:=np O;have dp':=ltL (dp C (mp N xp)) dl';have dX:Q/4<=d*x:=V (Fs:Q/4=Q/(4*x)*x) (B dl' xp.le);have hc:=cN2 (sHc (a:=a) (S:=Sa) (d:=d) λ_=>c1);have dc:=cN2 (cDp a Sa λ_=>c1)
 have sh0 {A B':R} (hA:0<A) (hAB:A<=B'):(∫t in (-B')..(-A),F0 t)+(∫t in A..B',F0 t)<=(4/A^2)*∫t in (-B')..B',d0 t:=(by have sub {u v:R} (huv:u<=v) (ge:∀t∈Sc u v,A<=|t|):∫t in u..v,F0 t<=(4/A^2)*∫t in u..v,d0 t:=(by rw[<-iI];exact iM huv (ii hc _ _) (ii (dc.const_mul _) _ _) λt ht=>D ((sHb (λ_=>c1) dp' t).2 λh0=>by have:=ge t ht;rw[h0,abs_zero] at this;linarith) (by rw[mC];exact B (dL N (sQ hA) (by rw[<-sq_abs t];exact qL (ge t ht)))));nlinarith only[sub hAB λt ht=>by rw[abs_of_pos (E ht.1)];exact ht.1,sub (C:-B'<=-A) λt ht=>by rw[abs_of_neg (E ht.2)];exact E ht.2,intervalIntegral.integral_nonneg (μ:=volume) (C:-A<=A) (f:=d0) λ_ _=>s0 _,iA (ii dc (-B') (-A)) (ii dc (-A) A),iA (ii dc (-B') A) (ii dc A B'),dn (N:(0:R)<=4) (s0 A)])
 let g (m:Nat):R:=(2:R)^m/d;let sh (m:Nat):=(∫t in (-g (m+1))..(-g m),F0 t)+(∫t in (g m)..(g (m+1)),F0 t)
 have fin (K0:Nat):∫t in (-g K0)..(g K0),F0 t<=30000*M:=(by
  have tl:∫t in (-g K0)..(g K0),F0 t=(∫t in (-(1/d))..(1/d),F0 t)+∑m∈range K0,sh m:=(by induction K0 with | zero => simp[g] | succ k ih => rw[sum_range_succ,<-add_assoc,<-ih];dsimp[sh];exact C2 (iA (ii hc (-g (k+1)) (-g k)) (ii hc (-g k) (g k))) (iA (ii hc (-g (k+1)) (g k)) (ii hc (g k) (g (k+1)))))
  have hA:∫t in (-(1/d))..(1/d),F0 t<=30*M:=(by have h1:=iM (μ:=volume) (E (dp zero_lt_one dp'):-(1/d)<=1/d) (ii hc _ _) (ii (dc.const_mul (d^2)) _ _) λt _=>U (sHb (λ_=>c1) dp' t).1 (mC ..);rw[iI] at h1;dsimp[M];exact C3 h1 (U (L (D (hMS (dp zero_lt_one dp') (dl C)) (B (L (V (Fs:(1/d)/(x/Q)+1=Q/(d*x)+1) (E (dl (C:Q<=4*(d*x))):Q/(d*x)+1<=5))))) (s0 d)) (Z:_=30*(C0*d^2*e0))) (dp dp' xp))
  have sm' (m:Nat):sh m<=12800*M*(1/2:R)^m:=(by
   set A:=g m;set B':=g (m+1);refine U (D (sh0 (A:=A) (B':=B') (dp (pow_pos z2 m) dp') (dR (pow_le_pow_right₀ N (Nat.le_succ m)) dp'.le)) (L (?_ :∫t in (-B')..B',d0 t<=3200*(C0*e0+1/(d*x))*(2:R)^m))) (by dsimp[A,M,g];rw[div_pow,one_div_pow];exact Fr)
   by_cases hB:B'<=x
   . exact D (U (D (hMS (dp (pow_pos z2 _) dp') hB) (B (L (by rw[show B'/(x/Q)=2*(2:R)^m*(Q/(d*x)) by dsimp[B',g];rw[pow_succ];exact Fs];exact N3 (dl (C:Q<=4*(d*x))) (oP (N:(1:R)<=2) (n:=m)) (p0 z2.le m):B'/(x/Q)+1<=9*(2:R)^m)))) (Z:_=54*(C0*e0*(2:R)^m))) (N2 (W:0<=C0*e0*(2:R)^m) (W:0<=1/(d*x)*(2:R)^m))
   . push Not at hB;exact D (U (D (mvI (O:1<=4*X) (λn hn=>mi (c1 hn) (i2 hn)) (λn _=>ha n) xp (λn hn=>nc (i1 hn).le) C) (mm (Pc (C:B'+12*(4*x)<=97*B')) (U (dR (by dsimp[Sa,I4,x];rw[cO];exact Nc:(Sa.card:R)<=4*x) W) (Fs:4*x/x^2=4/x)) W)) (by dsimp[B',g];rw[pow_succ];exact Fr:4*(97*B')*(4/x)=3104*(1/(d*x))*(2:R)^m)) (N2 (W:0<=C0*e0*(2:R)^m) (W:0<=1/(d*x)*(2:R)^m)))
  rw[tl];exact C3 hA (D (U (sl λm (_:m∈range K0)=>sm' m) (mU ..).symm) (L (by rw[geom_sum_eq N];exact C2 (Z:((1/2:R)^K0-1)/(1/2-1)=2-2*(1/2)^K0) (p0 (N:(0:R)<=1/2) K0):∑m∈range K0,(1/2:R)^m<=2) W)) (W:0<=M))
 have ht:=Filter.Tendsto.atTop_div_const dp' (tendsto_pow_atTop_atTop_of_one_lt (N:(1:R)<2))
 rw[show ∫v:R,‖(1/(d:K))*sF a Sa d v‖^2=(1/d^2)*∫v:R,‖sF a Sa d v‖^2 by rw[<-iC];exact iE (ev λv=>by dsimp only;rw[nV dp',mW,one_div_pow])]
 have h2:=U (L (D (D (sPv (S:=Sa) (λ_=>c1) dp') (mul_le_of_le_one_left (integral_nonneg Q0) (div_le_one_of_le₀ (E pi_gt_three) (mp z2 pi_pos).le))) (le_of_tendsto (intervalIntegral_tendsto_integral (sHi (S:=Sa) (λ_=>c1) dp') (Filter.tendsto_neg_atTop_atBot.comp ht) ht) (Filter.Eventually.of_forall fin)))) (by dsimp[M];exact Fs:(1/d^2)*(30000*M)=30000*C0*e0+30000*(1/(d*x)))
 nlinarith only[h2,L (U (od dX C) (Z:1/(Q/4)=4/Q)) (N:(0:R)<=30000),(Z:30000*(4/Q)=120000*(1/Q)),hC,hE,mn hC.le (dn z1 (C:0<=Q)),dn z1 (C:0<=Q)]
lemma sPC {X h K0 m:Nat} {Q e v r:R} {a:Nat->K}
 (hX:10000<=X) (hQ:10<=Q) (hl:Q<=h) (hh:(h:R)<=√X) (hK:1<=K0) (eK:1/K0<=e) (eX:1/√X<=e) (e1:1/Q<=e) (ha:∀n,‖a n‖<=1) (hm:m∈I2 X) (x1:(X:R)<=r) (x2:r<=↑(m-1)) (x3:↑(m-1)<=r+X/K0) (hv:v∈Set.Ioc (log ↑(m-1)) (log m)):
 ‖(1/(h:K))*(∑j∈I1 h,a (m+j))-(1/((h/r:R):K))*sF a (I4 X) (h/r) v‖<=20*e:=by
 classical
 set x:R:=↑X;set b:R:=↑h;set k:R:=↑K0;set s:=√x;set S:=I4 X;set d:=b/r;set u:=exp v;have xp:0<x:=np O;have hp:0<b:=ltL C hl;have kp:0<k:=np hK;have rp:=xp.trans_le x1;have he:0<e:=ltL (dp zero_lt_one C) e1;have hm':=mem_Ioc.1 hm;have dp':=dp hp rp;have mE:(m:R)=↑(m-1)+1:=E (cB (O:1<=m));have sX:s<=x:=(by rw[sL xp.le];exact N2 xp (n1 (O:1<=X)));have h1:1<=h:=nci (by dsimp[b] at hl;push_cast;linarith)
 have hu:↑(m-1)<u/\u<=m:=⟨by have:=exp_lt_exp.2 hv.1;rwa[eL (np O)] at this,eLL hv.2 (np O)⟩;have up:=xp.trans_le (x1.trans (x2.trans hu.1.le))
 let Sx:=S.filter λn:Nat=>u<n/\(n:R)<=exp d*u;let Im:=Ioc m (m+h);let A:=Ioc m (m+h-1);let w n:=(1/(h:K))*a n;let g n:=(1/(d:K))*(a n/(n:K))
 rw[(by rw[show I1 h=Ioc 0 h by ext;simp;omega,<-sum_image (g:=(m+·)) (λ_ _ _ _=>add_left_cancel),image_add_left_Ioc,add_zero]:∑j∈I1 h,a (m+j)=∑n∈Im,a n),(by dsimp[sF,Sx];rw[sum_filter];refine sc λn j=>?_;have p:=np (c1 j);have eq:(v∈In d n)<->(u<n/\(n:R)<=exp d*u):=(by rw[In,Set.mem_Ico,<-lE v,log_lt_log_iff up p,sub_le_iff_le_add,add_comm,<-lE d,<-log_mul (eP d).ne' up.ne',log_le_log_iff p (mp (eP d) up),and_comm,lE d]);simp[Set.indicator_apply,eq]:sF a S d v=∑n∈Sx,a n/(n:K)),mU,mU]
 have dn' {y:R} (h:r<=y):=U (lR hp.le ((one_le_div rp).2 h)) (by dsimp[d];ring:b*(y/r)=d*y)
 have hg {n:Nat} (h:r<=n):‖g n‖<=1/b:=(by dsimp[g];rw[nV dp',nD,kN];exact D (U (L (dR (ha n) (nn n))) Z) (od (dn' h)))
 have hAS:A⊆Sx:=λn hn=>by have j:=mem_Ioc.1 hn;refine F2 (mo O (by have:=nci (hh.trans sX);omega)) ⟨lt_of_le_of_lt hu.2 (Em j.1),?_⟩;have:(n:R)<=↑(m-1)+b:=Pc (nc (O:n<=m-1+h));have:=B (ae d) up.le;rw[add_mul,oM] at this;linarith[hu.1,dn' (x2.trans hu.1.le)]
 have hs':(b+1)/x<=2/s:=(by rw[dI xp (sqrt_pos.2 xp)];exact U (B (C2 (cSq (E (nc hX)):(1:R)<=s) hh:b+1<=2*s)) (by rw[mA,mul_self_sqrt xp.le]))
 have ti:‖∑n∈Im,(w n-g n)‖<=3*e:=(by refine D (nI (3*e/b) λn hn=>?_) (U (B (by dsimp[Im,b];rw[cO];simp:(Im.card:R)<=b)) Fs);have j:=mem_Ioc.1 hn;have nr:0<=(n:R)-r:=C2 (Em j.1:m<(n:R)) (C:r<=m);rw[show w n-g n=(((↑n-r)/(b*n):R):K)*a n by dsimp[w,g,d,b];push_cast;field_simp[Nat.cast_ne_zero.2 (O:h≠0),ofReal_ne_zero.2 rp.ne',Nat.cast_ne_zero.2 (O:n≠0)],nM,norm_real,nR (dn nr W)];exact D (mul_le_of_le_one_right (dn nr W) (ha n)) (D (U (dd (C2 (Pc (nc j.2):(n:R)<=m+b) x3:(n:R)-r<=x/k+b+1) (L (x1.trans (C:r<=n)))) (Fr:(x/k+b+1)/(b*x)=(1/k+(b+1)/x)/b)) (dR (E (Z:2/s=2*(1/s))) hp.le)))
 have d2':‖∑n∈Sx\A,g n‖<=10*e:=(by let u0:=fn (m+b+b/k+5);have eh:exp d*u<=m+b+b/k+5:=N4 (B (N5 (U (B (ae (-d)) (ep d)) (by rw[<-eA,neg_add_cancel,exp_zero])) (dl (C3 hh x1 ((sL (dn xp.le z2.le)).2 (N1 (Pc (nc hX):(10000:R)<=x)):s<=x/2):b<=1/2*r) rp:d<=1/2) dp' (s0 d) (Z:(1-d)*(1+d+2*d^2)-1=d^2*(1-2*d)):exp d<=1+d+2*d^2) up.le) (N4 (d1_ rp x1) (d1_ rp ((hh.trans sX).trans x1)) (dn hp.le kp.le) (U (L (C2 hu.2 x3:u<=r+x/k+1) dp'.le) (by dsimp[d];exact Fs:d*(r+x/k+1)=b+(b/k)*(x/r)+b/r)):d*u<=b+b/k+1) (V (by dsimp[d];ring:2*d^2*u=2*(b^2/r)*(u/r)) (N4 (d1_ rp ((U (qL hh) (sq_sqrt xp.le)).trans x1)) (dl (C2 hu.2 (Pc (nc hm'.2):(m:R)<=2*x):u<=2*r) rp) (dn (s0 b) rp.le) (dn up.le rp.le)):2*d^2*u<=4) hu.2;have s2:Sx\A⊆insert m (Ioc (m+h-1) u0):=(λn hn=>by have h':=mem_sdiff.1 hn;have nS:=(G h'.1).2;have gm:m-1<n:=Em (hu.1.trans nS.1);rw[mem_insert,mem_Ioc];by_cases nm:n=m;exact Or.inl nm;have gn:m+h-1<n:=(by by_contra le;exact h'.2 (mo O (not_lt.1 le)));exact Or.inr ⟨gn,lF (nS.2.trans eh)⟩);refine D (U (D (nI (1/b) λn hn=>hg ((x2.trans hu.1.le).trans (G (mem_sdiff.1 hn).1).2.1.le)) (B (D (nc (D (cL s2) (card_insert_le _ _))) (by rw[cO,Nat.cast_add,Nat.cast_sub (lF (by rw[cB O];exact Pc (dn hp.le kp.le))),cast_one,cB O];exact Pc (fl (a:=m+b+b/k+5) W))))) (Fs:(b/k+7)*(1/b)=1/k+7*(1/b))) (E (od hl)))
 change ‖(∑n∈Im,w n)-(∑n∈Sx,g n)‖<=20*e;rw[(by have h1:∑n∈Im,g n=g (m+h)+∑n∈A,g n:=(by rw[show Im=insert (m+h) A by ext n;simp[Im,A];omega,sum_insert (by simp[A];omega)]);have h2:=sum_sdiff (f:=g) hAS;rw[sum_sub_distrib];linear_combination h1+h2:(∑n∈Im,w n)-(∑n∈Sx,g n)=(∑n∈Im,(w n-g n))+g (m+h)-(∑n∈Sx\A,g n))];exact D (D (norm_sub_le _ _) (aL (D (norm_add_le _ _) (aL ti (D (hg (Pc (C:r<=m+b))) (D (od hl) e1)))) d2')) C
lemma r23 {a b:R} (ha:0<a) (hb:0<b):(a+b)^(2/3:R)<=a^(2/3:R)+b^(2/3:R):=by have ab:=add_pos ha hb;have f {u v:R} (hu:0<u) (h:u<=v):u/v^kt<=u^(2/3:R):=U (dL hu.le (rP hu kt) (rL h)) (by rw[div_eq_iff (rP hu _).ne',rA1 hu]);exact V (by rw[<-add_div,eq_div_iff (rP ab _).ne',rA1 ab]) (aL (f ha C) (f hb C))
end H
open H in
theorem mr_short_interval_liouville :
    ∃ C > 0, ∀ (Q_mod : ℕ), 1 ≤ Q_mod → ∃ X₀_min : ℕ, 1000 ≤ X₀_min ∧
      ∀ {X : ℕ}, X₀_min ≤ X →
      ∀ {X₀_param P₁ Q₁ : ℝ},
        2 * Real.sqrt (X : ℝ) ≤ X₀_param → X₀_param ≤ (X : ℝ) →
        Real.exp 1000 ≤ P₁ → P₁ < Q₁ →
        4000 * Real.log (Real.log Q₁) ≤ Real.log P₁ →
        Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀_param)) →
      ∀ {h : ℕ}, Q₁ ≤ (h : ℝ) → (h : ℝ) ≤ Real.sqrt (X : ℝ) →
      ∀ {q : ℕ}, 1 ≤ q → q ≤ Q_mod → ∀ (χ : DirichletCharacter ℂ q),
        letI := Classical.decPred (EDP.M05a.inS P₁ Q₁ X₀_param)
        (1 / (X : ℝ)) * ∑ m ∈ Finset.Ioc X (2 * X),
          ‖(1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h,
            if EDP.M05a.inS P₁ Q₁ X₀_param (m + j) then
              (ArithmeticFunction.liouville (m + j) : ℂ) * star (χ (m + j))
            else 0‖ ^ 2 ≤
          C * ((Real.log Q₁) ^ (2 / 9 : ℝ) / P₁ ^ (7 / 90 : ℝ) + (Real.log (X : ℝ)) ^ (-(1 / 4500 : ℝ))) := by
 classical
 have hC:=cMSp;let K0:R:=10^8*(cMS+100);refine ⟨K0,W,λQm hQm=>⟨max (xMS Qm hQm) 10000,O,λ{X} hX {Y P Q} Yl Yh hP pQ lQ qY {h} hl hh {q} hq qQ c=>?_⟩⟩
 obtain ⟨Pp,_,_,Q10,_,_,_,lQp⟩:=pqB hP pQ;set x:R:=↑X;set b:R:=↑h;set sX:=√x;set S:=I4 X;have x0:=(lM (xMS Qm hQm) 10000).trans hX;have x1:=(uM (xMS Qm hQm) 10000).trans hX;have xp:0<x:=np O;have hp:0<b:=ltL C hl;have lx:0<log x:=log_pos (Pc (nc x1))
 let a:Nat->K:=λn=>if iS P Q Y n then lt c n else 0;have ha n:‖a n‖<=1:=(by dsimp[a];split_ifs;exact t1 c n;simp);set e0:R:=eQ P Q+(log x)^(-k3);set e1:=e0^kt;set e2:=e0^(2/3:R);have Ep:0<e0:=W
 have mA' {T:R} (hT:0<T) (tX:T<=x):∫t in (-T)..T,‖Dp a S (1+I*t)‖^2<=6*cMS*(T/(x/Q)+1)*e0:=(by let g:=Fp (lt c) (iS P Q Y);let f0 (M:Nat):=(cN2 (cF (lt c) (iS P Q Y) M)).const_mul 2;have h1:=mMS hQm x0 ⟨E (sqrt_nonneg x),Yh,hP,pQ,lQ,qY⟩ hT tX hq qQ c;have h2:=D (mMS hQm (O:xMS Qm hQm<=2*X) ⟨C2 Yl (by rw[sL W,mW,sq_sqrt xp.le];push_cast;linarith:√↑(2*X)<=2*sX),Yh.trans nc,hP,pQ,lQ,qY⟩ hT (tX.trans nc) hq qQ c) (mm (L (aL (dL hT.le (dp xp C) (dR nc C)) r_)) (aL r_ (rpow_le_rpow_of_nonpos lx (lL nc) N)));have hi:=iM (μ:=volume) C (ii (cN2 (cDp a S λ_=>c1)) (-T) T) (ii ((f0 X).add (f0 (2*X))) (-T) T) (λt _=>by dsimp[Pi.add_apply,f0];rw[(by dsimp[Dp,dirPoly,g,Fp,mrFpoly,S,I4,a];rw[show Ioc X (4*X)=I2 X∪Ioc (2*X) (4*X) by ext n;simp;omega,sum_union (disjoint_left.2 λn j1 j2=>by have:=i2 j1;have:=i1 j2;omega),(Z:2*(2*X)=4*X)]:Dp a S (1+I*t)=g X t+g (2*X) t)];exact N3 (norm_add_le (g X t) (g (2*X) t)) (s0 (‖g X t‖-‖g (2*X) t‖)) (n0 _));simp only[Pi.add_apply,intervalIntegral.integral_add (ii (f0 X) _ _) (ii (f0 (2*X)) _ _),iI] at hi;linarith[hi,h1,h2,(W:0<=cMS*(T/(x/Q)+1)*e0)])
 have e3:=r23 (dp (rP lQp kt) (rP Pp k7)) (rP lx (-k3));rw[div_rpow (r0 lQp.le _) (r0 Pp.le _),<-rM lQp.le,<-rM Pp.le,<-rM lx.le,(N:kt*(2/3)=2/9),(N:k7*(2/3)=7/90),(N:-k3*(2/3)=-(1/4500))] at e3
 let Sm m:K:=(1/(h:K))*∑j∈I1 h,a (m+j);simp_rw[show ∀m:Nat,(1/b)*∑j∈I1 h,(letI:=cD (iS P Q Y);if iS P Q Y (m+j) then (lv (m+j):K)*star (c (m+j)) else 0)=Sm m from λm=>by dsimp[Sm,b];congr 1;exact sc λj _=>by dsimp[a,lt];by_cases hc:iS P Q Y (m+j) <;> simp[hc]]
 by_cases he:1<=e0
 . exact D (U (L (sI 1 λm _=>N2 (by dsimp[Sm];rw[<-Complex.ofReal_natCast,nV hp];exact U (U (L (nI 1 λj _=>ha (m+j))) (by rw[I1,cI,Nat.add_sub_cancel];simp[b])) (one_div_mul_cancel hp.ne'):‖Sm m‖<=1) (n0 _))) (by rw[cO,(O:2*X-X=X),m1,one_div_mul_cancel xp.ne'])) (D (V (oM 1).symm (mm (by dsimp[K0];linarith:(1:R)<=K0) (r1 he N))) (L e3))
 push Not at he;set K1:=cn (e0^(-kt));set k:R:=↑K1;have K1':1<=K1:=ceil_pos.2 (rP Ep _);have kp:0<k:=np K1'
 have eK:1/k<=e1:=(by dsimp[e1,k,K1,cn];rw[oD,inv_le_comm₀ kp (rP Ep _),<-rNg Ep.le];exact ce _)
 have Kl:k<=2*e0^(-kt):=C2 (cE (r0 Ep.le (-kt))).le (V (one_rpow (-kt)).symm (rpow_le_rpow_of_nonpos Ep he.le N))
 let Xr (r:Nat):=x+r*x/k;let dr (r:Nat):=b/Xr r;have rb r (hr:r∈range K1):x<=Xr r/\Q/(4*x)<=dr r:=(by have lo:x<=Xr r:=E (dn (mn (nn r) xp.le) kp.le);have hi:Xr r<=2*x:=E (dl (N2 (nc (mem_range.1 hr).le) xp:(r:R)*x<=x*k));exact ⟨lo,by dsimp[dr];rw[dI (mp N xp) (xp.trans_le lo)];exact N4 hl hi xp Q10⟩)
 let ro (m:Nat):=fn (k*(↑(m-1)-x)/x);have hro m (hm:m∈I2 X):ro m∈range K1/\Xr (ro m)<=↑(m-1)/\↑(m-1)<=Xr (ro m)+x/k:=(by have hm':=mem_Ioc.1 hm;let u:=k*(↑(m-1)-x)/x;have m1':x<=↑(m-1):=nc;have m2':(↑(m-1):R)<2*x:=(by dsimp[x];exact Nc);have rn:0<=u:=dn (mn kp.le C) xp.le;have cn':u*(x/k)=↑(m-1)-x:=(by dsimp[u];exact Fs);refine ⟨mem_range.2 ((Nat.floor_lt rn).2 ((div_lt_iff₀ xp).2 (N2 m2' kp))),C2 (B (fl rn) (dn xp.le kp.le)) (mul_div_assoc (fn u:R) x k),C2 (mul_lt_mul_of_pos_right (fL u) (dp xp kp)) (Z:(↑(fn u)+1)*(x/k)=↑(fn u)*x/k+x/k)⟩)
 have eX:1/sX<=e1:=D (U (dL z1 lx (U (lLe xp (y:=1/4) N (V (N:(1:R)/(1/4)=4) (U (lRi (k:=4) (Pc (nc (O:4^4<=X)):(4:R)^4<=x)) N))) (by rw[(N:(2:R)*(1/4)=kh),<-sR]))) (by rw[oD,rpow_neg_one])) (D (re (lG (C2 E1 (Pc (nc x1):(10000:R)<=x))) (z:=-(1/9000))) (by dsimp[e1,e0];exact V (by rw[<-rM lx.le];exact N:(log x)^(-(1/9000):R)=((log x)^(-k3))^kt) (rL (E (W:0<=eQ P Q)))))
 have eQ':1/Q<=e0:=D (od pQ.le) (D (e1P hP pQ) (E (r0 lx.le (-k3))));have eq1:1/Q<=e1:=D eQ' (N3 (rA1 Ep (y:=2/3) (z:=kt)).symm (rpow_le_one Ep.le he.le (N:(0:R)<=2/3)) (rP Ep kt))
 let Jm (m:Nat):=Set.Ioc (log ↑(m-1)) (log m);let g0 r v:=‖(1/(dr r:K))*sF a S (dr r) v‖^2
 have gi r (hr:r∈range K1):Ig (g0 r):=(by have dp':=ltL (dp C (mp N xp)) (rb r hr).2;simpa[g0,nV dp',mW,one_div_pow,oD] using (sFi (a:=a) (S:=S) (d:=dr r) λ_=>c1).2.const_mul ((dr r^2)⁻¹))
 have mb m (hm:m∈I2 X):‖Sm m‖^2<=800*e2+4*x*∫v in Jm m,g0 (ro m) v:=(by obtain ⟨hr,Xr',m1'⟩:=hro m hm;obtain ⟨Xl,dl'⟩:=rb _ hr;have hm':=mem_Ioc.1 hm;have m0:(0:R)<↑(m-1):=np O;have mp':(0:R)< m:=np O;have d1:1/(m:R)<=log m-log ↑(m-1):=(by have:=l1 (dp m0 mp');rw[log_div m0.ne' mp'.ne',show (↑(m-1):R)/m=1-1/m by rw[cB O,sub_div,div_self mp'.ne']] at this;linarith);have lv:1/(2*x)<=volume.real (Jm m):=(by dsimp[Jm];rw[measureReal_def,volume_Ioc,ENNReal.toReal_ofReal (C2 d1 (dn z1 mp'.le))];exact D (od (Pc (nc hm'.2))) d1);have v0:=ltL (dp zero_lt_one (mp z2 xp)) lv;have h1:=sM (integrableOn_const (by rw[volume_Ioc];exact ENNReal.ofReal_ne_top):Io (λ_=>‖Sm m‖^2-800*e2) (Jm m)) ((gi (ro m) hr).integrableOn.const_mul 2) mO λv hv=>C3 (qT (u:=Sm m) (v:=(1/(dr (ro m):K))*sF a S (dr (ro m)) v)) (qL (sPC x1 Q10 hl hh K1' eK eX eq1 ha hm Xl Xr' m1' hv)) (by dsimp[e1,e2];rw[mW,rpn' Ep.le (z:=2/3)];exact N:(20*e1)^2=400*e2);rw[setIntegral_const,sM',iC] at h1;exact N4 h1 (sN mO λ_ _=>s0 _) (V (Fr:2=1/(2*x)*(4*x)) (B lv W)) v0)
 have bk r (hr:r∈range K1):∑m∈(I2 X).filter (λm=>ro m=r),∫v in Jm m,g0 (ro m) v<=2*10^5*(cMS+1)*(e0+1/Q):=(by let Br:=(I2 X).filter λm=>ro m=r;rw[sc (v:=λm=>∫v in Jm m,g0 r v) λm hm=>by rw[(G hm).2],<-integral_biUnion_finset Br (λ_ _=>mO) (λa' ha' b' hb' ne=>Set.disjoint_left.2 λv j1 j2=>by have:=mem_Ioc.1 (G ha').1;have:=mem_Ioc.1 (G hb').1;rcases lt_or_gt_of_ne ne with _|_;exact C3 (lL (nc (O:a'<=b'-1)) (np O)) j1.2 j2.1;exact C3 (lL (nc (O:b'<=a'-1)) (np O)) j2.2 j1.1) (λm _=>(gi r hr).integrableOn)];exact D (setIntegral_le_integral (gi r hr) (ev Q0)) (sL2 x1 hC Q10 Ep ha mA' (rb r hr).2))
 calc 1/x*∑m∈I2 X,‖Sm m‖^2<=800*e2+4*∑m∈I2 X,∫v in Jm m,g0 (ro m) v:=U (L (sl mb)) (by rw[sum_add_distrib,sum_const,nsmul_eq_mul,cO,(O:2*X-X=X),<-mU,mul_add];exact Fr)
  _<=800*e2+16*10^5*(cMS+1)*(k*e0):=U (aL r_ (L (V (sum_fiberwise_of_maps_to (λm hm=>(hro m hm).1) _).symm (D (U (sI _ bk) (by rw[card_range])) (L (L (E eQ':e0+1/Q<=2*e0))))))) Z
  _<=K0*e2:=D (aL r_ (L (U (B Kl) (by dsimp[e2];rw[mA,<-rpow_add_one Ep.ne'];exact N):k*e0<=2*e2))) (by dsimp[K0];exact N2 hC (rP Ep (2/3)))
  _<=_:=L e3
end
end EDP.M05b
end
section
namespace EDP.M05c
open Finset hiding pi
open Real
open EDP.M05a (mrP mrQ mrP_one mrQ_one log_mrP_div_log_mrQ mrP_lt_mrQ mrP_strictMono mr_not_too_close mr_not_too_far mrJ mrJ_spec two_pow_mrJ_le mrP_last_ge inS inSj inS_mul_prime_iff inS_mul_large_prime_iff mrIdx mrLv mrPset mrMset omegaPQ mrQpoly mrRpoly mrFpoly ramare_decomp prime_power_moment exclHom norm_exclHom_le_one inS_incl_excl halasz_weighted_liouville)
open _root_.Nat hiding log add_sub_cancel sub_mul mul_le_mul div_le_self add_le_add sqrt sqrt_pos sqrt_le_sqrt sqrt_one div_pos log_pow card_univ
open Complex (ofReal_sum mul_conj star_def normSq_eq_norm_sq)
open ZMod (val_natCast_of_lt)
open scoped Real
noncomputable section
namespace H
open DirichletCharacter
open EDP.M03a (eChar norm_eChar eChar_add eChar_int eChar_neg powVec JCount J pow_sum_le_card_mul_sum_pow JCount_le_zero JCount_affine_eq vinogradov_mvt_delta_one)
open ArithmeticFunction hiding log
abbrev R:=ℝ
abbrev C:=ℂ
abbrev DC:=DirichletCharacter C
abbrev E:=eChar
abbrev v:=liouville
abbrev lva:=@liouville_apply
abbrev V (n:ℕ):=Icc 1 n
abbrev O (X:ℕ):=Ioc X (2*X)
abbrev s (X:ℕ) (f:ℕ->R):=1/↑X*∑x∈O X,f x
abbrev T:=@le_trans
abbrev A:=@le_of_le_of_eq
abbrev tL:=@le_of_eq_of_le
abbrev N:=@mul_nonneg
abbrev l:=@mul_le_mul_of_nonneg_left
abbrev sl:=@sum_le_sum
abbrev ss:=@sum_le_sum_of_subset_of_nonneg
abbrev s0:=@sum_nonneg
abbrev nS:=@norm_sum_le
abbrev cL:=@card_le_card
abbrev mr:=@mul_le_mul_of_nonneg_right
abbrev dl:=@div_le_div_of_nonneg_left
abbrev dS:=@div_le_self
abbrev oD:=@one_div_le_one_div_of_le
abbrev d0:=@div_nonneg
abbrev mm:=@mul_le_mul
abbrev aL:=@add_le_add
abbrev a0:=@add_nonneg
abbrev p1:=@one_le_pow₀
abbrev pR:=@pow_le_pow_right₀
abbrev pL:=@pow_le_pow_left₀
abbrev lL:=@log_le_log
abbrev l0:=@log_nonneg
abbrev lP:=@log_pow
abbrev e1:=@add_one_le_exp
abbrev eG:=@exp_log
abbrev lt:=@lt_of_lt_of_le
abbrev lM:=@le_max_left
abbrev rM:=@le_max_right
abbrev n0:=@norm_nonneg
abbrev nA:=@norm_add_le
abbrev nM:=@norm_mul
abbrev nD:=@norm_div
abbrev i:=@mul_sum
abbrev sc:=@sum_comm
abbrev oM:=@one_mul
abbrev mO:=@mul_one
abbrev mC:=@mul_comm
abbrev di:=@div_le_div_iff₀
abbrev lD:=@le_div_iff₀
abbrev dL:=@div_le_iff₀
abbrev dE:=@div_le_one
abbrev dQ:=@div_eq_mul_one_div
abbrev pN:=@pow_nonneg
abbrev pP:=@pow_pos
abbrev sP:=@sqrt_pos
abbrev qN:=@sq_nonneg
abbrev z1:=@zero_le_one
abbrev sF:=@sum_filter
abbrev fn:=@sum_filter_of_ne
abbrev fw:=@sum_fiberwise_of_maps_to
abbrev eL:=@exp_le_exp
abbrev mR:=@mem_range
abbrev mF:=@mem_filter
abbrev mI:=@mem_Ioc
abbrev dm:=@Nat.div_mul_cancel
abbrev mc:=@Nat.mul_div_cancel'
abbrev la:=@lt_div_mul_add
abbrev dr:=@Nat.div_le_div_right
abbrev mL:=@Nat.le_mul_of_pos_left
abbrev lD':=@Nat.le_div_iff_mul_le
abbrev nE:=@Nat.eq_of_mul_eq_mul_left
abbrev nT:=@Nat.lt_of_mul_lt_mul_left
abbrev dM:=@div_add_mod
abbrev pL':=@pow_log_le_self
abbrev mp:=@mul_pos
abbrev ep:=@exp_pos
abbrev dp:=@div_pos
abbrev lf:=@lt_floor_add_one
abbrev lF:=@le_floor
abbrev lS:=@Real.le_sqrt
abbrev sA:=@sum_add_distrib
abbrev fl:=@floor_le
abbrev lr:=@le_rfl
abbrev sL:=@sqrt_le_sqrt
abbrev lc:=@le_ceil
abbrev nR:=@Complex.norm_real
abbrev cN:=@Complex.norm_natCast
abbrev mdl:=@mul_div_le
abbrev dml:=@div_mul_le_self
abbrev aM:=@abs_mul
abbrev aP:=@abs_of_pos
abbrev aN:=@abs_of_nonneg
abbrev aG:=@abs_nonneg
abbrev eM:=@exp_nat_mul
abbrev ma:=@mul_assoc
abbrev mA':=@mul_div_assoc
abbrev rn:=@Real.norm_of_nonneg
abbrev c0:=@one_div_mul_cancel
abbrev uC:=@ZMod.isUnit_iff_coprime
abbrev ld:=@le_of_dvd
abbrev dv:=@div_le_div₀
abbrev cI:=@card_Icc
abbrev cU:=@card_Ico
abbrev cR:=@card_range
abbrev cA:=@congrArg
abbrev rN:=@rpow_natCast
abbrev rE:=@rpow_le_rpow_of_exponent_le
abbrev sQ:=@sq_sum_le_card_mul_sum_sq
abbrev dl':=@Nat.div_lt_iff_lt_mul
section
variable {a b:Type*} {t:Finset a} {p:a->Prop} [DecidablePred p] {f:a->R} {u:a} {m n k:ℕ} {x y z:R}
abbrev I (h:u∈t.filter p):=mF.1 h
abbrev fi (h1:u∈t) (h2:p u):=mF.2 ⟨h1,h2⟩
abbrev Z [AddCommMonoid b] {u w:a->b} (h:∀y∈t,u y=w y):=sum_congr rfl h
abbrev ic (h:k∈Icc m n):=mem_Icc.1 h
abbrev mi (h1:m<=k) (h2:k<=n):=mem_Icc.2 ⟨h1,h2⟩
abbrev io (h:k∈Ioc m n):=mI.1 h
lemma sC (c:R):∑_∈t,c=t.card*c:=by rw[sum_const,nsmul_eq_mul]
lemma sI (c:R) (h:∀y∈t,f y<=c):∑y∈t,f y<=t.card*c:=A (sl h) (sC c)
lemma nl {u:a->C} {c:R} (h:∀y∈t,‖u y‖<=c):‖∑y∈t,u y‖<=t.card*c:=T (nS t u) (sI c h)
lemma nL {u:a->C} (h:∀y∈t,‖u y‖<=1):‖∑y∈t,u y‖<=t.card:=A (nl h) (mO _)
lemma nn (n:ℕ):(0:R)<=n:=cast_nonneg n
lemma o (h:0<n):(0:R)<n:=cast_pos.2 h
lemma K (h:m<=n):(m:R)<=n:=cast_le.2 h
lemma n1 (h:1<=n):(1:R)<=n:=by exact_mod_cast h
lemma n' (h:(1:R)<=n):1<=n:=by exact_mod_cast h
lemma F [n.AtLeastTwo]:(0:R)<=OfNat.ofNat n:=by rw[<-cast_ofNat];exact nn n
lemma Zp [n.AtLeastTwo]:(0:R)<OfNat.ofNat n:=by rw[<-cast_ofNat];exact o (zero_lt_of_lt Nat.AtLeastTwo.prop)
lemma pw [n.AtLeastTwo] (h:1<=x):x<=x^n:=le_self_pow₀ h (NeZero.ne n)
lemma B (n:ℕ):(0:R)<=1/n:=d0 z1 (nn n)
lemma b2 (h1:x<=1) (h0:0<=y) (h2:y<=z):x*y<=z:=A (mm h1 h2 h0 z1) (oM z)
lemma nm {u w:C} (hu:‖u‖<=1) (hw:‖w‖<=1):‖u*w‖<=1:=tL (nM u w) (mul_le_one₀ hu (n0 _) hw)
lemma ns {u:C} (h:‖u‖<=1):‖star u‖<=1:=tL (norm_star u) h
lemma p0 (h:10<=x):0<x/\1<=x:=⟨lt Zp h,by linarith⟩
lemma ea (x y:R):E (x+y)=E x*E y:=eChar_add x y
lemma en (x:R):‖E x‖=1:=norm_eChar x
lemma ei (k:ℤ):E k=1:=eChar_int k
lemma v1 (n:ℕ):‖(v n:C)‖<=1:=by rcases eq_or_ne n 0 with rfl|h;simp;simp[lva h]
lemma vm (ha:m≠0) (hb:n≠0):v (m*n)=v m*v n:=by simp[lva,mul_ne_zero ha hb,ha,hb,cardFactors_mul ha hb,pow_add]
lemma c1 (n:ℕ):((V n).card:R)=n:=by rw[cI,Nat.add_sub_cancel]
lemma c2 (X:ℕ):((O X).card:R)=X:=by rw[card_Ioc,two_mul,Nat.add_sub_cancel]
lemma dL' (a b:ℕ):((a/b:ℕ):R)<=↑a/b:=by rcases eq_or_ne b 0 with rfl|h;simp;rw[lD (o (pos_of_ne_zero h))];exact_mod_cast dml a b
lemma eN (k:ℕ):(2:R)^k<=exp k:=A (pL F (by linarith[e1 1]) k) (by rw[<-eM];simp)
lemma e5:(10:R)<=exp 5:=T (by norm_num) (eN 5)
lemma ek (h:exp 5<=x):exp 1000<=x^200:=tL (by rw[<-eM];norm_num) (pL (ep 5).le h 200)
lemma wP (hW:10<=x) (hH:x^206<=y):x^200<y/x^5:=(lt_div_iff₀ (pP (p0 hW).1 5)).2 (by rw[<-pow_add];exact (pow_lt_pow_right₀ (by linarith) (by omega)).trans_le hH)
lemma lE (h:exp x<=y):x<=log y:=tL (log_exp x).symm (lL (ep x) h)
lemma ag {a} {t:Finset a} {f:a->R} (hd:0<x) (hc:(t.card:R)=x) (hf:∀u∈t,f u<=y):1/x*∑u∈t,f u<=y:=A (l (sI y hf) (d0 z1 hd.le)) (by rw[hc,<-ma,c0 hd.ne',oM])
lemma es {t:Finset ℕ} (u:R) (k:ℕ) (g:ℕ->C):‖∑j∈t,g j*E (u*↑(k+j))‖=‖∑j∈t,g j*E (u*j)‖:=by trans ‖E (u*k)*∑j∈t,g j*E (u*j)‖;exact cA norm (by rw[i];exact Z λj _=>by rw[cast_add,mul_add,ea];ring);rw[nM,en,oM]
lemma s1 {G} [AddCommMonoid G] (m h:ℕ) (f:ℕ->G):∑j∈V h,f (m+j)=∑t∈Ioc m (m+h),f t:=by rw[show V h=Ioc 0 h by ext;simp;omega,<-sum_image (g:=(m+·)) (λ_ _ _ _=>add_left_cancel),image_add_left_Ioc,add_zero]
end
def fI (P Q Y:R) (n:ℕ):C:=@ite _ (inS P Q Y n) (Classical.dec _) (v n:C) 0
def eI (P Q Y:R) (n:ℕ):R:=@ite _ (inS P Q Y n) (Classical.dec _) 0 1
lemma f1 (P Q Y:R) (n:ℕ):‖fI P Q Y n‖<=1:=by unfold fI;split_ifs;exact v1 n;simp
lemma fe (P Q Y t:R) (n:ℕ):‖fI P Q Y n*E t‖<=1:=nm (f1 _ _ _ _) (en _).le
def aS (P Q Y u:R) (X H:ℕ):R:=s X λx=>1/↑H*‖∑j∈V H,fI P Q Y (x+j)*E (u*j)‖
lemma sSq {a b:ℕ} (ha:1<=a):∑k∈Ioc a b,(1:R)/↑k^2<=(1:R)/a:=by
 by_cases h:a<=b;swap;rw[Ioc_eq_empty (by omega),sum_empty];exact B a
 suffices ∑k∈Ioc a b,(1:R)/↑k^2<=(1:R)/a-1/b by linarith[B b]
 induction b,h using le_induction with | base => simp | succ m hm ih => rw[sum_Ioc_succ_top hm];have q1:=o (ha.trans hm);have q2:=o (succ_pos m);have:(1:R)/↑(m+1)^2<=1/m-1/↑(m+1):=(by rw[div_sub_div _ _ q1.ne' q2.ne',di (pP q2 2) (mp q1 q2)];push_cast;nlinarith);linarith
lemma eS (t:R):‖E t-1‖=2*|sin (π*t)|:=by unfold E eChar;rw[show (2:C)*π*Complex.I*t=Complex.I*((2*π*t:R):C) by push_cast;ring,Complex.norm_exp_I_mul_ofReal_sub_one];simp[show 2*π*t/2=π*t by ring]
lemma el (t:R):‖E t-1‖<=7*|t|:=by rw[eS];have:=abs_sin_le_abs (x:=π*t);rw[aM,aP pi_pos] at this;nlinarith[pi_lt_d4,aG t]
lemma sB {h H:ℕ} (G:ℕ->C):∑j∈V H,G j=(∑k∈range (H/h),∑r∈V h,G (k*h+r))+∑j∈Ioc (H/h*h) H,G j:=by have u {a b:ℕ} (e:a<=b):∑j∈V b,G j=∑j∈V a,G j+∑j∈Ioc a b,G j:=(by rw[<-sum_union (disjoint_left.2 λ_ x y=>by simp[V] at x y;omega)];congr 1;ext;simp;omega);rw[u (dml H h)];congr 1;generalize H/h=M;induction M with | zero => simp | succ m ih => rw[sum_range_succ,<-ih,s1,u (by rw[add_mul,oM];omega:m*h<=(m+1)*h),add_mul,oM]
abbrev dI (x:R):R:=|x-round x|
def mD (U b:R):R:=if dI b=0 then U else min U (1/(2*dI b))
lemma D0 {U:R} (hU:0<=U) (b:R):0<=mD U b:=by unfold mD;split_ifs;exact hU;exact le_min hU (d0 z1 (N F (aG _)))
lemma Dn (U x:R):mD U (-x)=mD U x:=by have g y:dI (-y)<=dI y:=A (round_le (-y) (-round y)) (by push_cast;rw[show -y- -(round y:R)=-(y-round y) by ring,abs_neg]);unfold mD;rw[le_antisymm (g x) (by simpa using g (-x))]
lemma eI' {a b0:ℕ} {U:R} (hU:((Icc a b0).card:R)<=U) (b:R):‖∑m∈Icc a b0,E (b*m)‖<=mD U b:=by have ht:‖∑m∈Icc a b0,E (b*m)‖<=U:=T (nL λ_ _=>(en _).le) hU;unfold mD;split_ifs with h0;exact ht;refine le_min ht ?_;have dP:0<dI b:=(aG _).lt_of_ne' h0;by_cases h:a<=b0;swap;simp[Icc_eq_empty h];have tl:(E b-1)*∑m∈Icc a b0,E (b*m)=E (b*↑(b0+1))-E (b*a):=(by rw[i,Z λ(m:ℕ) _=>show (E b-1)*E (b*m)=E (b*↑(m+1))-E (b*m) by rw[sub_mul,oM,<-ea];congr 2;push_cast;ring];clear hU ht;induction b0,h using le_induction with | base => simp | succ k hk ih => rw[sum_Icc_succ_top (by omega),ih];ring);have dn:4*dI b<=‖E b-1‖:=(by let t:=b-round b;rw[show E b=E t by rw[show b=t+round b by unfold t;ring,ea,ei,mO],eS];have h1:|π*t|=π*|t|:=(by rw[aM,aP pi_pos]);have hs:=T (mul_le_sin (aG _) (by rw[h1];nlinarith[pi_pos,abs_sub_round b]:|π*t|<=π/2)) (A (le_abs_self _) (by rcases le_total 0 (π*t) with g|g;rw[aN g];rw[abs_of_nonpos g,sin_neg,abs_neg]));rw[h1,show 2/π*(π*|t|)=2*|t| by field_simp[pi_pos.ne']] at hs;linarith);have hm:=cA norm tl;rw[nM] at hm;rw[lD (mp Zp dP)];linarith[T (mr dn (n0 _)) (tL hm (show ‖E (b*↑(b0+1))-E (b*a)‖<=2 from T (norm_sub_le _ _) (by rw[en,en];norm_num)))]
lemma vin {u:R} {a:ℤ} {q P:ℕ} (hq:1<=q) (hc:Coprime a.natAbs q) (ha:|u-↑a/q|<=1/↑q^2) {U:R} (hU:1<=U):∑n∈range P,mD U (u*n)<=4*(↑P/q+1)*(U+q*(log q+2)):=by
 classical
 have qp:=o hq;have:NeZero q:=⟨by omega⟩;have ql:0<=log (q:R)+2:=a0 (l0 (n1 hq)) F;let S:=(range q).filter λk=>2<=k/\k+3<=q;have hb (y:ℕ):∑r∈range q,mD U (u*↑(y+r))<=4*(U+q*(log q+2)):=(by let t:=q*(u*y);let c:ℤ:=⌊t⌋;let f (r:ℕ):=(((c+a*r:ℤ):ZMod q)).val;let g (k:ℕ):R:=if 2<=k/\k+3<=q then q*(1/↑(k-1)+1/↑(q-2-k)) else U;have pt r (hr:r∈range q):mD U (u*↑(y+r))<=g (f r):=(by let x:=u*↑(y+r);unfold g;split_ifs with hk;swap;unfold mD;split_ifs;exact lr;exact min_le_left _ _;let k:=f r;obtain ⟨M,hM⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd (c+a*r-k) q).1 (by simp[k,f]);let e:=(t-c)+q*((u-↑a/q)*r);have ex:q*x=↑q*M+k+e:=(by have:(c:R)+↑a*r-k=↑q*M:=(by exact_mod_cast hM);unfold x e t;push_cast;field_simp[qp.ne'];linarith);have el:-1<e/\e<2:=(by have er:|q*((u-↑a/q)*r)|<1:=(by rw[aM,aP qp,aM,aN (nn r)];exact (A (l (mr ha (nn r)) qp.le) (by field_simp[qp.ne'])).trans_lt ((div_lt_one qp).2 (cast_lt.2 (mR.1 hr))));unfold e;constructor <;> linarith[abs_lt.1 er,Int.floor_le t,Int.lt_floor_add_one t]);let m:=min (k-1) (q-2-k);have mP:=o (by omega:0 < m);have dg:↑m/q<=dI x:=(by rw[dL qp,mC,<-aP qp,<-aM,mul_sub,ex,le_abs];set z:=round x;have h1:(m:R)+1<=k:=(by exact_mod_cast (by omega:m+1<=k));have h2:(m:R)+2+k<=q:=(by exact_mod_cast (by omega:m+2+k<=q));rcases le_or_gt z M with h|h;left;nlinarith[(by exact_mod_cast h:(z:R)<=M),qp];right;nlinarith[(by exact_mod_cast (by omega:M+1<=z):(M:R)+1<=z),qp]);unfold mD;rw[if_neg (lt (dp mP qp) dg).ne'];refine T (min_le_right _ _) (T (oD (dp mP qp) (by linarith[dg,d0 (nn m) qp.le]:↑m/q<=2*dI x)) ?_);rw[one_div_div,dQ];refine l ?_ qp.le;unfold m;rcases le_total (k-1) (q-2-k) with h|h;rw[min_eq_left h];linarith[B (q-2-k)];rw[min_eq_right h];linarith[B (k-1)]);refine T (A (sl pt) (sum_image (s:=range q) (g:=f) (λr1 h1 r2 h2 e=>by have au:IsUnit (a:ZMod q):=(by have w:=(uC _ _).2 hc;rcases Int.natAbs_eq a with h|h <;> rw[h];simpa using w;simpa using w.neg);have:=cA ZMod.val (au.mul_left_cancel (add_left_cancel (by simpa using ZMod.val_injective q e:(c:ZMod q)+a*r1=c+a*r2)));rwa[val_natCast_of_lt (mR.1 h1),val_natCast_of_lt (mR.1 h2)] at this)).symm) (T (ss (λk hk=>by rcases mem_image.1 hk with ⟨r,_,rfl⟩;exact mR.2 (ZMod.val_lt _)) λk _ _=>by unfold g;split_ifs;exact N qp.le (a0 (B _) (B _));linarith) ?_);rw[<-sum_filter_add_sum_filter_not (range q) (λk=>2<=k/\k+3<=q)];have b1:∑k∈(range q).filter (λk=>¬(2<=k/\k+3<=q)),g k<=4*U:=(by rw[Z λk hk=>if_neg (I hk).2,sC];exact mr (by exact_mod_cast (cL (λk hk=>by have:=mR.1 (I hk).1;have:=(I hk).2;simp;omega:(range q).filter _⊆range 2∪Ico (q-2) q)).trans ((card_union_le _ _).trans (by rw[cR,cU];omega))) (by linarith));have b2:∑k∈S,g k<=2*↑q*(log q+2):=(by rw[Z λk hk=>if_pos (I hk).2,<-i,sA];have si (h:ℕ->ℕ) (h1:∀k,2<=k/\k+3<=q->1<=h k/\h k<=q) (hi:∀a b,2<=a/\a+3<=q->2<=b/\b+3<=q->h a=h b->a=b):∑k∈S,(1:R)/(h k)<=log q+2:=(by rw[<-sum_image (f:=λj:ℕ=>(1:R)/j) (λa ha b hb=>hi a b (I ha).2 (I hb).2)];have hh:=EDP.M02a.sum_inv_Icc_le_log (a:=1) lr hq;simp only[cast_one,div_one] at hh;exact T (ss (image_subset_iff.2 λk hk=>mi (h1 k (I hk).2).1 (h1 k (I hk).2).2) λ_ _ _=>B _) (by linarith));exact A (l (by linarith[si (·-1) (λ_ _=>by omega) (λ_ _ _ _ _=>by omega),si (q-2-·) (λ_ _=>by omega) (λ_ _ _ _ _=>by omega)]:_<=2*(log q+2)) qp.le) (by ring));nlinarith[N qp.le ql]);have hK:∑n∈range ((P/q+1)*q),mD U (u*n)=∑b∈range (P/q+1),∑r∈range q,mD U (u*↑(b*q+r)):=(by generalize P/q+1=M;induction M with | zero => simp | succ m ih => rw[add_mul,oM,sum_range_add,ih,sum_range_succ]);exact T (A (ss (range_mono (by rw[add_mul,oM];have:=la (a:=P) hq;omega:P<=(P/q+1)*q)) λ_ _ _=>D0 (by linarith) _) hK) (A (T (A (sI _ λb _=>hb (b*q)) (by rw[cR])) (mr (by push_cast;linarith[dL' P q]:((P/q+1:ℕ):R)<=↑P/q+1) (by nlinarith[N qp.le ql]))) (by ring))
lemma mB {X H q P:ℕ} {a:ℤ} {u W:R} {S:Finset ℕ} {t:ℕ->C} (hW:1<=W) (H1:1<=H) (wP:W<=P) (pW:P<=H/W) (ql:W<q) (qh:q<=H/W) (hc:Coprime a.natAbs q) (ha:|u-↑a/q|<=1/↑q^2) (lH:200<=log (H:R)) (hS:∀p∈S,P<=p/\p<2*P) (ht:∀x,‖t x‖<=1):∑m∈V (3*X/P),‖∑p∈S,(v p:C)*E (u*↑(m*p))*∑x∈(O X).filter (λx=>x < m*p/\m*p<=x+H),t x‖<=50*↑H*X*√(log H)/√W:=by
 classical
 have Wp:=lt zero_lt_one hW;have Hp:=o H1;have hP:=n' (T hW wP);have Pp:=o hP;have l1:=T F lH;let M:=3*X/P;let U:R:=2*↑H/P;let r (x m p:ℕ):=x < m*p/\m*p<=x+H;have U0:0<=U:=(by positivity);let g m:=∑p∈S,(v p:C)*E (u*↑(m*p))*∑x∈(O X).filter (λx=>r x m p),t x;let f m p x:C:=if r x m p then (v p:C)*E (u*↑(m*p))*t x else 0;let J (x y z w:ℕ):=(V M).filter λm=>r z m x/\r w m y;let D (x y:ℕ):R:=u*((x:ℤ)-y);let G (x y z w:ℕ):C:=(v x:C)*star (v y:C)*(t z*star (t w))*∑m∈J x y z w,E (D x y*m);have h2:∑m∈V M,‖g m‖^2<=4*↑X*H*∑x∈S,∑y∈S,mD U (D x y):=(by have Ce:((∑m∈V M,‖g m‖^2:R):C)=∑x∈S,∑y∈S,∑z∈O X,∑w∈O X,G x y z w:=(by rw[ofReal_sum,Z λm _=>show ((‖g m‖^2:R):C)=∑x∈S,∑y∈S,∑z∈O X,∑w∈O X,f m x z*star (f m y w) by rw[show g m=∑p∈S,∑x∈O X,f m p x from Z λp _=>by unfold f;rw[i,sF],<-normSq_eq_norm_sq,<-mul_conj,<-star_def,star_sum,sum_mul_sum];exact Z λ_ _=>Z λ_ _=>by rw[star_sum,sum_mul_sum],sc];refine Z λx _=>?_;rw[sc];refine Z λy _=>?_;rw[sc];refine Z λz _=>?_;rw[sc];refine Z λw _=>?_;unfold G;rw[i,sF];refine Z λm _=>?_;unfold f;by_cases h1:r z m x;swap;simp[h1];by_cases h2:r w m y;swap;simp[h2];rw[if_pos h1,if_pos h2,if_pos ⟨h1,h2⟩];simp only[star_mul'];rw[<-eChar_neg,show E (D x y*m)=E (u*↑(m*x))*E (-(u*↑(m*y))) by unfold D;rw[<-ea];congr 1;push_cast;ring];ring);have iq x (hx:x∈S) y (hy:y∈S):‖∑z∈O X,∑w∈O X,G x y z w‖<=4*↑X*H*mD U (D x y):=(by have xg:=(hS _ hx).1;have yl:=(hS _ hy).2;have xp:=lt hP xg;have yp:=lt hP (hS _ hy).1;refine A (T (nS _ _) (A (sI (4*↑H*mD U (D x y)) λz _=>?_) (by rw[c2]))) (by ring);rw[<-fn (p:=λw=>(J x y z w).Nonempty) λw _ ne=>by by_contra h;unfold G at ne;rw[not_nonempty_iff_eq_empty.1 h] at ne;simp at ne];refine T (nl λw hw=>?_) (mr (by exact_mod_cast (cL (λw hw=>by obtain ⟨m,hm⟩:=(I hw).2;have h:=(I hm).2;have:z*y/x<=m*y:=(div_le_iff_le_mul_add_pred xp).2 (by nlinarith only[h.1.1,xp]);have:=Nat.lt_of_mul_lt_mul_right (by nlinarith only[h.1.2,la (a:=z*y) xp,xg,yl]:m*y*x<(z*y/x+2*H+2)*x);exact mi (by omega) (by omega):(O X).filter _⊆Icc (z*y/x-H) (z*y/x+2*H))).trans (by rw[cI];omega)) (D0 U0 _));unfold G;rw[nM];refine b2 (nm (nm (v1 _) (ns (v1 _))) (nm (ht _) (ns (ht _)))) (n0 _) ?_;rw[show J x y z w=Icc (max (max 1 (z/x+1)) (w/y+1)) (min (min M ((z+H)/x)) ((w+H)/y)) by ext m;simp only[J,V,r,mF,mem_Icc,max_le_iff,le_min_iff,succ_le_iff,dl' xp,dl' yp,lD' xp,lD' yp];tauto];refine eI' (T (K (T (cL (Icc_subset_Icc (T (rM _ _) (lM _ _)) (T (min_le_left _ _) (min_le_right _ _)))) (by rw[cI];have:=dr (c:=x) (le_add_right z H);have:(z+H)/x < z/x+H/x+2:=(dl' xp).2 (by nlinarith only[dM z x,dM H x,mod_lt z xp,mod_lt H xp]);omega:_<=H/x+1))) (by push_cast;linarith[dL' H x,dl Hp.le Pp (K xg),(one_le_div Pp).2 (T pW (dS Hp.le hW)),show U=↑H/P+↑H/P by unfold U;ring])) _);rw[show ∑m∈V M,‖g m‖^2=‖((∑m∈V M,‖g m‖^2:R):C)‖ by rw[nR,rn (s0 λ_ _=>qN _)],Ce];exact A (T (nS _ _) (sl λx hx=>T (nS _ _) (sl λy hy=>iq x hx y hy))) (by simp_rw[<-i]));have S2:∑x∈S,∑y∈S,mD U (D x y)<=2*↑P*∑n∈range P,mD U (u*n):=(by rw[sc];refine T (sI _ λy hy=>show ∑x∈S,mD U (D x y)<=2*∑n∈range P,mD U (u*n) by rw[<-fw (g:=λx=>(x-y)+(y-x)) (t:=range P) λx hx=>by have:=hS x hx;have:=hS y hy;exact mR.2 (by omega),i];refine sl λn _=>?_;rw[Z λx hx=>show mD U (D x y)=mD U (u*n) by have e:=(I hx).2;unfold D;rcases le_total y x with h|h;rw[show x=y+n by omega];congr 1;push_cast;ring;rw[<-Dn,show y=x+n by omega];congr 1;push_cast;ring,sC];exact mr (by exact_mod_cast (cL (λx hx=>by have:=(I hx).2;simp;omega:S.filter _⊆{y+n,y-n})).trans ((card_insert_le _ _).trans (by simp))) (D0 U0 _)) (A (mr (K (A (cL (λp hp=>mem_Ico.2 (hS p hp):S⊆Ico P (2*P))) (by rw[cU,two_mul,Nat.add_sub_cancel]))) (N (F (n:=2)) (s0 λ_ _=>D0 U0 _))) (by ring)));have vs:4*(↑P/q+1)*(U+q*(log q+2))<=100*(H*log H/W):=(by have qp:=Wp.trans ql;have lq:log (q:R)+2<=2*log (H:R):=(by linarith[lL qp (T qh (dS Hp.le hW))]);have q0:=a0 (l0 (T hW ql.le)) (F (n:=2));rw[show 4*(↑P/q+1)*(U+q*(log q+2))=8*(↑H/q)+4*(P*(log q+2))+8*(↑H/P)+4*(q*(log q+2)) by unfold U;field_simp[Pp.ne',qp.ne'];ring];nlinarith only[dl Hp.le Wp ql.le,dl Hp.le Wp wP,(by rw[mul_div_right_comm];exact le_mul_of_one_le_right (d0 Hp.le Wp.le) (by linarith):H/W<=H*log H/W),mm pW lq q0 (d0 Hp.le Wp.le),mm qh lq q0 (d0 Hp.le Wp.le),show H/W*(2*log H)=2*(H*log H/W) by ring,d0 Hp.le Wp.le]);refine le_of_pow_le_pow_left₀ (n:=2) (by omega) (by positivity) ?_;refine T (T (T (sQ (s:=V M) (f:=λm=>‖g m‖)) (l (T h2 (l (T S2 (l (T (vin (n' (by linarith)) hc ha ((one_le_div Pp).2 (by linarith[pW,dS Hp.le hW]))) vs) (by positivity))) (by positivity))) (nn _))) (mr (by rw[c1];simpa[cast_mul] using dL' (3*X) P:((V M).card:R)<=3*↑X/P) (by positivity))) ?_;simp only[div_pow,mul_pow,sq_sqrt l1,sq_sqrt Wp.le];field_simp[Pp.ne',Wp.ne'];nlinarith only[(by positivity:0<=↑H^2*↑X^2*log H),Pp,Wp]
lemma mA {X H q:ℕ} {a:ℤ} {u W Y:R} (hW:exp 5<=W) (hH:W^206<=H) (hx:(H:R)<=X/4) (q0:H/W^5<=exp √(log Y)) (ql:W<q) (qh:q<=H/W) (hc:Coprime a.natAbs q) (ha:|u-↑a/q|<=1/↑q^2) (lH:200<=log (H:R)):aS (W^200) (H/W^5) Y u X H<=112*log H*√(log H)/√W:=by
 classical
 let P:=W^200;let Q:=H/W^5;let f:=fI P Q Y;let M:=omegaPQ P Q;let L:=log (H:R);let z:=↑H*X*L*√L/√W;have w0:=T e5 hW;have ⟨Wp,W1⟩:=p0 w0;have Pe:=ek hW;have Pg:=T w0 (pw (n:=200) W1);have Pp:=lt Zp Pg;have PQ:=wP w0 hH;have Qp:=Pp.trans PQ;have Hp:=lt (pP Wp 206) hH;have H1:=n' (T (p1 W1) hH);have Xp:(0:R)<X:=(by linarith only[Hp,hx]);have h3:2*X+H<=3*X:=(by have:H<=X:=cast_le.1 (by linarith only[hx,Xp]:(H:R)<=X);omega);have sJ:=mrJ_spec (T (eL.2 (by norm_num)) (T Pe PQ.le)) q0;let D x:C:=∑j∈V H,f (x+j)*E (u*↑(x+j));let t x:C:=if D x=0 then 0 else star (D x)/(‖D x‖:C);have ht x:‖t x‖<=1:=(by unfold t;split_ifs with h;simp;rw[nD,norm_star,nR,rn (n0 _),div_self (norm_pos_iff.2 h).ne']);let w n:C:=∑x∈(O X).filter (λx=>x<n/\n<=x+H),t x;have hw n:‖w n‖<=H:=T (nL λ_ _=>ht _) (T (K (cL (λx hx=>by have:=(I hx).2;exact mem_Ico.2 ⟨by omega,by omega⟩:((O X).filter _⊆Ico (n-H) n)))) (by rw[cU];exact K (by omega)));have hw0 n (hn:n∉Ioc X (2*X+H)):w n=0:=sum_eq_zero λx hx=>by simp only[O,mF,mI] at hx hn;omega
 let S:=(Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime;let K' n:=S.filter (·∣n);let J p:=V (3*X/p);let G (m p d:ℕ):C:=if inSj P Q Y 1 m then (v m:C)*(v p:C)*E (u*↑(m*p))*w (m*p)/d else 0;let g p:=∑m∈J p,G m p (M m+1);let U:=∑p∈S,g p
 have md:‖(∑x∈O X,t x*D x)-U‖<=12*↑H*X/P:=by
  have e0:∑x∈O X,t x*D x=∑p∈S,∑m∈J p,G m p (M (m*p)):=by
   trans ∑n∈Ioc X (2*X+H),f n*E (u*n)*w n;rw[Z λx hx=>show t x*D x=∑n∈Ioc X (2*X+H),if x<n/\n<=x+H then t x*(f n*E (u*n)) else 0 by have:=io hx;unfold D;rw[i,<-sF,s1 x H (λn=>t x*(f n*E (u*n)))];congr 1;ext n;simp;omega,sc];exact Z λn _=>by unfold w;rw[<-sF,i];exact Z λ_ _=>by ring
   trans ∑n∈Ioc X (2*X+H),∑p∈K' n,G (n/p) p (M n)
   . refine Z λn hn=>?_;have pi p (hp:p∈K' n):inSj P Q Y 1 (n/p)<->inS P Q Y n:=(by have hp':=I hp;have pm:=I hp'.1;have hI:=ic pm.1;have h1:=inS_mul_prime_iff (X₀:=Y) (m:=n/p) (T (by norm_num) Pg) PQ (mi lr sJ.1) pm.2 (by rw[mrP_one Pp];exact T (lc P) (K hI.1)) (by rw[mrQ_one Qp];exact T (K hI.2) (fl Qp.le));rw[dm hp'.2] at h1;exact h1.symm);unfold f fI;by_cases hS:inS P Q Y n;rw[if_pos hS];obtain ⟨p,h1,h2,h3,h4⟩:=hS 1 (mi lr sJ.1);rw[mrP_one Pp] at h3;rw[mrQ_one Qp] at h4;have wp:0<M n:=card_pos.2 ⟨p,fi (fi (mi (ceil_le.2 h3) (lF h4)) h1) h2⟩;rw[Z λp hp=>show G (n/p) p (M n)=(v n:C)*E (u*n)*w n/(M n:C) by have hp':=I hp;have pm:=I hp'.1;have hm:=dm hp'.2;have:=io hn;unfold G;rw[if_pos ((pi p hp).2 hS),hm,<-Int.cast_mul,<-vm (λz=>by rw[z,zero_mul] at hm;omega) pm.2.ne_zero,hm],sum_const,nsmul_eq_mul];exact (mul_div_cancel₀ _ (cast_ne_zero.2 wp.ne')).symm;simp[hS];symm;exact sum_eq_zero λp hp=>by unfold G;rw[if_neg (mt (pi p hp).1 hS)]
   . unfold K';simp_rw[sF];rw[sc];refine Z λp hp=>?_;have pp:=(I hp).2.pos;rw[<-sF];symm;rw[<-fn (p:=λm=>m*p∈Ioc X (2*X+H)) λm _ ne=>by by_contra h;exact ne (by unfold G;rw[hw0 (m*p) h];simp)];exact sum_bij (λm _=>m*p) (λm hm=>fi (I hm).2 (dvd_mul_left p m)) (λ_ _ _ _ h=>Nat.eq_of_mul_eq_mul_right pp h) (λn hn=>by have hn':=I hn;have:=io hn'.1;exact ⟨n/p,fi (mi (Nat.div_pos (ld (by omega) hn'.2) pp) (dr (by omega:n<=3*X))) (by rw[dm hn'.2];exact hn'.1),dm hn'.2⟩) (λm _=>by rw[Nat.mul_div_cancel m pp])
  rw[e0];unfold U g;rw[<-sum_sub_distrib];have dP p (hp:p∈S):‖(∑m∈J p,G m p (M (m*p)))-∑m∈J p,G m p (M m+1)‖<=6*↑H*X/↑p^2:=(by have pr:=(I hp).2;rw[<-sum_sub_distrib,<-fn (p:=λm=>p∣m) λm _ ne=>by by_contra nd;refine ne (sub_eq_zero.2 (cA (G m p) ?_));have hs:K' (m*p)=insert p (K' m):=(by ext r;simp only[K',mF,mem_insert];constructor;rintro ⟨h1,h2⟩;rcases (I h1).2.dvd_mul.1 h2 with h|h;exact Or.inr ⟨h1,h⟩;exact Or.inl ((prime_dvd_prime_iff_eq (I h1).2 pr).1 h);rintro (e|⟨h1,h2⟩);rw[e];exact ⟨hp,dvd_mul_left p m⟩;exact ⟨h1,dvd_mul_of_dvd_left h2 p⟩);change (K' (m*p)).card=(K' m).card+1;rw[hs,card_insert_of_notMem (by simp[K',nd])]];have cd:(((J p).filter (p∣·)).card:R)<=3*↑X/↑p^2:=T (K (card_le_card_of_injOn (t:=J (p^2)) (·/p) (λm hm=>by have:=ic (I hm).1;exact mi (Nat.div_pos (ld (by omega) (I hm).2) pr.pos) (A (dr (c:=p) this.2) (by rw[Nat.div_div_eq_div_mul,sq]))) (λa ha b hb e=>by dsimp only at e;rw[<-dm (I ha).2,<-dm (I hb).2,e]))) (by rw[c1];have:=dL' (3*X) (p^2);push_cast at this;exact this);have gb m d (hd:1<=d):‖G m p d‖<=H:=(by unfold G;split_ifs;rw[nD,cN,nM];exact T (dS (N (n0 _) (n0 _)) (n1 hd)) (b2 (nm (nm (v1 m) (v1 p)) (en _).le) (n0 _) (hw _));simp);exact T (nl λm _=>T (norm_sub_le _ _) (A (aL (gb m _ (card_pos.2 ⟨p,fi hp (dvd_mul_left p m)⟩)) (gb m _ (succ_pos _))) (two_mul _).symm)) (A (mr cd (N F Hp.le)) (by ring)));refine T (T (nS _ _) (sl dP)) ?_;simp_rw[dQ (6*(H:R)*X)];rw[<-i];have:10<=⌈P⌉₊:=(by exact_mod_cast T Pg (lc P));exact A (l (T (T (ss (λp hp=>by have:=ic (I hp).1;exact mI.2 ⟨by omega,this.2⟩:S⊆Ioc (⌈P⌉₊-1) ⌊Q⌋₊) λ_ _ _=>d0 z1 (qN _)) (sSq (by omega))) (by rw[cast_sub (by omega),cast_one,di (by linarith only[T Pg (lc P)]) Pp];linarith only[lc P,Pg]:1/↑(⌈P⌉₊-1)<=2/P)) (by positivity)) (by ring)
 let k0:=Nat.log 2 ⌈P⌉₊;let k1:=Nat.log 2 ⌊Q⌋₊;let S0 k:=S.filter λp=>Nat.log 2 p=k;have fQ:⌊Q⌋₊≠0:=(by have:=lF (by norm_num;linarith only[Pg,PQ]:((2:ℕ):R)<=Q);omega);have mb:‖U‖<=100*z:=(by unfold U;rw[<-fw (f:=g) (g:=Nat.log 2) (t:=Icc k0 k1) λp hp=>by have hI:=ic (I hp).1;exact mi (log_mono_right hI.1) (log_mono_right hI.2)];have cK:((Icc k0 k1).card:R)<=2*L:=(by have h2:=lL (pP Zp k1) (T (show (2:R)^k1<=⌊Q⌋₊ by exact_mod_cast pL' 2 fQ) (T (fl Qp.le) (dS Hp.le (p1 W1))));rw[lP] at h2;have:=K (by rw[cI];omega:(Icc k0 k1).card<=k1+1);push_cast at this;nlinarith only[h2,this,lH,log_two_gt_d9]);refine T (T (nS _ _) (sI (50*↑H*X*√L/√W) λk hk=>?_)) (A (mr cK (by positivity)) (by unfold z;ring));have q' p (hp:p∈S0 k):Nat.Prime p/\2^k<=p/\p<2*(2^k):=(by have h1:=I hp;have pr:=(I h1.1).2;exact ⟨pr,by rw[<-h1.2];exact pL' 2 pr.ne_zero,by rw[<-h1.2,<-_root_.pow_succ'];exact lt_pow_succ_log_self (by omega) p⟩);refine T ?_ (mB W1 H1 (by have:(⌈P⌉₊:R)<2*↑(2^k):=(by exact_mod_cast (lt_pow_succ_log_self (by omega) ⌈P⌉₊).trans_le ((Nat.pow_le_pow_right (by omega) (by have:=(ic hk).1;omega:k0+1<=k+1)).trans_eq (pow_succ' 2 k)));push_cast;linarith only[lc P,this,(T (by nlinarith only[w0]:2*W<=W^2) (pR W1 (by omega:2<=200)):2*W<=P)]) (T (T (K ((Nat.pow_le_pow_right (by omega) (ic hk).2).trans (pL' 2 fQ))) (fl Qp.le)) (dl Hp.le Wp (pw W1))) ql qh hc ha lH (λp hp=>(q' p hp).2) ht);rw[Z λp hp=>show g p=∑m∈J (2^k),G m p (M m+1) from sum_subset (Icc_subset_Icc_right (div_le_div_left (q' p hp).2.1 (by positivity))) λm hm hn=>by have:=(dl' (q' p hp).1.pos).1 (by simp only[J,V,mem_Icc] at *;omega:3*X/p < m);unfold G;rw[hw0 (m*p) (by rw[mI];omega)];simp,sc];refine T (nS _ _) (sl λm _=>?_);by_cases hS:inSj P Q Y 1 m;swap;simp[G,hS];rw[show ∑p∈S0 k,G m p (M m+1)=((v m:C)/↑(M m+1))*∑p∈S0 k,(v p:C)*E (u*↑(m*p))*w (m*p) by rw[i];exact Z λp _=>by unfold G;rw[if_pos hS];ring,nM];exact b2 (by rw[nD,cN];exact (dE (o (succ_pos _))).2 (T (v1 m) (n1 (succ_pos _)))) (n0 _) lr);have tr:=nA ((∑x∈O X,t x*D x)-U) U;rw[sub_add_cancel] at tr;unfold aS s;rw[<-i,Z λx _=>(es u x (λj=>f (x+j))).symm,<-ma,one_div_mul_one_div,one_div_mul_eq_div,mC (X:R),dL (mp Hp Xp),show ∑x∈O X,‖D x‖=‖∑x∈O X,t x*D x‖ by rw[Z λx _=>show t x*D x=((‖D x‖:R):C) by unfold t;split_ifs with h;simp[h];rw[star_def,div_mul_eq_mul_div,mC,mul_conj,normSq_eq_norm_sq,sq,Complex.ofReal_mul,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h).ne')],<-ofReal_sum,nR,rn (s0 λ_ _=>n0 _)]];linarith only[tr,md,mb,(tL (dQ _ _) (A (l (show 1/P<=L*√L/√W from dv (by positivity) (by unfold L;nlinarith only[lH,sL (T (by norm_num:(1:R)<=200) lH),sqrt_one]) (sP.2 Wp) (T ((sqrt_le_left Wp.le).2 (by nlinarith only[w0])) (pw W1))) (by positivity)) (by unfold z;ring)):12*↑H*X/P<=12*z),show 112*L*√L/√W*(↑H*X)=112*z by unfold z;ring]
lemma sO {q b m h:ℕ} [NeZero q] (hq:1<=q) (hc:Coprime b q) (hb:b<q) (f:ℕ->C):‖∑t∈(Ioc m (m+h)).filter (·%q=b),f t‖<=1/↑q.totient*∑c:DC q,‖∑j∈V h,f (m+j)*star (c (m+j))‖:=by let S:=Ioc m (m+h);let u:=q.totient;have id:(u:C)*(∑t∈S.filter (·%q=b),f t)=∑c:DC q,star (c ((b:ZMod q)⁻¹))*∑t∈S,f t*star (c t):=(by rw[sF,i,Z λt _=>show (u:C)*(if t%q=b then f t else 0)=(∑c:DC q,star (c ((b:ZMod q)⁻¹))*star (c (t:ZMod q)))*f t by have h0:=cA star (sum_char_inv_mul_char_eq C ((uC b q).2 hc) (t:ZMod q));rw[star_sum,Z λc _=>star_mul' _ _] at h0;rw[h0];simp only[show t%q=b<->(b:ZMod q)=(t:ZMod q) by rw[ZMod.natCast_eq_natCast_iff',mod_eq_of_lt hb,eq_comm]];split_ifs <;> simp[u,mC]];simp_rw[sum_mul];rw[sc];exact Z λc _=>by rw[i];exact Z λt _=>by ring);have ni:=cA norm id;rw[nM,cN] at ni;rw[one_div,inv_mul_eq_div,le_div_iff₀' (o (totient_pos.2 hq)),ni];exact T (nS _ _) (sl λc _=>by rw[nM,norm_star,<-s1];exact A (mr (c.norm_le_one _) (n0 _)) (by simp[cast_add]))
lemma fIm {P Q Y:R} (hP:3<=P) (hQ:P<Q) {d t:ℕ} (hd:1<=d) (ht:1<=t) (hP':d<P):(v d:C)*fI P Q Y t=fI P Q Y (d*t):=by have e:inS P Q Y (d*t)<->inS P Q Y t:=⟨λhS j hj=>by obtain ⟨p,hp,pd,lo,hi⟩:=hS j hj;refine ⟨p,hp,(hp.dvd_mul.1 pd).resolve_left λh=>?_,lo,hi⟩;have Pg:P<=mrP P Q j:=(by rcases eq_or_lt_of_le (ic hj).1 with rfl|g;rw[mrP_one (by linarith)];linarith[mrP_strictMono hP hQ lr g,mrQ_one (by linarith:0<Q)]);linarith[K (ld hd h)],λhS j hj=>let ⟨p,hp,pr,lo,hi⟩:=hS j hj;⟨p,hp,dvd_mul_of_dvd_right pr d,lo,hi⟩⟩;unfold fI;by_cases h1:inS P Q Y t;rw[if_pos h1,if_pos (e.2 h1),vm (by omega) (by omega)];push_cast;rfl;rw[if_neg h1,if_neg (mt e.1 h1),mul_zero]
lemma Mj:∃Cm>0,∀W:R,∃Xm:ℕ,∀{X H q:ℕ} {a:ℤ} {u:R},Xm<=X->exp 5<=W->q<=W->1<=q->W^206<=H->4*W*↑H^2<=X->4000*log (log (H/W^5))<=log (W^200)->log (H/W^5)<=W->H/W^5<=exp √(log (X/(2*W)))->W^18000<=log (X/(2*W))->|u-↑a/q|<=2*W/(↑q*H)->aS (W^200) (H/W^5) (X/(2*W)) u X H<=Cm/W:=by
 classical
 obtain ⟨C0,Cp,Ma⟩:=EDP.M05b.mr_short_interval_liouville;refine ⟨√(2*C0)+18,by positivity,λW=>?_⟩;let Q0:=⌊W⌋₊+1;obtain ⟨Xm,hXm,MR⟩:=Ma Q0 (by omega);refine ⟨Xm*Q0,λ{X H q a u} hX hW qW q1 hH xH lp q' y0 hY ap=>?_⟩;let Q:=H/W^5;let Y:=X/(2*W);let f:=fI (W^200) Q Y;let c:R:=↑a/q;have w0:=T e5 hW;have ⟨Wp,W1⟩:=p0 w0;have Pe:=ek hW;have PQ:=wP w0 hH;have Hp:=lt (pP Wp 206) hH;have H1:=T (p1 W1) hH;have Xp:(0:R)<X:=(by nlinarith only[xH,Wp,pP Hp 2]);have qp:=o q1;have qQ:q<=Q0:=(lF qW).trans (le_succ _);have Y2:(2:R)<=Y:=(by unfold Y;rw[lD (mp Zp Wp)];nlinarith only[xH,H1,w0,p1 (n:=2) H1]);have Q1:(1:R)<=Q:=T (T (one_le_exp F) Pe) PQ.le;have lq0:=l0 Q1;let h0:=⌊H/(q*W^3)⌋₊;let h:=q*h0;have hl:(h:R)<=H/W^3:=A (by unfold h;push_cast;exact l (fl (by positivity)) qp.le) (by field_simp[qp.ne',Wp.ne']);have hQ:Q<=h0:=(by nlinarith only[lf (H/(q*W^3)),T (show W*Q=H/W^4 by unfold Q;field_simp[Wp.ne']).le (dl Hp.le (mp qp (pP Wp 3)) (A (mr qW (pN Wp.le 3)) (by ring))),Q1,w0]);have h1:1<=h:=T (n' (T Q1 hQ)) (mL h0 q1);have hp:=o h1;let D x:C:=∑r∈V h,f (x+r)*E (c*r);let G l0 r q0 r0:C:=∑n∈(Ioc l0 r).filter (·%q0=r0),f n;let g x:R:=1/↑h*‖D x‖;have hA:(log Q)^(2/9:R)/(W^200)^(7/90:R)<=1/W^4:=A (dv Wp.le (T (rpow_le_rpow lq0 q' (by norm_num)) (A (rE W1 (by norm_num)) (rpow_one W))) (pP Wp 5) (tL (rN W 5).symm (A (rE W1 (by norm_num:(5:R)<=200*(7/90))) (by rw[<-rN,<-rpow_mul Wp.le];norm_num)))) (by field_simp[Wp.ne'])
 have hS:s X g<=(√(2*C0)+2)/W:=by
  refine T (l (sl λx _=>l (by unfold D;rw[<-es c x (λr=>f (x+r)),s1 x h (λn=>f n*E (c*n)),show ∑n∈Ioc x (x+h),f n*E (c*n)=∑b∈range q,E (c*b)*G x (x+h) q b by rw[<-fw (g:=(·%q)) (t:=range q) λn _=>mR.2 (mod_lt _ q1)];refine Z λb _=>?_;unfold G;rw[i];refine Z λn hn=>?_;have hc:(n:R)=↑q*↑(n/q)+b:=(by exact_mod_cast (by rw[<-(I hn).2,dM]:n=q*(n/q)+b));rw[show c*n=c*b+((a*↑(n/q):ℤ):R) by unfold c;rw[Int.cast_mul,Int.cast_natCast];field_simp[qp.ne'];linear_combination (a:R)*hc,ea,ei,mO,mC]];exact A (nS _ _) (Z λb _=>by rw[nM,en,oM]):‖D x‖<=∑b∈range q,‖G x (x+h) q b‖) (B h)) (B X)) ?_;simp_rw[i (range q)];rw[sc,i];refine T (A (sI (√(2*C0)/W^2+2*(1/W^3)) λb hb=>?_) (by rw[cR])) (T (A (mr qW (by positivity)) (show W*(√(2*C0)/W^2+2*(1/W^3))=√(2*C0)/W+2/W^2 by field_simp[Wp.ne'])) (by rw[add_div];exact aL lr (dl F Wp (pw W1))))
  let d:=Nat.gcd b q;let t:=q/d;let r:=b/d;have db:=Nat.gcd_dvd_left b q;have dq:=Nat.gcd_dvd_right b q;have d1:=gcd_pos_of_pos_right b q1;have de:=ld q1 dq;have t1:=Nat.div_pos de d1;have eq:=mc dq;have eb:=mc db;have:NeZero t:=⟨ne_of_gt t1⟩;have dW:(d:R)<=W:=T (K de) qW;let U:=X/d;let L:=t*h0;have hL':d*L=h:=(by unfold L h;rw[<-Nat.mul_assoc,eq]);have kL:L<=h:=hL' ▸ mL L d1;have Xg:Xm<=U:=(lD' d1).2 (T (Nat.mul_le_mul_left Xm (de.trans qQ)) hX);have Up:=lt (by omega:0<1000) (hXm.trans Xg);have XY:Y<=U:=(by unfold Y U;rw[dL (mp Zp Wp)];have:=(cast_lt (α:=R)).2 (la (a:=X) d1);push_cast at this;nlinarith only[this,dW,o Up,n1 Up]);have Q':Q<=L:=T hQ (K (mL h0 t1));have k1:=n' (T Q1 Q');let P:=t.totient;let J m:R:=1/↑L*(1/↑P*∑c:DC t,‖∑j∈V L,f (m+j)*star (c (m+j))‖);have J0 m:0<=J m:=N (B L) (N (B P) (s0 λ_ _=>n0 _))
  have xr x:1/↑h*‖G x (x+h) q b‖<=J (x/d):=by
   let m:=x/d;have M1:(x+h)/d=m+L:=(by rw[<-hL',mC d L,add_mul_div_right _ _ d1]);have se:(v d:C)*G m (m+L) t r=G x (x+h) q b:=by
    unfold G;rw[i];refine sum_bij (λj _=>d*j) (λj hj=>?_) (λ_ _ _ _ e=>nE d1 e) (λn hn=>?_) (λj hj=>fIm (by linarith only[Pe,e1 1000]) PQ d1 (succ_le_of_lt (zero_lt_of_lt (io (I hj).1).1)) (dW.trans_lt (lt_self_pow₀ (by linarith only[w0]) (by omega))))
    . have hj':=I hj;have hI:=io hj'.1;exact fi (mI.2 ⟨by unfold m at hI;nlinarith only[la (a:=x) d1,hI.1,d1],(Nat.mul_le_mul_left d hI.2).trans (by rw[<-M1];exact mdl (x+h) d)⟩) (by rw[<-eq,mul_mod_mul_left,hj'.2,eb])
    . have hn':=I hn;have hI:=io hn'.1;have hd:d∣n:=(by rw[<-dM n q,hn'.2];exact dvd_add (dq.trans (dvd_mul_right q _)) db);exact ⟨n/d,fi (mI.2 ⟨nT (by rw[mc hd];have:=mdl x d;unfold m;omega),M1 ▸ dr hI.2⟩) (nE d1 (by rw[<-mul_mod_mul_left,eq,mc hd,hn'.2,eb])),mc hd⟩
   have bj:=cA norm se;rw[nM,lva d1.ne'] at bj;simp at bj;rw[<-bj];exact T (l (sO t1 (coprime_div_gcd_div_gcd d1) (nT (by rw[eb,eq];exact mR.1 hb)) f) (B h)) (mr (oD (o k1) (K kL)) (N (B _) (s0 λ_ _=>n0 _)))
  have cc:((univ:Finset (DC t)).card:R)=P:=(by rw[card_univ,<-card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity C t]);have tp:=o (totient_pos.2 t1);have J1 m:J m<=1:=A (l (ag tp cc λc _=>A (nL λj _=>nm (f1 _ _ _ _) (ns (c.norm_le_one _))) (c1 L)) (B L)) (c0 (o k1).ne');have hf:s X (λx=>J (x/d))<=2*(↑d/X)+↑d/X*∑m∈O U,J m:=A (l (T (by rw[<-fw (g:=(·/d)) (t:=Icc U (2*U+1)) (λx hx=>by have hI:=io hx;exact mi (dr hI.1.le) (Nat.lt_succ_iff.1 ((dl' d1).2 (by have:=la (a:=X) d1;unfold U;nlinarith only[this,hI.2])))),i];refine sl λm _=>?_;rw[Z λx hx=>by rw[(I hx).2],sC];exact mr (K ((cL (λx hx=>mem_Ico.2 ⟨(I hx).2 ▸ mdl x d,by have:=la (a:=x) d1;rw[(I hx).2] at this;linarith⟩:(O X).filter (·/d=m)⊆Ico (d*m) (d*(m+1)))).trans_eq (by rw[cU,mul_add,mO,Nat.add_sub_cancel_left]))) (J0 m):∑x∈O X,J (x/d)<=d*∑m∈Icc U (2*U+1),J m) (l (by rw[show Icc U (2*U+1)=insert U (insert (2*U+1) (O U)) by ext;simp;omega,sum_insert (by simp;omega),sum_insert (by simp)];linarith only[J1 U,J1 (2*U+1)]:∑m∈Icc U (2*U+1),J m<=2+∑m∈O U,J m) (nn d))) (B X)) (by ring);have ha:s U J<=√(2*C0)/W^2:=(by rw[show s U J=1/↑P*∑c:DC t,s U λm=>1/↑L*‖∑j∈V L,f (m+j)*star (c (m+j))‖ by unfold s J;simp_rw[<-i];rw[sc];ring];refine ag tp cc λc _=>?_;let e m:R:=1/↑L*‖∑j∈V L,f (m+j)*star (c (m+j))‖;have mg:s U (λm=>(e m)^2)<=2*C0/W^4:=(by have s2:2*√X<=Y:=(by have:4*W<=√X:=(lS (N F Wp.le) Xp.le).2 (by have:4*W<=H^2:=(by nlinarith only[w0,T (pw (n:=206) W1) hH]);nlinarith only[xH,Wp,this]);unfold Y;rw[lD (mp Zp Wp)];nlinarith only[this,mul_self_sqrt Xp.le,sqrt_nonneg (X:R)]);have hs:(L:R)<=√U:=T (T (K kL) (T hl (dS Hp.le (p1 W1)))) (T ((lS Hp.le (by positivity)).2 ((lD (mp Zp Wp)).2 (by nlinarith only[xH,Wp,qN (H:R)]))) (sL XY));have hU:W^18000<=log (U:R):=T hY (lL (by linarith only[Y2]) XY);have hL:(log (U:R))^(-(1/4500:R))<=1/W^4:=(by rw[rpow_neg (lt (pP Wp 18000) hU).le,one_div (W^4)];exact inv_anti₀ (pP Wp 4) (tL (by rw[<-rN W 18000,<-rpow_mul Wp.le,<-rN W 4];congr 1;norm_num) (rpow_le_rpow (pN Wp.le 18000) hU (by norm_num))));have hm:=MR Xg (T (l (sL (K (Nat.div_le_self X d))) (F (n:=2))) s2) XY Pe PQ lp y0 Q' hs t1 ((Nat.div_le_self q d).trans qQ) c;refine T (le_of_eq ?_) (A (T hm (l (aL hA hL) Cp.le)) (by ring));dsimp only[s];congr 1;exact Z λm _=>by dsimp only[e,f];rw[nM,nD,norm_one,nR,rn (nn L)];refine cA (λz:C=>(1/↑L*‖z‖)^2) (Z λj _=>?_);dsimp only[fI];split_ifs <;> simp);exact A (le_sqrt_of_sq_le (T (by have h0:=sQ (s:=O U) (f:=e);rw[c2] at h0;unfold s;rw[mul_pow,one_div_pow];exact A (l h0 (d0 z1 (qN _))) (by field_simp[(o Up).ne']):(s U e)^2<=s U λm=>(e m)^2) mg)) (by rw[sqrt_div (by linarith only[Cp]),show W^4=(W^2)^2 by ring,sqrt_sq (qN W)]));refine T (l (sl λx _=>xr x) (B X)) ?_;linarith only[hf,mr ((di Xp (o Up)).2 (A (by exact_mod_cast mdl X d:(d:R)*U<=X) (oM _).symm)) (s0 (s:=O U) λm _=>J0 m),ha,(di Xp (pP Wp 3)).2 (by nlinarith only[dW,xH,Wp,T (pR W1 (by omega:3<=206)) hH,pw (n:=2) H1,pN Wp.le 3]:d*W^3<=1*X)]
 let M:=H/h;have hM:(M:R)*h<=H:=(by exact_mod_cast dml H h);have pt x:1/↑H*‖∑j∈V H,f (x+j)*E (u*j)‖<=↑h/H*∑k∈range M,g (x+k*h)+15/W:=(by rw[sB];have bk k:‖∑r∈V h,f (x+(k*h+r))*E (u*↑(k*h+r))‖<=h*g (x+k*h)+h*(14/W^2):=(by simp_rw[<-add_assoc];rw[es,show h*g (x+k*h)=‖D (x+k*h)‖ by unfold g;rw[<-ma,mul_one_div_cancel hp.ne',oM],show ∑r∈V h,f (x+k*h+r)*E (u*r)=D (x+k*h)+∑r∈V h,f (x+k*h+r)*E (c*r)*(E ((u-c)*r)-1) by unfold D;rw[<-sA];exact Z λr _=>by rw[show u*r=c*r+(u-c)*r by ring,ea];ring];refine T (nA _ _) (aL lr (A (nl λr hr=>?_) (by rw[c1])));rw[nM];exact b2 (fe _ _ _ _ _) (n0 _) (T (el _) (A (l (by rw[aM,aN (nn r)];exact A (mm (T ap (dl (N F Wp.le) Hp (by nlinarith only[n1 q1,Hp]))) (T (K (ic hr).2) hl) (nn r) (d0 (N F Wp.le) Hp.le)) (by field_simp[Hp.ne',Wp.ne']):|(u-c)*r|<=2/W^2) (F (n:=7))) (by ring))));refine T (l (T (nA _ _) (aL (T (nS _ _) (sl λk _=>bk k)) (T (nL λ_ _=>fe _ _ _ _ _) (tL (by rw[card_Ioc]) (K (by have:=la (a:=H) h1;unfold M;omega:H-M*h<=h)))))) (B H)) ?_;let S:=∑k∈range M,g (x+k*h);rw[sA,sC,cR,<-i,show 1/↑H*(h*S+M*(h*(14/W^2))+h)=↑h/H*S+↑M*h/H*(14/W^2)+↑h/H by ring];unfold S;linarith only[A (mr ((dE Hp).2 hM) (d0 (F (n:=14)) (qN W))) (oM _),((dL Hp).2 (A hl (by ring)):↑h/H<=1/W^3),dl (F (n:=14)) Wp (pw (n:=2) W1),dl z1 Wp (pw (n:=3) W1),show 14/W+1/W=15/W by ring]);have hv:aS (W^200) (H/W^5) (X/(2*W)) u X H<=s X g+↑H/X+15/W:=(by unfold aS;refine T (l (sl λx _=>pt x) (B X)) ?_;rw[sA,mul_add,sC,c2,<-ma,c0 Xp.ne',oM];simp_rw[<-i];rw[sc,mul_left_comm,i];have sh k (hk:k∈range M):s X (λx=>g (x+k*h))<=s X g+↑H/X:=(by have sk:=T (Nat.mul_le_mul_right h (mR.1 hk).le) (dml H h);unfold s;rw[<-sum_image (g:=(·+k*h)) (λ_ _ _ _=>add_right_cancel),image_add_right_Ioc];exact A (l (T (ss (λy hy=>by simp only[O,mem_union,mI] at hy ⊢;omega:Ioc (X+k*h) (2*X+k*h)⊆O X∪Ioc (2*X) (2*X+k*h)) λy _ _=>N (B h) (n0 _)) (by rw[sum_union (disjoint_left.2 λy a b=>by have:=io a;have:=io b;omega)];exact aL lr (T (A (sI 1 λy _=>A (l (A (nL λ_ _=>fe _ _ _ _ _) (c1 h)) (B h)) (c0 hp.ne')) (by rw[mO,card_Ioc])) (K (by omega:2*X+k*h-2*X<=H))):_<=∑y∈O X,g y+H)) (B X)) (by ring));have h1:=l (A (sI _ sh) (by rw[cR])) (d0 (nn h) Hp.le);rw[show ↑h/H*(M*(s X g+↑H/X))=↑M*h/H*(s X g+↑H/X) by ring] at h1;linarith only[h1,A (mr ((dE Hp).2 hM) (a0 (N (B X) (s0 λ_ _=>N (B h) (n0 _)):0<=s X g) (d0 Hp.le Xp.le))) (oM _)]);rw[add_div] at hS ⊢;linarith only[hv,hS,(di Xp Wp).2 (by nlinarith only[xH,H1,Wp,Hp]:H*W<=1*X),show (2:R)/W+1/W+15/W=18/W by ring]
lemma iE {X H:ℕ} {P Q Y:R} (h9:9<=log (X:R)) (hH:1<=H) (hP:exp 10<=P) (PQ:P<Q) (h2:2*log P<=log Q) (q0:Q<=exp √(log Y)) (Yp:0<Y) (YX:Y<=X):s X (λx=>1/↑H*∑j∈V H,eI P Q Y (x+j))<=8*exp 60*(log P/log Q):=by
 classical
 have Xp:=Yp.trans_le YX;have Hp:=o hH;have P0:10<=P:=(by linarith[e1 10]);have P3:3<=P:=(by linarith);have P2:2<=P:=(by linarith);have Pp:0<P:=(by linarith);have lP:=log_pos (by linarith:(1:R)<P);have lQ:=lP.trans (log_lt_log Pp PQ);have J0:=mrJ_spec (T (eL.2 (by norm_num)) (T hP PQ.le)) q0;let J:=mrJ Q Y;let a:=mrP P Q;let b:=mrQ Q;have s3:3*√(log X)<=log X:=(by nlinarith[(lS F (by linarith)).2 (by linarith:(3:R)^2<=log (X:R)),sq_sqrt (show 0<=log (X:R) by linarith)]);unfold s;rw[<-i,sc,mul_left_comm,i];refine ag Hp (c1 H) λj _=>?_;let S:=Ioc (X+j) ((X+j)+X);let g t:=S.filter λn=>∀p∈Icc ⌈a t⌉₊ ⌊b t⌋₊,Nat.Prime p->¬p∣n;rw[show ∑x∈O X,eI P Q Y (x+j)=((S.filter (¬inS P Q Y ·)).card:R) by rw[card_eq_sum_ones,cast_sum,sF,show S=Ioc (X+j) (2*X+j) by unfold S;congr 1;omega,<-image_add_right_Ioc,sum_image λ_ _ _ _=>add_right_cancel];exact Z λ_ _=>by unfold eI;split_ifs <;> simp];have Bi t (hi:t∈V J):((g t).card:R)<=(4*exp 60*X*(log P/log Q))*(1/↑t^2):=(by let p:=a t;let q:=b t;have i1:=(ic hi).1;have pp:0<p:=ep _;have qp:0<q:=ep _;have pg:exp 10<=p:=(by rcases eq_or_lt_of_le i1 with rfl|g;unfold p a;rw[mrP_one Pp];exact hP;have h:=mrP_strictMono P3 PQ lr g;rw[mrQ_one (Pp.trans PQ)] at h;linarith);have lp:=lE pg;have lq:=T lp (lL pp (mrP_lt_mrQ i1 P2 PQ).le);have q':=lt Zp lq;have rt:=log_mrP_div_log_mrQ (P₁:=P) (Q₁:=Q) i1 (by linarith);have c2:2<=⌈p⌉₊:=(by exact_mod_cast T (by linarith[e1 10]:(2:R)<=exp 10) (T pg (lc _)));have cf:⌈p⌉₊<=⌊q⌋₊:=(by have h2:2*log p<=log q:=(by have:log p/log q<=1/2:=tL rt (b2 ((dE (pP (o i1) 2)).2 (p1 (n1 i1))) (d0 lP.le lQ.le) ((di lQ Zp).2 (by linarith)));rw[dL q'] at this;linarith);have:p^2<=q:=(by have:=eL.2 h2;rwa[two_mul,exp_add,eG pp,eG qp,<-sq] at this);exact lF (by nlinarith[ceil_lt_add_one pp.le,e1 10]));have Qc:⌊q⌋₊^3<=X:=(by have qJ:q<=b J:=(by rcases eq_or_lt_of_le (ic hi).2 with rfl|g;exact lr;exact ((mrP_strictMono P3 PQ i1 g).trans (mrP_lt_mrQ J0.1 P2 PQ)).le);exact_mod_cast T (A (pL (nn _) (T (fl qp.le) (T qJ (T J0.2.1 (eL.2 (sL (lL Yp YX)))))) 3) (by rw[<-eM];push_cast;rfl)) (A (eL.2 s3) (eG Xp)));have lh:log (⌈p⌉₊:R)<=2*log p:=(by have h:=lL (o (by omega)) (by linarith[ceil_lt_add_one pp.le,e1 10]:(⌈p⌉₊:R)<=2*p);rw[log_mul Zp.ne' pp.ne'] at h;linarith[log_two_lt_d9]);have ll:(1/2:R)*log q<=log (⌊q⌋₊:R):=(by have h:=lL (dp qp Zp) (by linarith[lf q,e1 10,(mrP_lt_mrQ i1 P2 PQ).le]:q/2<=⌊q⌋₊);rw[log_div qp.ne' Zp.ne'] at h;linarith[log_two_lt_d9]);exact A (T (A (EDP.M02b.sieve_rough_Ioc_le (X:=X+j) (Y:=X) c2 cf Qc) (mA' _ _ _)) (l (dv (by linarith) lh (by linarith) ll) (N (ep 60).le (nn X)))) (by rw[mul_div_mul_comm,rt];ring));exact A (l (T (T (by exact_mod_cast (cL (λn hn=>by have ns:=(I hn).2;unfold inS at ns;push Not at ns;obtain ⟨t,hi,ho⟩:=ns;exact mem_biUnion.2 ⟨t,hi,fi (I hn).1 λp hp p' hd=>by have hI:=ic hp;linarith[ho p p' hd (T (lc _) (K hI.1)),T (K hI.2) (fl (ep _).le)]⟩:S.filter _⊆(V J).biUnion g)).trans card_biUnion_le) (sl Bi)) (tL (i ..).symm (l (T (ss (λk hk=>by have:=ic hk;simp;omega:V J⊆insert 1 (Ioc 1 J)) λ_ _ _=>d0 z1 (qN _)) (by rw[sum_insert (by simp)];have:=sSq (a:=1) (b:=J) lr;norm_num at this ⊢;linarith):∑t∈V J,(1:R)/↑t^2<=2) (by positivity)))) (B X)) (by field_simp[Xp.ne'];ring)
end H
open H in
theorem liouville_mrt_exp_sum :
    ∀ ε > 0, ∃ H₀ : ℕ, 10 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ α : ℝ,
      (1 / (X : ℝ)) * ∑ n ∈ Finset.Ioc X (2 * X),
        ‖(1 / (H : ℝ)) * ∑ j ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + j) : ℂ) * EDP.M03a.eChar (α * (j : ℝ))‖ ≤ ε := by
 classical
 obtain ⟨c,cp,Ma⟩:=Mj;intro e he;let k:=10^7*(exp 60+c+1)/e;have E0:=ep 60;have kp:0<k:=(by positivity);refine ⟨max 10 ⌈exp (max (exp 100) (k^2))⌉₊,lM _ _,λH hH=>?_⟩;have He:=T (lc _) (K (T (rM _ _) hH));have Hp:=lt (ep _) He;have H1:=n' (T (one_le_exp (T (ep 100).le (lM _ _))) He);let L:=log (H:R);let r:=√L;let W:=L^20;let Q:=H/W^5;have lH:=lE He;have le:=T (lM _ _) lH;have lp:0<L:=lt (ep 100) le;have l1:1<=L:=T (one_le_exp F) le;have w5:=T (T (eL.2 (by norm_num:(5:R)<=100)) le) (pw (n:=20) l1);have w0:=T e5 w5;have ⟨Wp,W1⟩:=p0 w0;have G {x:R} (h0:0<=x) (hc:x<=10^6*(exp 60+c+1)):x/r<=e/4:=T (dl h0 kp ((lS kp.le lp.le).2 (T (rM _ _) lH))) (by unfold k;rw[div_div_eq_mul_div,di (by positivity) Zp];nlinarith only[hc,he,E0,cp]);have l2:log L<=2*r:=(by have:=log_le_sub_one_of_pos (sP.2 lp);rw[log_sqrt lp.le] at this;linarith only[this]);have r0:(32000:R)<=r:=(lS F lp.le).2 (T (T (by norm_num:(32000:R)^2<=2^30) (eN 30)) (T (eL.2 (by norm_num:(30:R)<=100)) le));have s':=mul_self_sqrt lp.le;have H2:W^206<=H:=(by have:=eL.2 (show log (W^206)<=L by unfold W;rw[lP,lP];push_cast;nlinarith only[l2,r0,s',sP.2 lp]);rwa[eG (pP Wp 206),eG Hp] at this);have l':log (W^200)=4000*log L:=(by unfold W;rw[lP,lP];push_cast;ring);have ll:(1/2:R)*L<=log Q:=(by unfold Q W;rw[log_div Hp.ne' (pP Wp 5).ne',lP,lP];push_cast;nlinarith only[l2,r0,s',sP.2 lp]);have lh:log Q<=L:=lL (dp Hp (pP Wp 5)) (dS Hp.le (p1 W1));obtain ⟨Xm,hM⟩:=Ma W;refine ⟨max Xm ⌈max (4*W*↑H^2) (2*W*exp (W^18000))⌉₊,λX hX u=>?_⟩;have Xc:=T (lc _) (K (T (rM _ _) hX));have Xp:(0:R)<X:=lt (by positivity) (T (lM _ _) Xc);let Y:=X/(2*W);have Yp:0<Y:=dp Xp (mp Zp Wp);have YX:Y<=X:=dS Xp.le (by linarith only[w0]);have hY:W^18000<=log Y:=lE (by unfold Y;rw[lD (mp Zp Wp)];linarith only[T (rM _ _) Xc]);have Q0:Q<=exp √(log Y):=T (A (dS Hp.le (p1 W1)) (eG Hp).symm) (eL.2 ((lS lp.le (T (pN Wp.le 18000) hY)).2 (T (A (pR l1 (by omega:2<=20*18000)) (by unfold W;rw[pow_mul])) hY)));have S0:s X (λn=>1/↑H*∑j∈V H,eI (W^200) Q Y (n+j))<=e/4:=T (T (iE (T (T (by norm_num) w0) (T (pw W1) (T hY (lL Yp YX)))) H1 (T (eL.2 (by norm_num)) (ek w5)) (wP w0 H2) (by nlinarith only[l',l2,r0,s',ll]) Q0 Yp YX) (l (by rw[l'];exact A (dv (by positivity) (l l2 F) (by linarith only[lp]) ll) (by rw[div_eq_div_iff (by linarith only[lp]) (sP.2 lp).ne'];linear_combination 8000*s'):log (W^200)/log Q<=16000/r) (N F E0.le))) (tL (mA' _ _ _).symm (G (N (N F E0.le) F) (by linarith only[E0,cp])));let D:=⌊H/W⌋₊;have Dp:0<D:=lF (by rw[cast_one,one_le_div Wp];exact T (pw W1) H2);obtain ⟨q',hr,qD⟩:=exists_rat_abs_sub_le_and_den_le u Dp;let q:=q'.den;have q1:1<=q:=q'.pos;have hd:|u-↑q'.num/q|<=1/(↑q*D):=(by rw[Rat.cast_def] at hr;exact T hr (oD (mp (o q1) (o Dp)) (by nlinarith only[o q1]:(q:R)*D<=(↑D+1)*q)));have mn:aS (W^200) Q Y u X H<=e/4:=by
  by_cases mj:(q:R)<=W
  . exact T (T (hM (T (lM _ _) hX) w5 mj q1 H2 (T (lM _ _) Xc) (by rw[l'];exact l (lL (by linarith only[ll,lp]) lh) F) (T lh (pw l1)) Q0 hY (by have Qg:H/(2*W)<=D:=(by have:(2:R)<=H/W:=(lD Wp).2 (T (by nlinarith only[w0]:2*W<=W^2) (T (pR W1 (by omega:2<=206)) H2));linarith only[this,lf (H/W),show H/(2*W)=H/W/2 by ring]);exact A (T hd (oD (mp (o q1) (dp Hp (mp Zp Wp))) (l Qg (nn q)))) (by field_simp[Hp.ne',Wp.ne',(o q1).ne'];rfl))) (dl cp.le (sP.2 lp) (T (by nlinarith only[s',l1,sP.2 lp]:r<=L) (pw l1)))) (G cp.le (by linarith only[E0,cp]))
  . push Not at mj;exact T (T (mA (X:=X) (Y:=Y) w5 H2 (by nlinarith only[T (lM _ _) Xc,n1 H1,w0]) Q0 mj (T (K qD) (fl (d0 Hp.le Wp.le))) q'.reduced (by rw[sq];exact T hd (oD (mp (o q1) (o q1)) (l (K qD) (nn q)))) (by nlinarith only[r0,s'])) (by rw[show √W=L^10 by unfold W;rw[show L^20=(L^10)^2 by ring,sqrt_sq (pN lp.le 10)],di (pP lp 10) (sP.2 lp),ma (112*L),s',ma,<-sq];linarith only[pR l1 (by omega:2<=10)]:112*L*√L/√W<=112/r)) (G F (by linarith only[E0,cp]))
 refine T (T ?_ (aL mn S0)) (by linarith only[he]);unfold aS s;rw[<-mul_add,<-sA];refine l (sl λn _=>?_) (B X);rw[nM,nD,norm_one,nR,rn (nn H),show ∑j∈V H,(v (n+j):C)*E (u*j)=∑j∈V H,fI (W^200) Q Y (n+j)*E (u*j)+∑j∈V H,((v (n+j):C)-fI (W^200) Q Y (n+j))*E (u*j) by rw[<-sA];exact Z λ_ _=>by ring,<-mul_add];refine l (T (nA _ _) (aL lr (T (nS _ _) (sl λj _=>?_)))) (B H);unfold fI eI;split_ifs;simp;rw[sub_zero,nM,en,mO];exact v1 _
end
end EDP.M05c
end
section
open Finset Real
open EDP.M02a (sum_inv_Icc_ge_log sum_inv_Ioc_le_log sum_inv_Icc_le_log primesUpTo mem_primesUpTo mertens_first_abs_le mertens_second_Ioc mertens_second_le prime_count_Ioc_le sum_prime_Ioc_four_ge sum_prime_tail_rpow_le pretDistSq one_sub_re_mul_star_nonneg pretDistSq_nonneg pretDistSq_symm norm_neg_log_one_sub_sub_le summable_prime_inv_sq tsum_prime_inv_sq_le euler_product_log_norm_approx euler_product_pretDist_approx)
open EDP.M03a (eChar norm_eChar eChar_add eChar_int eChar_neg powVec JCount J pow_sum_le_card_mul_sum_pow JCount_le_zero JCount_affine_eq vinogradov_mvt_delta_one)
open Nat (mod_lt add_mod div_add_mod div_mul_le_self lt_mul_div_succ cast_mul cast_add cast_ne_zero mod_mod le_div_iff_mul_le ModEq)
open Complex (ofReal_sum ofReal_pow star_def mul_conj' ofReal_injective norm_real)
namespace EDP.M06
noncomputable section
abbrev R:=ℝ
abbrev C:=ℂ
abbrev F:=Finset
abbrev lv:=ArithmeticFunction.liouville
abbrev lA:=@ArithmeticFunction.liouville_apply
abbrev N:=range
abbrev nl:=negMulLog
abbrev eC:=eChar
abbrev X (H:ℕ):=Fin H->Bool
abbrev U (H:ℕ):=(univ:F (X H))
abbrev lr (n:ℕ):R:=(lv n:R)
abbrev lc (n:ℕ):C:=(lv n:C)
abbrev O (n:ℕ):R:=log (n:R)
abbrev I (H:ℕ):R:=(H:R)/O H
abbrev Ok (a H:ℕ)(e:R):=1<=a/\0<e/\e<=1/\(10^10*(a:R)/e)^2<=H
abbrev sS:=@sum_sub_distrib
abbrev sA:=@sum_add_distrib
abbrev mS:=@mul_sum
abbrev Sm:=@sum_mul
abbrev sC:=@sum_const
abbrev nM:=@nsmul_eq_mul
abbrev cR:=@card_range
abbrev sP:=@sum_product
abbrev sM:=@sum_comm
abbrev lT:=log_two_lt_d9
abbrev sl:=@sum_le_sum
abbrev sN:=@sum_nonneg
abbrev ss:=@sum_le_sum_of_subset_of_nonneg
abbrev od:=@one_div_le_one_div_of_le
abbrev dn:=@div_nonneg
abbrev sn:=@sq_nonneg
abbrev el:=@eq_or_lt_of_le
abbrev me:=@Nat.mod_eq_of_lt
abbrev oM:=@one_mul
abbrev Mo:=@mul_one
abbrev mC:=@mul_comm
abbrev mA:=@mul_assoc
abbrev mD:=@mul_sub
abbrev s0:=@sqrt_nonneg
abbrev ms:=@mul_self_sqrt
abbrev sF:=@sum_filter
abbrev cN:=@Complex.norm_natCast
abbrev l0:=@le_of_mul_le_mul_left
abbrev aM:=@abs_mul
abbrev aD:=@abs_div
abbrev sz:=@sum_eq_zero_iff_of_nonneg
abbrev m0:=@mul_div_assoc
abbrev cL:=@Nat.le_ceil
abbrev zL:=@Nat.zero_le
abbrev ds:=@Nat.div_le_self
abbrev mL:=@Nat.le_mul_of_pos_right
abbrev dS:=@div_self
abbrev sD:=@sum_div
section
variable {A B:Type*}[AddCommMonoid B]{s t:F A}{p:A->Prop}[DecidablePred p]{f g:A->R}{a b c:R}{m n k:ℕ}{x:A}{P:Prop}
lemma D (h:P:=by positivity):P:=h
lemma Q (h:P:=by omega):P:=h
lemma K (h:P:=by ring):P:=h
lemma nA (h:P:=by norm_num):P:=h
lemma G (h:P:=by linarith):P:=h
lemma Y (h:P:=by field_simp;try ring):P:=h
lemma i (h:a<=b)(hc:0<=c:=by positivity):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma mr (h:a<=b)(hc:0<=c:=by positivity):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma dr (h:a<=b)(hc:0<=c:=by positivity):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma ll (h:a<=b)(ha:0<a:=by positivity):log a<=log b:=log_le_log ha h
lemma dl (hc:0<c:=by positivity):a/c<=b<->a<=b*c:=div_le_iff₀ hc
lemma ld (hc:0<c:=by positivity):a<=b/c<->a*c<=b:=le_div_iff₀ hc
lemma lM (ha:a≠0:=by positivity)(hb:b≠0:=by positivity):log (a*b)=log a+log b:=log_mul ha hb
lemma lD (ha:a≠0:=by positivity)(hb:b≠0:=by positivity):log (a/b)=log a-log b:=log_div ha hb
lemma ap (h:0<a:=by positivity):|a|=a:=abs_of_pos h
lemma ao (h:0<=a:=by positivity):|a|=a:=abs_of_nonneg h
lemma l1 (h:0<a:=by positivity):log a<=a-1:=log_le_sub_one_of_pos h
lemma md (hb:b≠0:=by positivity):b*(a/b)=a:=mul_div_cancel₀ a hb
abbrev Z {f g:A->B}(h:∀y∈s,f y=g y):=sum_congr rfl h
abbrev ab:=abs_sum_le_sum_abs f s
abbrev io (h:k∈Ioc m n):=mem_Ioc.1 h
lemma ip (h:k∈Ioc m n):1<=k:=Nat.zero_lt_of_lt (io h).1
abbrev fl (h:x∈s.filter p):=mem_filter.1 h
abbrev mR (h:k∈N n):=mem_range.1 h
abbrev rM (h:k<n):=mem_range.2 h
abbrev nn (n:ℕ):(0:R)<=n:=Nat.cast_nonneg n
lemma o (h:0<n:=by omega):(0:R)<n:=Nat.cast_pos.2 h
lemma E (h:m<=n:=by omega):(m:R)<=n:=Nat.cast_le.2 h
lemma m1 (h:1<=n:=by omega):(1:R)<=n:=Nat.one_le_cast.2 h
lemma pL (h:1<n:=by omega):0<O n:=log_pos (Nat.one_lt_cast.2 h)
lemma sm (h:∀y∈s,f y<=a):s.sum f<=s.card*a:=(sl h).trans_eq (by rw[sC,nM])
lemma sb (h:∀y∈s,|f y|<=a):|s.sum f|<=s.card*a:=ab.trans (sm h)
end
lemma e2 {a b:C}{x y:R}:(a*eC x)*(b*eC y)=(a*b)*eC (x+y):=by dsimp[eC];rw[eChar_add];ring
lemma z0 {q x:ℤ}(hq:0<q)(hx:|x|<q)(hd:q∣x):x=0:=by rcases hd with ⟨k,rfl⟩;by_contra h;have:=Int.one_le_abs (λe=>h (by simp[e]):k≠0);rw[aM,abs_of_pos hq] at hx;nlinarith
lemma l2:1/2<=log 2:=by have:=l1 (a:=1/2);rw[one_div,log_inv] at this;linarith
lemma G1 {H:ℕ}(h:10<=H):1<=O H:=(log_exp 1).symm.trans_le (ll (exp_one_lt_d9.le.trans ((nA:(2.7182818286:R)<=10).trans (E h))))
def V {A}(s:F A)(w:A->R):R:=∑a∈s,nl (w a)
lemma e0 {A}(s:F A)(w:A->R)(hw:∀a∈s,0<=w a/\w a<=1):0<=V s w:=sN λa x=>negMulLog_nonneg (hw a x).1 (hw a x).2
lemma gib {A}(s:F A)(p q:A->R)(h:∀a∈s,0<=p a/\0<=q a/\(q a=0->p a=0)):V s p+∑a∈s,p a*log (q a)<=s.sum q-s.sum p:=by
 dsimp[V];rw[<-sA,<-sS];refine sl λa ha=>?_
 obtain ⟨p0,q0,hz⟩:=h a ha;rcases el p0 with z|hp;rw[<-z];simp[nl];linarith
 rcases el q0 with z|hq;exact absurd (hz z.symm) hp.ne';have:=i (l1 (a:=q a/p a)) hp.le;rw[lD,mD,mD,md,Mo] at this;dsimp[nl,negMulLog];linarith
lemma eg {A}(s:F A)(w:A->R)(hw:∀a∈s,0<=w a)(hs:s.sum w=1):V s w<=O s.card:=by have hc:=o (by by_contra h;simp[not_nonempty_iff_eq_empty.1 h] at hs:s.Nonempty).card_pos;have:=gib s w (λ_=>1/(s.card:R)) λa ha=>⟨hw a ha,D,λe=>absurd e D⟩;simp only[one_div,log_inv,mul_neg,sum_neg_distrib,<-Sm,hs,oM,sC,nM,mul_inv_cancel₀ hc.ne'] at this;linarith
lemma c2 {A B H}(s:F A)(t:F B)(u:F H)(p:A->B->H->R)(hp:∀a∈s,∀b∈t,∀c∈u,0<=p a b c):let X a c:=∑b∈t,p a b c;let Y1 b c:=∑a∈s,p a b c;let W c:=∑a∈s,X a c;V (u×ˢ(s×ˢt)) (λz=>p z.2.1 z.2.2 z.1)+V u W<=V (s×ˢu) (λz=>X z.1 z.2)+V (t×ˢu) (λz=>Y1 z.1 z.2):=by
 intro X Y1 W;have hz {a b c}(ha:a∈s)(hb:b∈t)(hc:c∈u)(h:p a b c≠0):X a c≠0/\Y1 b c≠0/\W c≠0:=by have sx e:=h ((sz λy hy=>hp a ha y hy c hc).1 e b hb);exact ⟨sx,λe=>h ((sz λx hx=>hp x hx b hb c hc).1 e a ha),λe=>sx ((sz λx hx=>sN λy hy=>hp x hx y hy c hc).1 e a ha)⟩
 have h0:=gib (u×ˢ(s×ˢt)) (λz=>p z.2.1 z.2.2 z.1) (λz=>X z.2.1 z.1*Y1 z.2.2 z.1/W z.1) λ⟨c,a,b⟩ h=>by simp[mem_product] at h;obtain ⟨hc,ha,hb⟩:=h;exact ⟨hp a ha b hb c hc,dn (mul_nonneg (sN λy hy=>hp a ha y hy c hc) (sN λx hx=>hp x hx b hb c hc)) (sN λx hx=>sN λy hy=>hp x hx y hy c hc),λe=>by_contra λh=>by have ⟨x,y,w⟩:=hz ha hb hc h;exact div_ne_zero (mul_ne_zero x y) w e⟩
 simp_rw[sP] at h0;have hq:∑c∈u,∑a∈s,∑b∈t,X a c*Y1 b c/W c=∑c∈u,∑a∈s,∑b∈t,p a b c:=Z λc _=>by simp_rw[<-sD,<-sum_mul_sum,show ∑b∈t,Y1 b c=W c from sM];change W c*W c/W c=W c;by_cases h:W c=0;simp[h];field_simp
 have e2 c:∑a∈s,∑b∈t,p a b c*log (Y1 b c)=∑b∈t,Y1 b c*log (Y1 b c):=by rw[sM];exact Z λb _=>(Sm ..).symm
 have h1:∑c∈u,∑a∈s,∑b∈t,p a b c*log (X a c*Y1 b c/W c)=V u W-V (s×ˢu) (λz=>X z.1 z.2)-V (t×ˢu) (λz=>Y1 z.1 z.2):=by rw[Z λc hc=>Z λa ha=>Z λb hb=>(by by_cases h:p a b c=0;simp[h];have ⟨x,y,w⟩:=hz ha hb hc h;rw[lD (mul_ne_zero x y) w,lM x y];ring:p a b c*log (X a c*Y1 b c/W c)=p a b c*log (X a c)+p a b c*log (Y1 b c)-p a b c*log (W c))];simp_rw[sS,sA,<-Sm,e2];dsimp[V,nl,negMulLog];rw[sum_product_right,sum_product_right];simp_rw[neg_mul,sum_neg_distrib];ring
 linarith
lemma cp (S:F ℕ)(hP:∀p∈S,p.Prime)(f:ℕ->ℕ->R):(∑y∈N (∏p∈S,p),∏p∈S,f p (y%p))=∏p∈S,∑r∈N p,f p r:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert p s hp ih=>
  have p1:=hP p (mem_insert_self p s);have hs q (hq:q∈s):=hP q (mem_insert_of_mem hq);let Q1:=∏q∈s,q;have hQ:=prod_pos λq hq=>(hs q hq).pos;have hc:=Nat.Coprime.prod_right λq hq=>(Nat.coprime_primes p1 (hs q hq)).2 λe=>hp (e▸hq);rw[prod_insert hp,prod_insert hp,Z λ_ _=>prod_insert hp];have hi:Set.InjOn (λy=>(y%p,y%Q1)) (N (p*Q1):Set ℕ):=λa ha b hb e=>by have:=(Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩;rwa[ModEq,me (mR ha),me (mR hb)] at this
  have hm:(N (p*Q1)).image (λy=>(y%p,y%Q1))=N p×ˢN Q1:=eq_of_subset_of_card_le (image_subset_iff.2 λy _=>mem_product.2 ⟨rM (mod_lt y p1.pos),rM (mod_lt y hQ)⟩) (by simp[card_image_of_injOn hi]);have h1:=sP (N p) (N Q1) (λz=>f p z.1*∏q∈s,f q (z.2%q));rw[<-ih hs,sum_mul_sum,<-h1,<-hm,sum_image hi];exact Z λy _=>congrArg (f p (y%p)*·) (prod_congr rfl λq hq=>by rw[Nat.mod_mod_of_dvd y (dvd_prod_of_mem _ hq)])
def T (M L:ℕ):R:=∑n∈Ioc M L,1/(n:R)
def l (M L:ℕ)(f:ℕ->R):R:=(∑n∈Ioc M L,f n/n)/T M L
def lP (M L:ℕ)(P:ℕ->Prop)[DecidablePred P]:R:=l M L λn=>if P n then 1 else 0
def Xp (H n:ℕ):X H:=λj=>decide (lv (n+j.1+1)=1)
def bX (H:ℕ)(x:X H)(j:ℕ):R:=if h:j<H then (if x ⟨j,h⟩ then 1 else -1) else 0
def Ms (a:ℕ)(e:R)(H:ℕ):ℕ:=⌊e/(2000*a)*H⌋₊
def Pw (a:ℕ)(e:R)(H:ℕ):F ℕ:=(Ioc (Ms a e H/4) (Ms a e H)).filter Nat.Prime
def Pp (a:ℕ)(e:R)(H:ℕ):ℕ:=∏p∈Pw a e H,p
def Fp (H a:ℕ)(x:X H)(p r:ℕ):R:=∑j∈N (H-p*a),if (r+j+1)%p=0 then bX H x j*bX H x (j+p*a) else 0
def aF (H a:ℕ)(x:X H)(p:ℕ):R:=1/(p:R)*∑j∈N (H-p*a),bX H x j*bX H x (j+p*a)
def tF (a:ℕ)(e:R)(H n:ℕ):R:=∑p∈Pw a e H,Fp H a (Xp H n) p (n%p)
def dA (a:ℕ)(e:R)(H n:ℕ):R:=∑p∈Pw a e H,aF H a (Xp H n) p
def jP (M L H P:ℕ)(x:X H)(y:ℕ):R:=lP M L λn=>Xp H n=x/\n%P=y
def mX (M L H:ℕ)(x:X H):R:=lP M L λn=>Xp H n=x
def mY (M L P:ℕ)(y:ℕ):R:=lP M L λn=>n%P=y
abbrev HX (M L H:ℕ):=V (U H) (mX M L H)
abbrev HY (M L P:ℕ):=V (N P) (mY M L P)
abbrev JY (M L H P:ℕ):=V (U H×ˢN P) λz=>jP M L H P z.1 z.2
abbrev MI (M L H P:ℕ):=HX M L H+HY M L P-JY M L H P
def sQ (H0:ℕ)(d:R):ℕ->ℕ | 0=>H0 | j+1=>sQ H0 d j*⌈4/d*O (sQ H0 d j)⌉₊
def nJ (H0:ℕ)(d:R):ℕ:=⌈exp (exp (4*max (2*O H0) (8*log (8/d)+100)/d))⌉₊
def gH (H n x:ℕ):C:=1/(H:C)*∑r∈N H,lc (n+r+1)*eC (-((r:R)*x/H))
def sH (a:ℕ)(e:R)(H:ℕ)(t:R):C:=∑p∈Pw a e H,1/(p:C)*eC (t*p)
def xi (a:ℕ)(e:R)(H:ℕ):F ℕ:=(N H).filter λx=>e/300/O H<=‖sH a e H (-((a:R)*x/H))‖
section
variable {a H H0 M L P k p j h:ℕ}{e d:R}{q:ℕ->Prop}[DecidablePred q]
lemma Zp (h:M<L):0<T M L:=sum_pos (λ_ x=>by have:=ip x;exact D) ⟨L,mem_Ioc.2 ⟨h,le_rfl⟩⟩
lemma Zg (h:M<L):log (((L:R)+1)/((M:R)+1))<=T M L:=by rw[T,(by ext;simp:Ioc M L=Icc (M+1) L)];simpa using sum_inv_Icc_ge_log (a:=M+1) (b:=L) Q Q
lemma El (h:M<L)(c d:R)(f:ℕ->R):l M L (λn=>c+d*f n)=c+d*l M L f:=by dsimp[l];rw[Z λ(n:ℕ) _=>(K:(c+d*f n)/n=c*(1/n)+d*(f n/n)),sA,<-mS,<-mS,add_div,m0,m0,show (∑n∈Ioc M L,1/(n:R))/T M L=1 from dS (Zp h).ne',Mo]
lemma Ec (h:M<L)(c:R):l M L (λ_=>c)=c:=by simpa using El h c 0 (λ_=>0)
lemma Es {H}(s:F H)(M L:ℕ)(f:H->ℕ->R):l M L (λn=>∑t∈s,f t n)=∑t∈s,l M L (f t):=by dsimp[l];simp_rw[sD];rw[sM]
lemma Em (h:M<L){f g:ℕ->R}(hg:∀n∈Ioc M L,f n<=g n):l M L f<=l M L g:=by have:=Zp h;exact dr (sl λn x=>dr (hg n x))
lemma P0 (h:M<L):0<=lP M L q:=(Ec h 0).symm.trans_le (Em h λ_ _=>by split_ifs<;>norm_num)
lemma P1 (h:M<L):lP M L q<=1:=(Em h λ_ _=>by split_ifs<;>norm_num).trans_eq (Ec h 1)
lemma Ps {A}[Fintype A][DecidableEq A](f:ℕ->A):∑z:A,lP M L (λn=>f n=z/\q n)=lP M L q:=by dsimp[lP];rw[<-Es];congr 1;funext n;by_cases h:q n<;>simp[h]
lemma Pr (hP:1<=P):∑y∈N P,lP M L (λn=>q n/\n%P=y)=lP M L q:=by dsimp[lP];rw[<-Es];congr 1;funext n;by_cases h:q n<;>simp[h,mod_lt n hP]
lemma sd (s t:F ℕ)(f:ℕ->R)(hB:∀n,|f n|<=1):|∑k∈s,f k/k-∑k∈t,f k/k|<=(∑k∈s\t,1/(k:R))+∑k∈t\s,1/(k:R):=by have e1:=sum_sdiff (s₁:=s∩t) inter_subset_left (f:=λk=>f k/k);have e3:=sum_sdiff (s₁:=s∩t) inter_subset_right (f:=λk=>f k/k);rw[sdiff_inter_self_left] at e1;rw[sdiff_inter_self_right] at e3;have hb u:|∑k∈u,f k/k|<=∑k∈u,1/(k:R):=ab.trans (sl λk _=>by rw[aD,ao (nn k)];exact dr (hB k));rw[<-e1,<-e3,add_sub_add_right_eq_sub];linarith[abs_sub (∑k∈s\t,f k/k) (∑k∈t\s,f k/k),hb (s\t),hb (t\s)]
lemma Sh (hN:M<L)(f:ℕ->R)(hB:∀n,|f n|<=1):|l M L (λn=>f (n+h))-l M L f|<=4*(h:R)/T M L:=by
 have hZ:=Zp hN;let A:=∑n∈Ioc M L,f (n+h)/n;let B:=∑n∈Ioc M L,f (n+h)/((n+h:ℕ):R);have hI X:∑m∈Ioc X (X+h),1/(m:R)<=h:=(sm λm x=>div_le_self D (m1 (ip x))).trans_eq (by simp);have hs (g:ℕ->R):∑n∈Ioc M L,g (n+h)=∑m∈Ioc (M+h) (L+h),g m:=by rw[(by ext;simp:Ioc M L=Ico (M+1) (L+1)),(by ext;simp;omega:Ioc (M+h) (L+h)=Ico (M+1+h) (L+1+h)),sum_Ico_add']
 have hb (g:ℕ->R)(hg:∀n,|g n|<=1):|∑m∈Ioc (M+h) (L+h),g m/m-∑m∈Ioc M L,g m/m|<=2*(h:R):=(sd _ _ g hg).trans ((add_le_add ((ss (λ_ x=>by simp at x ⊢;omega) λ_ _ _=>D).trans (hI L)) ((ss (λ_ x=>by simp at x ⊢;omega) λ_ _ _=>D).trans (hI M))).trans_eq K);have h1:|A-B|<=2*(h:R):=by dsimp[A,B];rw[<-sS];refine ((ab.trans (sl (g:=λ(n:ℕ)=>1/(n:R)-1/((n+h:ℕ):R)) λn x=>by have:=ip x;have w:=sub_nonneg.2 (od D (E (Nat.le_add_right n h)));rw[div_eq_mul_inv,div_eq_mul_inv,<-mD,aM,<-one_div,<-one_div,ao w];exact (mr (hB _) w).trans_eq (oM _))).trans_eq (sS ..)).trans ?_;rw[hs (λm=>1/(m:R))];linarith[(abs_le.1 (hb (λ_=>1) λ_=>nA)).1]
 dsimp[l];rw[<-sub_div,aD,ap hZ];have h2:=hb f hB;rw[<-hs (λm=>f m/m)] at h2;exact dr (by linarith[abs_sub_le A B (∑n∈Ioc M L,f n/n)])
lemma Dl (hp:1<=p)(hM:p<=M)(hN:M<L)(f:ℕ->R)(hB:∀n,|f n|<=1):|l M L (λn=>if n%p=0 then f n else 0)-1/(p:R)*l M L (λk=>f (p*k))|<=(2*O p+2)/((p:R)*T M L):=by
 have hZ:=Zp hN;have hb:∑n∈Ioc M L,(if n%p=0 then f n else 0)/n=1/(p:R)*∑k∈Ioc (M/p) (L/p),f (p*k)/k:=by
  simp_rw[ite_div,zero_div];rw[<-sF,mS];symm;refine sum_bij (λk _=>k*p) (λk hk=>mem_filter.2 ⟨mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul hp).1 (io hk).1,(le_div_iff_mul_le hp).1 (io hk).2⟩,Nat.mul_mod_left k p⟩) (λ_ _ _ _ e=>Nat.eq_of_mul_eq_mul_right hp e) (λn hn=>?_) λk _=>by rw[mC k p,cast_mul];ring
  have h0:=Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (fl hn).2);exact ⟨n/p,mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul hp).2 (h0.symm▸(io (fl hn).1).1),(le_div_iff_mul_le hp).2 (h0.symm▸(io (fl hn).1).2)⟩,h0⟩
 have hI X (hX:p<=X):∑k∈Ioc (X/p) X,1/(k:R)<=O p+1:=by have hd:=Nat.div_pos hX hp;have hX':1<=X:=Q;have q1:=(sum_inv_Ioc_le_log hd (ds X p)).trans (ll ((dl).2 (by have:=E (by have:=lt_mul_div_succ X hp;nlinarith:X<=2*p*(X/p));push_cast at this;linarith:(X:R)<=2*p*(X/p:ℕ))));rw[lM] at q1;linarith[lT]
 have h2:=(sd (Ioc (M/p) (L/p)) (Ioc M L) (λk=>f (p*k)) λ_=>hB _).trans (add_le_add ((ss (λ_ x=>by simp at x ⊢;have:=ds L p;omega) λ_ _ _=>D).trans (hI M hM)) ((ss (λ_ x=>by simp at x ⊢;have:=ds M p;omega) λ_ _ _=>D).trans (hI L Q)));dsimp[l];rw[hb,mul_div_assoc',<-sub_div,<-mD,aD,ap hZ,aM,ap,<-div_div];exact dr ((i h2).trans_eq K)
lemma la (n:ℕ):|lr n|<=1:=by rcases eq_or_ne n 0 with rfl|h;simp[lr];dsimp[lr];rw[lA h];simp[abs_pow]
lemma v2 (m n:ℕ):|lr m*lr n|<=1:=by rw[aM];exact mul_le_one₀ (la m) D (la n)
lemma lm (hp:p.Prime):lr (p*k)=-lr k:=by rcases eq_or_ne k 0 with rfl|h;simp[lr];dsimp[lr];rw[lA (mul_ne_zero hp.ne_zero h),lA h,ArithmeticFunction.cardFactors_mul hp.ne_zero h,ArithmeticFunction.cardFactors_apply_prime hp,pow_add,pow_one];push_cast;ring
lemma bx (h:j<H):bX H (Xp H n) j=lr (n+j+1):=by have hv:=lA (Q:n+j+1≠0);dsimp[bX,Xp,lr];rw[dif_pos h];rcases Nat.even_or_odd (ArithmeticFunction.cardFactors (n+j+1)) with e|e<;>simp[hv,e.neg_one_pow]
lemma ba (x:X H):|bX H x j|<=1:=by dsimp[bX];split_ifs<;>norm_num
lemma P2:1<=Pp a e H:=Nat.succ_le_of_lt (prod_pos λ_ h=>(fl h).2.pos)
lemma af (a:ℕ)(x:X H)(hp:1<=p)(r:ℕ):|Fp H a x p r|<=(H:R)/p+1:=by dsimp[Fp];rw[<-sF];have hc:((N (H-p*a)).filter (λj=>(r+j+1)%p=0)).card<=H/p+1:=(card_le_card_of_injOn (·/p) (λj hj=>rM (Nat.lt_succ_of_le (Nat.div_le_div_right (by have:=mR (fl hj).1;omega)))) λa ha b hb e=>by dsimp at e;have hq:a%p=b%p:=ModEq.add_left_cancel' (r+1) (by dsimp[ModEq];rw[(Q:r+1+a=r+a+1),(Q:r+1+b=r+b+1),(fl ha).2,(fl hb).2]);rw[<-div_add_mod a p,<-div_add_mod b p,e,hq]).trans (cR _).le;have h1:=E hc;push_cast at h1;have h2:=E (div_mul_le_self H p);push_cast at h2;exact ((sb λj _=>by rw[aM];exact mul_le_one₀ (ba ..) D (ba ..)).trans_eq (Mo _)).trans (by linarith[(ld).2 h2])
lemma sf (x:X H)(hp:1<=p):1/(p:R)*∑r∈N p,Fp H a x p r=aF H a x p:=by
 dsimp[Fp,aF];congr 1;rw[sM];refine Z λj _=>?_;let r0:=(p-(j+1)%p)%p;have hm:r0∈N p:=rM (mod_lt _ hp);have hz:(r0+j+1)%p=0:=by dsimp[r0];have:=mod_lt (j+1) hp;rw[add_assoc,add_mod,mod_mod];by_cases h0:(j+1)%p=0;simp[h0];rw[me (Q:p-(j+1)%p<p),Nat.sub_add_cancel this.le,Nat.mod_self]
 rw[sum_eq_single r0 (λr hr hne=>if_neg λh1=>hne (by have e:r%p=r0%p:=ModEq.add_right_cancel' (j+1) (by rw[ModEq,<-add_assoc,<-add_assoc,h1,hz]);rwa[me (mR hr),me (mR hm)] at e)) (λh=>absurd hm h),if_pos hz]
lemma oK (ok:Ok a H e):10^20<=H/\(0:R)<H/\0<O H:=by obtain ⟨ha,h0,h1,hH⟩:=ok;have:=(ld).2 (by nlinarith[m1 ha]:(10^10:R)*e<=10^10*a);have:(10^20:R)<=H:=(by nlinarith);exact ⟨by exact_mod_cast this,G,log_pos G⟩
lemma g4 (h:M/4<p):(M:R)/4<p:=by have:=(by exact_mod_cast (Q:M<4*p):(M:R)<4*p);linarith
lemma pa (ha:1<=a)(h1:e<=1)(hM:(Ms a e H:R)<=e/(2000*a)*H)(hp:p∈Pw a e H):p*a<=H:=by have:=mr ((E (io (fl hp).1).2).trans hM) (nn a);rw[(Y:e/(2000*a)*H*a=e/2000*H)] at this;exact_mod_cast (by nlinarith[nn H]:(p:R)*a<=H)
lemma pw (ok:Ok a H e):let M:=Ms a e H;let S:=Pw a e H;O (Pp a e H)<=H/\10^8<=M/\(M:R)<=e/(2000*a)*H/\e/(4000*a)*H<=M/\1/4*O H<=O (M/4)/\(S.card:R)<=e/(250*a)*I H/\1/20*I H<=∑p∈S,((H:R)-p*a)/p/\∀p∈S,(H:R)/p<=16000*(a:R)/e:=by
 obtain ⟨H0,Hp,lH⟩:=oK ok;obtain ⟨ha,h0,h1,hH⟩:=ok;intro M S;let c:=e/(2000*a);have c0:0<=c:=D;have sq:10^10<=sqrt H:=le_sqrt_of_sq_le ((nA:(10^10:R)^2=10^20).trans_le (by exact_mod_cast H0));have rg:20*sqrt H<=c*H:=by have:=i (le_sqrt_of_sq_le hH) c0;have:c*(10^10*(a:R)/e)=5*10^6:=(by dsimp[c];field_simp;norm_num);nlinarith[ms Hp.le,s0 H]
 have hM:(M:R)<=c*H:=Nat.floor_le (mul_nonneg c0 (nn H));have m2:c*H-1<M:=by have:=Nat.lt_floor_add_one (c*H);dsimp[M,Ms,c] at *;linarith
 have h8:10^8<=M:=by exact_mod_cast (G:(10^8:R)<=M)
 have ce:e/(250*a)<=1:=(div_le_one D).2 (by linarith[m1 ha]);have MH:(M:R)<=H:=by dsimp[c] at hM;nlinarith[(K:e/(2000*a)=e/(250*a)/8)]
 have hh:e/(4000*a)*H<=M:=by dsimp[c] at *;linarith[(K:e/(4000*a)*H=e/(2000*a)*H/2)]
 have h4:1/4*O H<=O (M/4):=by have:=E (Q:M<=4*(M/4)+3);push_cast at this;have h:=ll (by nlinarith[ms Hp.le,s0 H]:(H:R)<=((M/4:ℕ):R)^2);rw[log_pow] at h;linarith
 have hc:(S.card:R)<=e/(250*a)*I H:=((prime_count_Ioc_le Q).trans (by gcongr:2*(M:R)/O (M/4)<=2*(c*H)/(1/4*O H))).trans_eq (by dsimp[c];ring);refine ⟨?_,h8,hM,hh,h4,hc,?_,λp hp=>by have:=(fl hp).2.pos;exact (dl).2 ((Y:(H:R)=16000*(a:R)/e*(e/(16000*a)*H))▸i (by linarith[g4 (io (fl hp).1).1,(K:e/(16000*a)*H=e/(4000*a)*H/4)]:e/(16000*a)*H<=p))⟩
 . dsimp[Pp,O];rw[Nat.cast_prod,log_prod λp hp=>cast_ne_zero.2 (fl hp).2.ne_zero];have g1:=((sm λp (hp:p∈S)=>by have:=(fl hp).2.pos;exact ll ((E (io (fl hp).1).2).trans MH)).trans (mr hc lH.le)).trans_eq (Y:e/(250*a)*I H*O H=e/(250*a)*H);dsimp[S] at g1;nlinarith
 . rw[Z λ(p:ℕ) hp=>by have:=(fl hp).2.pos;exact (Y:((H:R)-p*a)/p=H*(1/p)-a),sS,<-mS,sC,nM];have g1:=(K:1/10*I H=H*(1/(10*O H)))▸i ((od (by have:=pL (n:=M);exact D) (by have:=o (n:=M);linarith[ll MH])).trans (sum_prime_Ioc_four_ge h8)) Hp.le;have g3:=((mr hc (nn a)).trans_eq (Y:e/(250*a)*I H*a=e/250*I H)).trans (mr (G:e/250<=1/250));dsimp[M,S,Pw] at g1 g3 ⊢;linarith[D (P:=0<=I H)]
lemma pc (ok:Ok a H e)(hm:H<=M)(hN:M<L)(hC:3/4*e<=|l M L λn=>lr n*lr (n+a)|)(hz:1000*(H:R)^2*(O H+10)/e<=T M L):e/30*I H<=|l M L (tF a e H)|:=by
 obtain ⟨H0,Hp,lH⟩:=oK ok;obtain ⟨_,_,hM,_,_,hc,hs,_⟩:=pw ok;obtain ⟨ha,h0,h1,_⟩:=ok;let v:=l M L;let z:=T M L;have hZ:0<z:=Zp hN;let Q1:=v λn=>lr n*lr (n+a);let S:=Pw a e H;let D1:=4*(H:R)+2*O H+2;let W:=(∑p∈S,((H:R)-p*a)/p)*Q1;let g p k:=if k%p=0 then lr k*lr (k+p*a) else 0;have h2 p (hp:p∈S) j (hj:j<H-p*a):|v (λn=>g p (n+(j+1)))-1/(p:R)*Q1|<=D1/z:=by have p1:=(fl hp).2;have p0:=p1.pos;have pH:p<=H:=(mL p ha).trans (pa ha h1 hM hp);have g1:=(Sh (h:=j+1) hN (g p) λ_=>by dsimp[g];split_ifs;exact v2 ..;simp).trans (dr (by linarith[E (Q:j+1<=H)]:4*((j+1:ℕ):R)<=4*(H:R)));have g3:=Dl p1.one_le (pH.trans hm) hN (λk=>lr k*lr (k+p*a)) λ_=>v2 ..;simp_rw[<-mul_add,lm p1,neg_mul_neg] at g3;have g5:=g3.trans (div_le_div₀ D (by linarith[ll (E pH)]:2*O p+2<=2*O H+2) hZ (by nlinarith[m1 p1.one_le]));dsimp[D1];linarith[abs_sub_le (v λn=>g p (n+(j+1))) (v (g p)) (1/(p:R)*Q1),(K:(4*(H:R)+2*O H+2)/z=4*(H:R)/z+(2*O H+2)/z)]
 have h3:v (tF a e H)=∑p∈S,∑j∈N (H-p*a),v (λn=>g p (n+(j+1))):=(Es S M L _).trans (Z λp _=>(Es (N (H-p*a)) M L _).trans (Z λj hj=>by have:=mR hj;dsimp[v,l,g];congr 1;exact Z λn _=>by congr 1;simp only[(by rw[add_assoc,add_mod,mod_mod,<-add_mod]:(n%p+j+1)%p=(n+(j+1))%p)];split_ifs;rw[bx Q,bx Q,(Q:n+j+1=n+(j+1)),(Q:n+(j+p*a)+1=n+(j+1)+p*a)];rfl));have h4:(∑p∈S,∑j∈N (H-p*a),1/(p:R)*Q1)=W:=by dsimp[W];rw[Sm];exact Z λp hp=>by rw[sC,cR,nM,Nat.cast_sub (pa ha h1 hM hp),cast_mul];ring
 have hq:(H:R)*D1/z<=1:=(dl).2 (by have g3:=i hz h0.le;rw[md] at g3;have:=(by exact_mod_cast H0:(10^20:R)<=H);dsimp[D1];nlinarith[mr (by nlinarith:(H:R)<=(H:R)^2) lH.le,(D:0<=(H:R)^2*O H),h1]);have h5:|v (tF a e H)-W|<=e/240*I H:=by have hb:|v (tF a e H)-W|<=(S.card:R)*((H:R)*(D1/z)):=(by rw[h3,<-h4,<-sS];exact sb λp hp=>by rw[<-sS];exact (sb λj hj=>h2 p hp j (mR hj)).trans (mr (by rw[cR];exact E (Nat.sub_le ..)) (D:0<=D1/z)));rw[<-m0] at hb;have:=hc.trans (mr (by gcongr;linarith[m1 ha]:e/(250*a)<=e/240));exact (hb.trans (by gcongr:(S.card:R)*((H:R)*D1/z)<=(e/240*I H)*1)).trans_eq (Mo _)
 have h6:3/80*e*I H<=|W|:=by dsimp[W];rw[aM,ao (le_trans D hs)];have:=mul_le_mul hs hC D (le_trans D hs);linarith
 linarith[abs_sub_abs_le_abs_sub W (v (tF a e H)),abs_sub_comm W (v (tF a e H))]
lemma jY (hP:1<=P)(x:X H):∑y∈N P,jP M L H P x y=mX M L H x:=Pr hP
lemma sX (hN:M<L):∑x:X H,mX M L H x=1:=by simpa[mX] using (Ps (q:=λ_=>True) (Xp H)).trans (by simpa[lP] using Ec hN 1)
lemma sY (hP:1<=P)(hN:M<L):∑y∈N P,mY M L P y=1:=by simpa[mY] using (Pr (q:=λ_=>True) hP).trans (by simpa[lP] using Ec hN 1)
lemma jl (hP:1<=P)(hN:M<L)(x:X H)(hy:y∈N P):jP M L H P x y<=mX M L H x:=by rw[<-jY hP x];exact single_le_sum (f:=jP M L H P x) (λ_ _=>P0 hN) hy
lemma hX (hP:1<=P)(hN:M<L):JY M L H P=HX M L H+∑x:X H,mX M L H x*V (N P) (λy=>jP M L H P x y/mX M L H x):=by
 dsimp[JY,HX,V,nl];rw[sP,<-sA];refine Z λx _=>?_;by_cases h:mX M L H x=0
 . rw[h,negMulLog_zero,zero_mul,add_zero];exact sum_eq_zero λy hy=>by dsimp;rw[(le_antisymm (h▸jl hP hN x hy) (P0 hN):jP M L H P x y=0),negMulLog_zero]
 . rw[Z λy _=>(by rw[<-negMulLog_mul,md h]:negMulLog (jP M L H P x y)=jP M L H P x y/mX M L H x*negMulLog (mX M L H x)+mX M L H x*negMulLog (jP M L H P x y/mX M L H x)),sA,<-Sm,<-sD,jY hP x,dS h,oM,<-mS]
lemma eb (hN:M<L)(hP:1<=P)(hk:1<=k):HX M L (k*H)<=(k:R)*(JY M L H P-HY M L P)+HY M L P+2*(k:R)*(2:R)^H*P*sqrt (4*((k*H:ℕ):R)/T M L):=by
 let E0:=sqrt (4*((k*H:ℕ):R)/T M L);let c j:=JY M L (j*H) P-HY M L P;have hi j (h1:1<=j)(hj:j<=k):c j<=(j:R)*c 1+2*(j:R)*(2:R)^H*P*E0:=by
  induction j,h1 using Nat.le_induction with
  | base=>simp;positivity
  | succ j h1 ih=>
   let q (a:X (j*H))(b:X H) y:R:=lP M L λn=>Xp (j*H) n=a/\Xp H (n+j*H)=b/\n%P=y;let r (b:X H) y:R:=lP M L λn=>Xp H (n+j*H)=b/\n%P=y;have hs:=c2 (U (j*H)) (U H) (N P) q λ_ _ _ _ _ _=>P0 hN;have q1 a y:∑b:X H,q a b y=jP M L (j*H) P a y:=by simpa[q,jP,and_left_comm] using Ps (q:=λn=>Xp (j*H) n=a/\n%P=y) (λn=>Xp H (n+j*H))
   have q2 b y:∑a:X (j*H),q a b y=r b y:=Ps (Xp (j*H));have:(j+1)*H=j*H+H:=K;let e:X (j*H)×X H≃X ((j+1)*H):={toFun:=λ⟨a,b⟩ t=>if h:t.1<j*H then a ⟨t.1,h⟩ else b ⟨t.1-j*H,Q⟩,invFun:=λx=>(λt=>x ⟨t.1,Q⟩,λt=>x ⟨j*H+t.1,Q⟩),left_inv:=λ⟨a,b⟩=>Prod.ext (funext λt=>dif_pos t.2) (funext λt=>by dsimp;rw[dif_neg Q];congr 1;ext;dsimp;omega),right_inv:=λx=>funext λt=>by dsimp;split_ifs;rfl;congr 1;ext;dsimp;omega};have c1 n:e (Xp (j*H) n,Xp H (n+j*H))=Xp ((j+1)*H) n:=funext λt=>by dsimp[e,Xp];split_ifs;rfl;rw[(Q:n+j*H+(t.1-j*H)+1=n+t.1+1)]
   have h2:V (N P×ˢ(U (j*H)×ˢU H)) (λz=>q z.2.1 z.2.2 z.1)=JY M L ((j+1)*H) P:=by dsimp[JY,V,U];rw[sP,sum_product_right];exact Z λy _=>Fintype.sum_equiv e _ _ λ⟨a,b⟩=>by dsimp[q,jP,lP];congr 3;funext n;simp only[<-and_assoc,<-c1,e.injective.eq_iff,Prod.mk.injEq]
   let ty y:=(y+j*H)%P;let S1 (z:X H×ℕ):=lP M L λn=>Xp H (n+j*H)=z.1/\(n+j*H)%P=z.2;have hj:Set.InjOn ty (N P:Set ℕ):=λy1 h1 y2 h2 e=>by have:=ModEq.add_right_cancel' (j*H) e;rwa[ModEq,me (mR h1),me (mR h2)] at this
   have eq:(N P).image ty=N P:=eq_of_subset_of_card_le (image_subset_iff.2 λ_ _=>rM (mod_lt _ hP)) (card_image_of_injOn hj).symm.le;have hr:V (U H×ˢN P) (λz=>r z.1 z.2)=V (U H×ˢN P) S1:=by
    dsimp[V];rw[sP,sP];refine Z λx _=>?_;conv_rhs=>rw[<-eq,sum_image hj]
    exact Z λy hy=>by congr 1;dsimp[r,S1,lP];congr 1;funext n;have tn:ty (n%P)=(n+j*H)%P:=(by dsimp[ty];rw[add_mod,mod_mod,<-add_mod]);simp[(⟨λh=>h▸tn.symm,λh=>hj (rM (mod_lt n hP)) hy (tn.trans h)⟩:n%P=y<->(n+j*H)%P=ty y)]
   have ht:V (U H×ˢN P) S1-JY M L H P<=2*(2:R)^H*P*E0:=by
    refine le_trans ?_ ((i (sm (s:=U H×ˢN P) (a:=E0) λz _=>sqrt_le_sqrt ((Sh (h:=j*H) hN (λn=>if Xp H n=z.1/\n%P=z.2 then 1 else 0) λ_=>by split_ifs<;>norm_num).trans (by have:=Zp hN;gcongr;omega))) zero_le_two).trans_eq (by simp;ring));dsimp[JY,V];rw[<-sS,mS];refine sl λz _=>?_;let u:=S1 z;let v:=jP M L H P z.1 z.2;have u0:0<=u:=P0 hN;have u1:u<=1:=P1 hN;have v0:0<=v:=P0 hN;have v1:v<=1:=P1 hN;change nl u-nl v<=2*sqrt |u-v|;rcases le_total u v with h|h
    . let d:=v-u;have d0:0<=d:=sub_nonneg.2 h;rw[abs_sub_comm,ao d0];rcases el u0 with z0|hu;simp[nl,<-z0];linarith[negMulLog_nonneg v0 v1,s0 d];have hv:0<v:=G;have q1:=i (l1 (a:=v/u)) hu.le;rw[lD,mD,mD,md,Mo] at q1;have:d<=sqrt d:=le_sqrt_of_sq_le (by nlinarith);dsimp[nl,negMulLog];nlinarith[log_nonpos v0 v1,s0 d]
    . let d:=u-v;have d0:0<=d:=sub_nonneg.2 h;rw[ao d0];have:nl d<=2*sqrt d:=(by have e:=negMulLog_mul (sqrt d) (sqrt d);rw[ms d0] at e;dsimp[nl];nlinarith[negMulLog_le_one_sub_self (s0 d),s0 d]);have:nl u<=nl v+nl d:=(by rcases el v0 with z0|hv;simp[d,<-z0];rcases el d0 with z0|hd;simp[<-z0,(G:u=v)];dsimp[nl,negMulLog];nlinarith[ll (G:v<=u),ll (G:d<=u)]);linarith
   simp_rw[q1,show ∀y,∑a:X (j*H),jP M L (j*H) P a y=mY M L P y from λ_=>Ps (Xp (j*H)),q2] at hs;rw[h2,hr] at hs;have:=ih Q;dsimp[c,JY,HY] at *;push_cast;rw[oM] at this ⊢;linarith
 have h0:HX M L (k*H)<=JY M L (k*H) P:=by rw[hX hP hN];exact le_add_of_nonneg_right (sN λx _=>mul_nonneg (P0 hN) (e0 _ _ λy hy=>⟨dn (P0 hN) (P0 hN),div_le_one_of_le₀ (jl hP hN x hy) (P0 hN)⟩))
 have:=hi k hk le_rfl;dsimp[c,E0] at this;rw[oM] at this;linarith
lemma Qm (h0:10<=H0)(d0:0<d)(d1:d<=1):Monotone (sQ H0 d):=by
 have hs (H:ℕ)(hH:10<=H):H<=H*⌈4/d*O H⌉₊:=mL H (Nat.one_le_iff_ne_zero.2 λe=>by have:=cL (4/d*O H);rw[e] at this;simp at this;nlinarith[G1 hH,(ld).2 (G:1*d<=4)]);have hge j:H0<=sQ H0 d j:=by induction j with | zero=>exact le_rfl | succ j ih=>exact ih.trans (hs _ (h0.trans ih))
 exact monotone_nat_of_le_succ λj=>hs _ (h0.trans (hge j))
lemma tt (J:ℕ):log (log ((J:R)+2))<=∑j∈N J,1/(((j:R)+2)*log ((j:R)+2)):=by
 let g (j:ℕ):=log (log ((j:R)+2));have hg0:g 0<=0:=by simpa[g] using log_nonpos (by linarith[l2]) (by linarith[lT])
 have hst:g J-g 0<=∑j∈N J,1/(((j:R)+2)*log ((j:R)+2)):=(sum_range_sub g J).symm.trans_le (sl λj _=>by
  let u:=(j:R)+2;have u0:0<u:=D;have lu:0<log u:=lt_of_lt_of_le nA (l2.trans (ll (by dsimp[u];linarith[nn j]:2<=u)));have lu1:0<log (u+1):=lu.trans_le (ll G)
  calc g (j+1)-g j=log (log (u+1)/log u):=by dsimp[g,u];push_cast;rw[(K:(j:R)+1+2=u+1),lD]
  _<=log (u+1)/log u-1:=l1
  _=log ((u+1)/u)/log u:=by rw[lD];field_simp[lu.ne']
  _<=((u+1)/u-1)/log u:=dr l1
  _=1/(u*log u):=Y)
 linarith
lemma ed (ok:Ok a H0 e)(d0:0<d)(d1:d<=1)(hN:M<L):let J:=nJ H0 d;let Hm:=sQ H0 d J;((8*(2:R)^Hm*exp Hm*O Hm)/d)^2*(4*Hm)<=T M L->∃j<J,MI M L (sQ H0 d j) (Pp a e (sQ H0 d j))<=d*I (sQ H0 d j):=by
 have h9:10<=H0:=by have:=(oK ok).1;omega
 obtain ⟨ha,h0,h1,h2⟩:=ok;intro J Hm hZ;let B:=max (2*O H0) (8*log (8/d)+100);have b1:8*log (8/d)+100<=B:=le_max_right _ _;have d4:1<=4/d:=(ld d0).2 G;have hB:100<=B:=le_trans (by linarith[log_nonneg ((ld d0).2 (G:1*d<=8))]) b1;have Bp:0<B:=G;have hm:=Qm h9 d0 d1;by_contra hn;push Not at hn;let S:=sQ H0 d;let v j:=HX M L (S j)/(S j:R);let f (j:ℕ):=1/(((j:R)+2)*log ((j:R)+2));have lQ j:O (S j)<=B*((j:R)+2)*log ((j:R)+2):=by
  induction j with
  | zero=>dsimp[S,sQ];simp;nlinarith[le_max_left (2*O H0) (8*log (8/d)+100),l2,log_nonneg (m1 (n:=H0))]
  | succ j ih=>
   let H:=S j;have Hg:10<=H:=h9.trans (hm (zL j));have lH:=G1 Hg;let k:=⌈4/d*O H⌉₊;let u:=(j:R)+2;have kl:(k:R)<=8/d*O H:=by nlinarith[Nat.ceil_lt_add_one (D:0<=4/d*O H),(K:8/d*O H=4/d*O H+4/d*O H)]
   have kp:(0:R)<k:=lt_of_lt_of_le (by nlinarith) (cL _);have:log B<=B/4+2:=(by have:=l1 (a:=sqrt B);rw[log_sqrt Bp.le] at this;nlinarith[ms Bp.le,sn (sqrt B-4)]);have j2:0<u:=D;have lj:=l2.trans (ll (by dsimp[u];linarith[nn j]:2<=u));have lu:0<log u:=G;have h1:O k<=log (8/d)+log B+log u+log (log u):=by dsimp[O];rw[<-lM D Bp.ne',<-lM D j2.ne',<-lM D lu.ne'];exact ll (kl.trans ((i ih).trans_eq K))
   have hk:O k<=B*log u:=by nlinarith[l1 (a:=log u)]
   have:log u<=log (u+1):=ll G;have:=(D:0<=B*(u+1));change O H<=B*u*log u at ih;push_cast;rw[(by dsimp[u];ring:(j:R)+1+2=u+1)];change log ((H*k:ℕ):R)<=_;rw[cast_mul,lM (o (n:=H)).ne' kp.ne'];nlinarith
 have m0:10<=Hm:=h9.trans (hm (zL J));have lM':=pL (n:=Hm);let K1:=8*(2:R)^Hm*exp Hm*O Hm;have hK:0<K1:=D;have sq:sqrt (4*(Hm:R)/T M L)<=d/K1:=sqrt_le_iff.2 ⟨D,by rw[div_pow,dl (Zp hN)];change (K1/d)^2*(4*Hm)<=T M L at hZ;rw[div_pow] at hZ;field_simp at hZ ⊢;linarith⟩;have hs j (hj:j<J):v (j+1)<=v j-d/(2*B)*f j:=by
  let H:=S j;let P:=Pp a e H;let k:=⌈4/d*O H⌉₊;have hg:H0<=H:=hm (zL j);have hl:H<=Hm:=hm hj.le;have hp:=(pw ⟨ha,h0,h1,h2.trans (E hg)⟩).1;have Hp:=o (n:=H);have lH:=pL (n:=H);have hk:=cL (4/d*O H);have k1:1<=k:=by exact_mod_cast (le_trans (by nlinarith[G1 (h9.trans hg)]) hk:(1:R)<=k)
  have kp:=o k1;have hc:sQ H0 d (j+1)=k*H:=by dsimp[sQ,H,S,k];ring
  have h0:=eb (H:=H) (P:=P) hN P2 k1;have hY:=(eg (N P) (mY M L P) (λ_ _=>P0 hN) (sY P2 hN)).trans (by simpa using hp);have Pe:(P:R)<=exp Hm:=(exp_log (o P2)).symm.trans_le (exp_le_exp.2 (hp.trans (E hl)));have he:=calc 2*(k:R)*(2:R)^H*P*sqrt (4*((k*H:ℕ):R)/T M L)=(k:R)*(2*(2:R)^H*P*sqrt (4*((k*H:ℕ):R)/T M L)):=K
   _<=(k:R)*(2*(2:R)^Hm*exp Hm*(d/K1)):=by have:=Zp hN;have:=E (hc▸hm (Q:j+1<=J));have:=pow_le_pow_right₀ (nA:(1:R)<=2) hl;gcongr;exact (sqrt_le_sqrt (by gcongr)).trans sq
   _=(k:R)*(d/4*(1/O Hm)):=by dsimp[K1];field_simp;ring
   _<=(k:R)*(d/4*I H):=by have:=ll (E hl) Hp;have:=m1 (n:=H);dsimp[I];gcongr
  have h1:(H:R)<=(k:R)*(d/4*I H):=by have:=i hk (D:0<=d/4*I H);have:=(by field_simp:d/4*I H*(4/d*O H)=H);linarith
  have h2:=calc d/(2*B)*f j*((k:R)*H)=(k:R)*H*(d/2)/(B*((j:R)+2)*log ((j:R)+2)):=by dsimp[f];field_simp
   _<=(k:R)*H*(d/2)/O H:=by have:=lQ j;gcongr
   _=(k:R)*(d/2*I H):=K
  dsimp[v,S];rw[hc,cast_mul,dl (mul_pos kp Hp),sub_mul,(by field_simp:HX M L H/(H:R)*((k:R)*H)=(k:R)*HX M L H)];nlinarith[hn j hj]
 have ht:=sl λj hj=>hs j (mR hj);rw[sS,<-mS] at ht;have hc:=sum_range_sub v J;rw[sS] at hc;have hJ:=dn (e0 (U (S J)) (mX M L (S J)) λ_ _=>⟨P0 hN,P1 hN⟩) (nn (S J));have v0:v 0<=log 2:=(dl (o (n:=H0))).2 (by rw[mC];simpa[S,sQ,O,log_pow] using eg (U H0) (mX M L H0) (λ_ _=>P0 hN) (sX hN));have:=i (((log_exp _).symm.trans_le (ll ((log_exp _).symm.trans_le (ll (by dsimp[J,nJ,B];linarith[(cL (exp (exp (4*B/d))):exp (exp (4*B/d))<=nJ H0 d)]) (exp_pos _))) (exp_pos _))).trans (tt J)) (dn d0.le (G:0<=2*B));rw[(by field_simp[Bp.ne',d0.ne'];ring:d/(2*B)*(4*B/d)=2)] at this;linarith[lT]
lemma dc (ok:Ok a H e)(hI:10^20*(a:R)/e^4<=I H)(hN:M<L)(hY:O (Pp a e H)-HY M L (Pp a e H)<=1)(hM:MI M L H (Pp a e H)<=e^5/(10^25*a)*I H):|l M L (tF a e H)-l M L (dA a e H)|<=e/60*I H:=by
 obtain ⟨_,Hp,lH⟩:=oK ok;obtain ⟨_,_,_,_,_,hc,_,hP⟩:=pw ok;obtain ⟨ha,h0,h1,_⟩:=ok;let S:=Pw a e H;let P:=Pp a e H;let J:=jP M L H P;let Xm:=mX M L H;let T0:=I H;have hp p (h:p∈S):=(fl h).2;have p1:1<=P:=P2;have hT:0<T0:=D;let B:R:=20000*(a:R)/e;have hB:0<B:=D;have hF (x:X H) p (h:p∈S) r:|Fp H a x p r|<=B:=by dsimp[B];linarith[af a x (hp p h).one_le r,hP p h,(ld).2 (by nlinarith only[h1,m1 ha]:1*e<=4000*a),(K:20000*(a:R)/e=16000*(a:R)/e+4000*(a:R)/e)]
 let dF (x:X H) y:R:=∑p∈S,(Fp H a x p (y%p)-aF H a x p);let W:=∑x:X H,∑y∈N P,J x y*dF x y;let u:=e^5/(10^25*a)*T0;rw[show l M L (tF a e H)-l M L (dA a e H)=W from Eq.trans (b:=l M L λn=>∑x:X H,∑y∈N P,dF x y*(if Xp H n=x/\n%P=y then 1 else 0)) (by dsimp[l];rw[<-sub_div,<-sS];congr 1;refine Z λn _=>by rw[<-sub_div];congr 1;simp_rw[mul_ite,Mo,mul_zero];simp[ite_and,mod_lt n p1];dsimp[tF,dA,dF,P,Pp];rw[<-sS];exact Z λp h=>by rw[Nat.mod_mod_of_dvd n (dvd_prod_of_mem _ h)]) (by rw[Es];exact Z λx _=>by rw[Es];exact Z λy _=>by have h0:=El hN 0 (dF x y) (λn=>if Xp H n=x/\n%P=y then 1 else 0);simp only[zero_add] at h0;rw[h0,mC];rfl)];let Y1 x:=V (N P) λy=>J x y/Xm x;let D1 x:=O P-Y1 x;have hD:∑x:X H,Xm x*D1 x<=1+u:=by dsimp[D1,Xm];simp_rw[mD,sS,<-Sm,sX hN,oM];have:=hX (H:=H) p1 hN;dsimp[P,Y1,J,Xm,MI,T0,u] at this hM ⊢;linarith[this,hM,hY]
 let t:R:=e^2/(10^9*a);let M0:R:=(S.card:R)*(t*(2*B))^2/2;have ht:0<t:=D;have hb (s:R)(hs:s^2=1):s*(t*W)<=1+u+M0:=by
  have hx (x:X H):s*(t*∑y∈N P,J x y*dF x y)<=Xm x*(D1 x+M0):=by
   rcases el (show 0<=Xm x from P0 hN) with z|h2
   . rw[sum_eq_zero λy hy=>by rw[le_antisymm (by linarith[jl p1 hN x hy,z]:J x y<=0) (P0 hN),zero_mul],<-z];simp
   . have hM:1/(P:R)*∑y∈N P,exp ((s*t)*dF x y)<=exp M0:=by
      rw[Z λy _=>(by dsimp[dF];rw[mS,exp_sum]:exp ((s*t)*dF x y)=∏p∈S,exp ((s*t)*(Fp H a x p (y%p)-aF H a x p)))];dsimp[P,Pp];rw[cp S hp (λp r=>exp ((s*t)*(Fp H a x p r-aF H a x p))),Nat.cast_prod,one_div,<-prod_inv_distrib,<-prod_mul_distrib];refine (prod_le_prod (g:=λ_=>exp ((s*t*(2*B))^2/2)) (λ_ _=>D) λp h=>?_).trans_eq (by rw[prod_const,<-exp_nat_mul];congr 1;dsimp[M0];rw[mA s t,mul_pow s,hs,oM];ring);have h2:=o (hp p h).pos;have hf:=sf (a:=a) x (hp p h).one_le;let w r:=Fp H a x p r-aF H a x p;let K1:=2*B;have hK:0<K1:=D;have hu:|aF H a x p|<=B:=by rw[<-hf,aM,ap];exact (i (sb λr _=>hF x p h r)).trans_eq (by rw[cR];exact Y)
      have hm:∑r∈N p,w r=0:=by dsimp[w];rw[sS,sC,cR,nM,<-hf];exact Y
      refine ((i (sl (g:=λr=>(K1+w r)/(2*K1)*exp (s*t*K1)+(K1-w r)/(2*K1)*exp (-(s*t*K1))) λr _=>by
       have:=abs_le.1 (by linarith[abs_sub (Fp H a x p r) (aF H a x p),hF x p h r]:|w r|<=K1);have h3:=convexOn_exp.2 (Set.mem_univ (s*t*K1)) (Set.mem_univ (-(s*t*K1))) (dn (G:0<=K1+w r) (G:0<=2*K1)) (dn (G:0<=K1-w r) (G:0<=2*K1)) Y;simp only[smul_eq_mul] at h3;rwa[(Y:(K1+w r)/(2*K1)*(s*t*K1)+(K1-w r)/(2*K1)*-(s*t*K1)=s*t*w r)] at h3)).trans_eq (by rw[sA,<-Sm,<-Sm,<-sD,<-sD,sA,hm,sS,sC,cR,nM,hm,add_zero,sub_zero,cosh_eq];exact Y)).trans (cosh_le_exp_half_sq (s*t*K1))
     let Sp:=∑y∈N P,exp ((s*t)*dF x y);have hS:0<Sp:=sum_pos (λ_ _=>D) ⟨0,rM p1⟩;have h1:=ll hM (by positivity);rw[log_exp,one_div,lM (inv_ne_zero (o p1).ne') hS.ne',log_inv] at h1;have h2':=gib (N P) (λy=>J x y/Xm x) (λy=>exp ((s*t)*dF x y)/Sp) λy _=>⟨dn (P0 hN) h2.le,D,λe=>absurd e D⟩;rw[Z λy _=>by rw[lD (exp_pos _).ne' hS.ne',log_exp,mD],sS,<-Sm,<-sD,<-sD,jY p1 x,dS h2.ne',oM,dS hS.ne'] at h2';have h3:=i (show ∑y∈N P,J x y/Xm x*((s*t)*dF x y)<=D1 x+M0 by dsimp[D1,Y1,O];linarith[h1,h2']) h2.le;rw[mS,Z λy _=>(Y:Xm x*(J x y/Xm x*((s*t)*dF x y))=s*(t*(J x y*dF x y))),<-mS,<-mS] at h3;exact h3
  have:=sl λx (_:x∈univ)=>hx x;rw[<-mS,<-mS] at this;simp_rw[mul_add,sA,<-Sm] at this;dsimp[Xm] at this hD;rw[sX hN,oM] at this;dsimp[W];linarith[this,hD]
 have hA:t*|W|<=1+u+M0:=by rw[<-ap ht,<-aM,abs_le];exact ⟨by linarith[hb (-1) nA],by linarith[hb 1 nA]⟩
 refine l0 (hA.trans ?_) ht;let R0:=e^3/(200*10^9*a)*T0;have g1:1<=R0:=(by rw[ld];linarith:1<=5*10^8/e).trans ((Y:5*10^8/e=e^3/(200*10^9*a)*(10^20*(a:R)/e^4))▸i hI);have g2:u<=R0:=mr (by have:=pow_le_pow_of_le_one h0.le h1 (Q:3<=5);gcongr;norm_num);have g3:M0<=R0:=by
  dsimp[M0,R0];rw[(by dsimp[t,B];exact Y:t*(2*B)=4*e/10^5)]
  calc _<=(e/(250*a)*T0)*(4*e/10^5)^2/2:=by gcongr
  _=(16/5/10^12)*(e^3*T0/a):=K
  _<=(5/10^12)*(e^3*T0/a):=by gcongr;norm_num
  _=_:=K
 linarith[g1,g2,g3,(D:0<R0),(by dsimp[t,R0];ring:t*(e/60*T0)=10/3*R0)]
lemma ly (hP:1<=P)(hM:P<=M)(hN:M<L)(hZ:4*(P:R)^2+2*O P+2<=T M L):O P-HY M L P<=1:=by
 have p1:=o hP;have zp:=Zp hN
 suffices ∀y∈N P,mY M L P y<=2/(P:R) by
  have h1:=sl λy hy=>show mY M L P y*(O P-log 2)<=nl (mY M L P y) by rcases el (show 0<=mY M L P y from P0 hN) with z|hp;simp[nl,<-z];have q1:=ll (this y hy);rw[lD] at q1;dsimp[nl,negMulLog];nlinarith
  rw[<-Sm,sY hP hN,oM] at h1;dsimp[HY,V];linarith[lT]
 intro y hy;let g n:=if n%P=0 then (1:R) else 0;rw[(by dsimp[mY,lP,g];congr 1;funext n;have h1:n%P=y<->(n+(P-y))%P=0:=⟨λh=>Nat.mod_eq_zero_of_dvd ⟨n/P+1,by have:=div_add_mod n P;have:=mR hy;rw[mul_add,Mo];omega⟩,λh=>by have:n%P=y%P:=ModEq.add_right_cancel' (P-y) (by dsimp[ModEq];rw[h,Nat.add_sub_of_le (mR hy).le,Nat.mod_self]);rwa[me (mR hy)] at this⟩;simp[h1]:mY M L P y=l M L λn=>g (n+(P-y)))];have s2:=(Sh (h:=P-y) hN g λ_=>by dsimp[g];split_ifs<;>norm_num).trans (dr (by linarith[E (by have:=mR hy;omega:P-y<=P)]:4*((P-y:ℕ):R)<=4*(P:R)));have d2:=Dl hP hM hN (λ_=>1) (λ_=>nA);rw[Ec hN,Mo] at d2;have h2:=(dr hZ).trans_eq (Y:T M L/((P:R)*T M L)=1/(P:R));rw[(Y:(4*(P:R)^2+2*O P+2)/((P:R)*T M L)=4*(P:R)/T M L+(2*O P+2)/((P:R)*T M L))] at h2;linarith[(abs_le.1 s2).2,(abs_le.1 d2).2,(K:1/(P:R)+1/(P:R)=2/(P:R))]
lemma df (hH:1<=H)(q:ℤ):∑r∈N H,eC ((q:R)*r/H)=if (H:ℤ)∣q then (H:C) else 0:=by
 let z:C:=eC ((q:R)/H);have hp (r:ℕ):eC ((q:R)*r/H)=z^r:=by induction r with | zero=>simp[eC,eChar] | succ r ih=>rw[pow_succ,<-ih,<-eChar_add];congr 1;push_cast;ring
 simp_rw[hp];have Hn:(H:R)≠0:=cast_ne_zero.2 Q;split_ifs with hd
 . rcases hd with ⟨k,rfl⟩;simp[(by dsimp[z];rw[(by push_cast;exact Y:(((H:ℤ)*k:ℤ):R)/H=k)];exact eChar_int k:z=1)]
 . have hn:z≠1:=λh1=>by obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.1 h1;have:(((q:R)/H:R):C)=(k:C):=mul_right_cancel₀ (by simp[pi_ne_zero,Complex.I_ne_zero]:2*(Real.pi:C)*Complex.I≠0) (by linear_combination hk);have:=ofReal_injective (by simpa using this:(((q:R)/H:R):C)=((k:R):C));exact hd ⟨k,by exact_mod_cast (by rw[div_eq_iff Hn] at this;linarith:(q:R)=(H:R)*k)⟩
   rw[geom_sum_eq hn,<-hp H,(Y:(q:R)*H/H=q)];simp[eChar_int]
lemma g2 (H n x:ℕ):((‖gH H n x‖^2:R):C)=1/((H:C)*H)*∑r1∈N H,∑r2∈N H,lc (n+r1+1)*lc (n+r2+1)*eC ((((r2:ℤ)-r1:ℤ):R)*x/H):=by rw[ofReal_pow,<-mul_conj',<-star_def];dsimp[gH,lc,eC];simp only[map_mul,map_div₀,map_one,map_natCast,map_sum,map_intCast];simp_rw[<-star_def,<-eChar_neg];rw[(by intros;ring:∀u v:C,(1/(H:C)*u)*(1/(H:C)*v)=1/((H:C)*H)*(u*v)),sum_mul_sum];congr 1;exact Z λr1 _=>Z λr2 _=>by rw[e2];congr 2;push_cast;ring
lemma s2 (hH:1<=H)(n:ℕ):∑x∈N H,‖gH H n x‖^2<=1:=by
 have Hn:(H:C)≠0:=cast_ne_zero.2 Q;have hC:((∑x∈N H,‖gH H n x‖^2:R):C)=1/(H:C)*∑r∈N H,lc (n+r+1)*lc (n+r+1):=by rw[ofReal_sum];simp_rw[g2];rw[<-mS,sM,Z λr1 h1=>by rw[sM,Z λr2 h2=>by rw[<-mS,df hH,if_congr (⟨λhd=>by have:=z0 (Q:(0:ℤ)<H) (by rw[abs_lt];have:=mR h1;have:=mR h2;constructor<;>omega) hd;omega,λe=>e▸by simp⟩:((H:ℤ)∣(r2:ℤ)-r1)<->r1=r2) rfl rfl],sum_eq_single r1 (λ_ _ h=>by simp[h.symm]) (λh=>absurd h1 h),if_pos rfl],<-Sm];field_simp
 rw[ofReal_injective (hC.trans (by push_cast;congr 1;exact Z λ_ _=>K:1/(H:C)*∑r∈N H,lc (n+r+1)*lc (n+r+1)=((1/(H:R)*∑r∈N H,(lr (n+r+1))^2:R):C)))];exact (i (sm λr _=>by rw[<-sq_abs];exact pow_le_one₀ D (la _))).trans_eq (by simp[inv_mul_cancel₀ (o hH).ne'])
lemma cm (ok:Ok a H e)(n:ℕ):|dA a e H n|<=(e/250+e/300)*I H+64*I H*∑x∈xi a e H,‖gH H n x‖:=by
 obtain ⟨H0,Hp,lH⟩:=oK ok;obtain ⟨_,_,hM,_,_,hc,_,hP⟩:=pw ok;obtain ⟨ha,h0,h1,_⟩:=ok;let S:=Pw a e H;let g x:=‖gH H n x‖;let f (x:ℕ):=sH a e H (-((a:R)*x/H));have Hn:(H:C)≠0:=cast_ne_zero.2 Q;have H1:1<=H:=Q;let W:R:=∑p∈S,1/(p:R)*∑r∈N H,lr (n+r+1)*lr (n+(r+p*a)%H+1);have h2:|dA a e H n-W|<=e/250*I H:=by dsimp[dA,aF,W];rw[<-sS];refine (sb λp hp=>?_).trans ((mr hc (nn a)).trans_eq Y);have p0:=(fl hp).2.pos;have hl:=pa ha h1 hM hp;rw[<-sum_range_add_sum_Ico _ (Nat.sub_le H (p*a)),Z λj hj=>(by have:=mR hj;rw[bx Q,bx Q,me Q]:bX H (Xp H n) j*bX H (Xp H n) (j+p*a)=lr (n+j+1)*lr (n+(j+p*a)%H+1)),<-mD,sub_add_cancel_left,aM,ap,abs_neg];exact (i ((sb λr _=>v2 ..).trans_eq (by rw[Nat.card_Ico,Mo,Nat.sub_sub_self hl,cast_mul]))).trans_eq Y
 have h3:(W:C)=(H:C)*∑x∈N H,((g x^2:R):C)*f x:=by
  symm;dsimp[g,f];simp_rw[g2,sH];rw[Z λx _=>mA ..,<-mS,<-mA,(Y:(H:C)*(1/((H:C)*H))=1/(H:C)),Z λx _=>mS ..,sM,mS];dsimp[W,S];push_cast;refine Z λp _=>?_;simp_rw[Sm];rw[sM];rw[Z λr1 _=>by rw[sM,Z λr2 h2=>by have hi:(H:ℤ)∣(r2:ℤ)-r1-((p*a:ℕ):ℤ)<->r2=(r1+p*a)%H:=(by rw[sub_sub,<-cast_add,Int.dvd_iff_emod_eq_zero,<-Int.emod_eq_emod_iff_emod_sub_eq_zero,<-Int.natCast_emod,<-Int.natCast_emod,Nat.cast_inj,me (mR h2)]);rw[Z λx _=>by rw[e2,(by push_cast;ring:((r2:R)-r1)*x/H+-((a:R)*x/H)*p=(((r2:ℤ)-r1-((p*a:ℕ):ℤ):ℤ):R)*x/H)],<-mS,df H1,if_congr hi rfl rfl],sum_eq_single ((r1+p*a)%H) (λ_ _ h=>by simp[h]) (λh=>absurd (rM (mod_lt _ H1)) h),if_pos rfl],<-Sm,<-Sm];field_simp
 have h4 x:‖f x‖<=64/O H:=((norm_sum_le ..).trans (sm (a:=16000*(a:R)/(e*H)) λp hp=>by rw[norm_mul,norm_div,norm_one,cN,norm_eChar,Mo];have:=(fl hp).2.pos;exact (Y:1/(p:R)=((H:R)/p)/H)▸(dr (hP p hp)).trans_eq K)).trans ((mr hc).trans_eq Y);have h5:|W|<=e/300*I H+64*I H*∑x∈xi a e H,g x:=by
  rw[<-Real.norm_eq_abs,<-norm_real,h3,norm_mul,cN];have t1:=(norm_sum_le (N H) (λx=>((g x^2:R):C)*f x)).trans (sl λ_ _=>by rw[norm_mul,norm_real,norm_eq_abs,ao]);have t2:∑x∈N H,g x^2*‖f x‖<=e/300/O H*∑x∈N H,g x^2+64/O H*∑x∈xi a e H,g x:=by
   rw[mS,mS];dsimp[xi];rw[sF,<-sA];refine sl λx hx=>?_;by_cases hm:e/300/O H<=‖f x‖
   . rw[if_pos hm];have g0:=norm_nonneg (gH H n x);have:g x^2<=1:=(single_le_sum (λ_ _=>sn _) hx).trans (s2 H1 n);have:g x<=1:=(by nlinarith);linarith[mul_le_mul (by nlinarith:g x^2<=g x) (h4 x) (norm_nonneg _) g0,(D:0<=e/300/O H*g x^2)]
   . rw[if_neg hm,add_zero];exact (i (not_le.1 hm).le (sn _)).trans_eq (mC ..)
  linarith[i (t1.trans t2) Hp.le,(i (i (s2 H1 n) (D:0<=e/300/O H)) Hp.le).trans_eq (K:(H:R)*(e/300/O H*1)=e/300*I H),(K:(H:R)*(64/O H*∑x∈xi a e H,g x)=64*I H*∑x∈xi a e H,g x)]
 dsimp[g] at h5;have:=abs_add_le (dA a e H n-W) W;rw[sub_add_cancel] at this;rw[add_mul];linarith
lemma cx (ok:Ok a H e):((xi a e H).card:R)<=10^34*(a:R)/e^5:=by
 obtain ⟨H0,Hp,lH⟩:=oK ok;obtain ⟨_,h8,hM,hh,h3,_,_,_⟩:=pw ok;obtain ⟨ha,h0,h1,_⟩:=ok;let S:=Pw a e H;let M:=Ms a e H;let f (x:ℕ):=sH a e H (-((a:R)*x/H));let Q1:=S×ˢS×ˢS×ˢS;let s (q:ℕ×ℕ×ℕ×ℕ):ℤ:=(q.1:ℤ)+q.2.1-q.2.2.1-q.2.2.2;let w (q:ℕ×ℕ×ℕ×ℕ):C:=1/((q.1:C)*q.2.1*q.2.2.1*q.2.2.2);have Mp:=o (n:=M);let R0:=Q1.filter λq=>s q=0;have H1:1<=H:=Q;have h4:∑x∈N H,‖f x‖^4<=(H:R)*(256/(M:R)^4)*R0.card:=by
  have hC:((∑x∈N H,‖f x‖^4:R):C)=(H:C)*∑q∈R0,w q:=by
   rw[ofReal_sum,Z λx _=>(by rw[(by rw[(K:‖f x‖^4=(‖f x‖^2)^2),ofReal_pow,ofReal_pow,<-mul_conj',<-star_def];ring:((‖f x‖^4:R):C)=f x*f x*star (f x)*star (f x))];dsimp[f,sH,Q1];simp only[map_sum,map_mul,map_div₀,map_one,map_natCast];simp_rw[<-star_def,<-eChar_neg];simp only[sP,Sm,mS];exact Z λp1 _=>Z λp2 _=>Z λp3 _=>Z λp4 _=>by dsimp[w,s];rw[e2,e2,e2];congr 1;ring;congr 1;push_cast;ring:((‖f x‖^4:R):C)=∑q∈Q1,w q*eC ((((a:ℤ)*s q:ℤ):R)*x/H)),sM,mS];have h2:2*a*M<H:=by have:=i hM (D:0<=2*(a:R));rw[(Y:2*(a:R)*(e/(2000*a)*H)=e/1000*H)] at this;exact_mod_cast (by nlinarith:2*(a:R)*M<H)
   rw[Z λq hq=>by rw[<-mS,df H1,if_congr (⟨λhd=>by simp[Q1,S,Pw] at hq;have hlt:|(a:ℤ)*s q|<H:=(by rw[aM,abs_of_nonneg (Int.natCast_nonneg a)];have:|s q|<=2*(M:ℤ):=(by dsimp[s,M];rw[abs_le];constructor<;>omega);have:=(by exact_mod_cast h2:(2*a*M:ℤ)<H);nlinarith);exact (mul_eq_zero.1 (z0 Q hlt hd)).resolve_left Q,λhz=>by rw[hz,mul_zero];exact dvd_zero _⟩:((H:ℤ)∣(a:ℤ)*s q)<->s q=0) rfl rfl]];dsimp[R0];rw[sF];exact Z λ_ _=>by split_ifs<;>ring
  rw[ofReal_injective (hC.trans (by dsimp[w];push_cast;rfl:(H:C)*∑q∈R0,w q=(((H:R)*∑q∈R0,1/((q.1:R)*q.2.1*q.2.2.1*q.2.2.2):R):C)))];refine (i (sm (a:=256/(M:R)^4) λq hq=>?_)).trans_eq K;have hm:=(fl hq).1;simp[Q1,mem_product] at hm;let m:=(M:R)/4;have m0:0 < m:=D;have g {p}(h:p∈S):m<=p:=(g4 (io (fl h).1).1).le;exact (od D (by rw[(K:m^4=m*m*m*m)];have:=g hm.1;have:=g hm.2.1;have:=g hm.2.2.1;have:=g hm.2.2.2;gcongr:m^4<=(q.1:R)*q.2.1*q.2.2.1*q.2.2.2)).trans_eq (by dsimp[m];ring)
 have hL:=h3.trans (ll (E (ds M 4)) (o (n:=M/4)));have e6:exp 6<=3^6:=by have:=pow_le_pow_left₀ D (by linarith[exp_one_lt_d9]:exp 1<=3) 6;rwa[<-exp_nat_mul,Mo] at this
 have m2:(H:R)/M<=4000*(a:R)/e:=(dl).2 ((Y:(H:R)=4000*(a:R)/e*(e/(4000*a)*H))▸i hh);have h5:=calc ∑x∈N H,‖f x‖^4<=(H:R)*(256/(M:R)^4)*(2*10^12*exp 6*(M:R)^3/(O M)^4):=h4.trans (i (EDP.M02b.card_four_primes_linear_eq_le (M:=M) Q 0))
  _=512*10^12*exp 6*((H:R)/M)/(O M)^4:=Y
  _<=512*10^12*3^6*(4000*(a:R)/e)/((1/4*O H)^4):=by have:=(D:0<1/4*O H);gcongr
  _=(512*10^12*3^6*4000*256)*((a:R)/e)/(O H)^4:=K
  _<=10^24*((a:R)/e)/(O H)^4:=by gcongr;norm_num
 let v:=(e/300/O H)^4;have v0:0<v:=D;have h6:=((by rw[sC,nM]:((xi a e H).card:R)*v=∑_∈xi a e H,v)▸sl λx hx=>pow_le_pow_left₀ D (fl hx).2 4).trans (ss (filter_subset _ _) λ_ _ _=>D);exact (((ld).2 (h6.trans h5)).trans_eq (by dsimp[v];exact Y:10^24*((a:R)/e)/(O H)^4/v=(10^24*300^4:R)*a/e^5)).trans (by gcongr;norm_num)
lemma my (hM:1<=M)(hN:M<L)(hd:0<d)(g:ℕ->R)(hg:∀n,0<=g n)(hr:log ((L:R)/M)<=2*T M L)(Z1:1<=T M L)(hm:∀X0:ℕ,M<=X0->1/(X0:R)*∑n∈Ioc X0 (2*X0),g n<=d):l M L g<=5*d:=by
 have h1 (k:ℕ):∑n∈Ioc M (M*2^k),g n/n<=(k:R)*d:=by
  induction k with
  | zero=>simp
  | succ k ih=>let X0:=M*2^k;have hX:M<=X0:=mL M (pow_pos nA k);rw[(K:M*2^(k+1)=2*X0),<-Ioc_union_Ioc_eq_Ioc hX Q,sum_union (disjoint_left.2 λ_ a b=>by have:=io a;have:=io b;omega)];have h2:=((sl λn hn=>(by rw[one_div_mul_eq_div];have:=hg n;have:=E (io hn).1.le;have:=o (n:=X0);gcongr:g n/n<=1/(X0:R)*g n)).trans_eq (mS ..).symm).trans (hm X0 hX);push_cast;linarith
 let k0:=Nat.log 2 (L/M);have hs:=(ss (Ioc_subset_Ioc_right ((lt_mul_div_succ L hM).le.trans (Nat.mul_le_mul_left M (Nat.lt_pow_succ_log_self (nA:1<2) (L/M))))) λ_ _ _=>dn (hg _) (nn _)).trans (h1 (k0+1));have hK:(k0:R)<=2*log ((L:R)/M):=by have h2:(2:R)^k0<=(L:R)/M:=(by exact_mod_cast Nat.pow_log_le_self 2 (by have:=Nat.div_pos hN.le hM;omega):(2:R)^k0<=((L/M:ℕ):R)).trans ((ld).2 (by exact_mod_cast div_mul_le_self L M));have h:=ll h2;rw[log_pow] at h;nlinarith[l2,nn k0]
 dsimp[l];rw[dl (Zp hN)];push_cast at hs;nlinarith
end
theorem log_chowla_two_point (a : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
 classical
 rw[Metric.tendsto_atTop];intro e1 he;let e:=min e1 1;have h0:0<e:=lt_min he D;have h1:e<=1:=min_le_right _ _;let dm:=e^6/(10^40*a);have hd:0<dm:=D;obtain ⟨H1,_,hM⟩:=EDP.M05c.liouville_mrt_exp_sum dm hd;let de:=e^5/(10^25*a);have d0:0<de:=D;have d1:de<=1:=(div_le_one D).2 (by nlinarith[m1 ha,pow_le_one₀ (n:=5) h0.le h1]);let C0:=10^20*(a:R)/e^4;let H0:=H1+⌈(2*C0)^2⌉₊;have hh:(2*C0)^2<=H0:=(cL _).trans (E (Nat.le_add_left _ H1));have hb:(10^10*(a:R)/e)^2<=H0:=(by have:e^4<=e:=(by simpa using pow_le_pow_of_le_one h0.le h1 (Q:1<=4));dsimp[C0];rw[<-m0,<-mA];gcongr;norm_num:(10^10*(a:R)/e)^2<=(2*C0)^2).trans hh;have h9:10<=H0:=by have:=(oK ⟨ha,h0,h1,hb⟩).1;omega
 let S:=sQ H0 de;let J:=nJ H0 de;let Hm:=S J;have hm:=Qm h9 d0 d1;have m0:10<=Hm:=h9.trans (hm (zL J));choose X0 hX using λj=>hM (S j) ((Nat.le_add_right ..).trans (hm (zL j)));let Xm:=(N J).sup X0;let M:=Hm+⌈exp Hm⌉₊+Xm+2;have Mp:=o (n:=M);let T1:=1000*(Hm:R)^2*(O Hm+10)/e;let T2:=4*(exp Hm)^2+2*Hm+2;let T3:=((8*(2:R)^Hm*exp Hm*O Hm)/de)^2*(4*Hm);let T4:=8*(M:R)/e;let A:=T1 ⊔ T2 ⊔ T3 ⊔ T4;refine ⟨M+1+⌈((M:R)+1)*exp A⌉₊,λL hN=>?_⟩;rw[dist_eq,sub_zero];by_contra hg;push Not at hg;have h2:=(min_le_left e1 1).trans hg;have Np:=o (n:=L);have lN:=pL (n:=L);let z:=T M L;let v:=l M L;let g n:=lr n*lr (n+a);have hL:M<L:=Q;have m1':0<(M:R)+1:=by linarith only[Mp]
 have hA:A<=z:=((log_exp A).symm.trans_le (ll ((ld m1').2 (by linarith only[(cL _).trans (E (Q:⌈((M:R)+1)*exp A⌉₊<=L))])) (exp_pos _))).trans (Zg hL);simp only[A,sup_le_iff] at hA;obtain ⟨⟨⟨t1,t2⟩,t3⟩,t4⟩:=hA;have Z1:10<=z:=by dsimp[T2] at t2;have m:(10:R)<=Hm:=(by exact_mod_cast m0);linarith only[m,t2,sn (exp Hm)]
 have zp:0<z:=by linarith only[Z1]
 have ZN:z<=O L:=(sum_inv_Ioc_le_log Q hL.le).trans (ll (div_le_self (nn L) (m1 (n:=M))) (div_pos Np Mp));have hc:3/4*e<=|v g|:=by
  let S0:=∑n∈Icc 1 M,g n/n;have hd:|S0|<=M:=(sb λn hn=>by rw[aD,ao (nn n)];exact (div_le_self (abs_nonneg _) (m1 (mem_Icc.1 hn).1)).trans (v2 ..)).trans_eq (by simp);have hs:(M:R)<=e/4*O L:=by have:=t4.trans ZN;dsimp[T4] at this;rw[dl h0] at this;linarith only[this]
  rw[aD,ap lN,ld lN] at h2;change e*O L<=|∑n∈Icc 1 L,g n/n| at h2;rw[(by ext;simp;omega:Icc 1 L=Icc 1 M∪Ioc M L),sum_union (disjoint_left.2 λ_ f1 f2=>by have:=mem_Icc.1 f1;have:=io f2;omega),((md zp.ne').symm:∑n∈Ioc M L,g n/n=z*v g)] at h2;have ht:=abs_add_le S0 (z*v g);rw[aM,ap zp] at ht;change e*O L<=|S0+z*v g| at h2;exact l0 (by rw[mC];linarith only[h2,ht,hd,hs,i ZN (D:0<=3/4*e)]) zp
 obtain ⟨j,hj,hMI⟩:=ed ⟨ha,h0,h1,hb⟩ d0 d1 hL t3;let H:=S j;let P:=Pp a e H;have hg:H0<=H:=hm (zL j);have hl:H<=Hm:=hm hj.le;have ok:Ok a H e:=⟨ha,h0,h1,hb.trans (E hg)⟩;have Hp:=o (n:=H);have lH:=pL (n:=H);have hp:=(pw ok).1;have Pe:(P:R)<=exp Hm:=(exp_log (o P2)).symm.trans_le (exp_le_exp.2 (hp.trans (E hl)));let D0:=v (dA a e H);let V0:=((xi a e H).card:R)*(5*dm);have lb:e/60*I H<=|D0|:=by linarith only[pc ok Q hL hc ((by dsimp[T1];have:=ll (E hl) Hp;have:=E hl;gcongr:1000*(H:R)^2*(O H+10)/e<=T1).trans t1),dc ok (by change C0<=I H;have h:=l1 (sqrt_pos.2 Hp);rw[log_sqrt Hp.le] at h;rw[ld lH];nlinarith only[h,le_sqrt_of_sq_le (hh.trans (E hg)),ms Hp.le,s0 H,(D:0<=C0)]) hL (ly P2 (by exact_mod_cast Pe.trans ((cL _).trans (E (Q:⌈exp Hm⌉₊<=M)))) hL ((by dsimp[T2];have:=hp.trans (E hl);gcongr:4*(P:R)^2+2*O P+2<=T2).trans t2)) hMI,abs_sub_abs_le_abs_sub (v (tF a e H)) D0]
 have u1:=(by dsimp[D0,v,l];rw[aD,ap zp];exact dr (ab.trans_eq (Z λn _=>by rw[aD,ao (nn n)])) zp.le:|D0|<=v λn=>|dA a e H n|).trans (Em hL λn _=>cm ok n);rw[El hL,Es] at u1;have u2:=sm (s:=xi a e H) (a:=5*dm) λx _=>my Q hL hd (λn=>‖gH H n x‖) (λ_=>norm_nonneg _) (by have f1:=ll (by rw[mul_div_assoc',div_le_div_iff₀ Mp m1'];nlinarith only[m1 (n:=M),Np,Mp]:(L:R)/M<=2*(((L:R)+1)/((M:R)+1))) (div_pos Np Mp);rw[lM two_ne_zero (div_pos (by linarith only[Np]) m1').ne'] at f1;linarith only[f1,lT,Zg hL,Z1]) (by linarith only[Z1]) λX1 hx=>by
  have nI n:‖gH H n x‖=‖1/(H:R)*∑j∈Icc 1 H,lc (n+j)*eC ((-((x:R)/H))*j)‖:=by dsimp[gH];rw[(by rw[(by ext;simp:Icc 1 H=Ico 1 (H+1)),sum_Ico_eq_sum_range,Nat.add_sub_cancel,mS];exact Z λr _=>by rw[(Q:n+(1+r)=n+r+1),<-mA,mC (eC _),mA,<-eChar_add];congr 2;push_cast;ring:∑j∈Icc 1 H,lc (n+j)*eC ((-((x:R)/H))*j)=eC (-((x:R)/H))*∑r∈N H,lc (n+r+1)*eC (-((r:R)*x/H)))];simp[norm_eChar]
  simp_rw[nI];exact hX j X1 (((le_sup (f:=X0) (rM hj)).trans (Q:Xm<=M)).trans hx) _
 have u3:64*V0<=e/1000:=calc _<=64*(10^34*(a:R)/e^5*(5*dm)):=by dsimp[V0];gcongr;exact cx ok
  _=320/10^6*e:=by dsimp[dm];field_simp[h0.ne',(o ha).ne'];ring
  _<=e/1000:=by linarith only[h0]
 have hI:0<=I H:=dn Hp.le lH.le;have ub:|D0|<=(e/250+e/300+e/1000)*I H:=by linarith only[u1.trans (add_le_add le_rfl (i u2 (mul_nonneg (nA:(0:R)<=64) hI))),mr u3 hI,(K:64*I H*V0=64*V0*I H)]
 nlinarith only[lb,ub,mul_pos h0 (div_pos Hp lH)]
end
end EDP.M06
end
theorem OMA.solution : type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point :=
 EDP.M06.log_chowla_two_point
