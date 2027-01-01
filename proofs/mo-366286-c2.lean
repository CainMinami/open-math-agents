import OMAStatements.S_mo_366286_c2

/-! The regular fraction lemmas below are adapted from the OMA proof of
mo-366286 (upstream f2d2c30154). Here we apply them directly to products
of linear factors, including unreduced presentations. -/

open Polynomial
noncomputable section
namespace OMA.S_mo_366286_c2

def holds (a b : ℂˣ) (r : Row) := a^r.m * b^r.n = r.w

lemma pivot_dvd (rs : List Row) : ∀ r ∈ rs, (pivot rs).m ∣ r.m := by
  induction rs with
  | nil => simp
  | cons q qs ih =>
    intro r hr
    simp only [pivot]
    rcases List.mem_cons.mp hr with rfl | h
    · exact Int.gcd_dvd_left ..
    · exact dvd_trans (Int.gcd_dvd_right ..) (ih r h)

lemma pivot_holds (a b : ℂˣ) (rs : List Row) (h : ∀ r ∈ rs, holds a b r) :
    holds a b (pivot rs) := by
  induction rs with
  | nil => simp [holds,pivot]
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := List.forall_mem_cons.mp h
    have hp := ih ht
    unfold holds at *
    simp only [pivot, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, ← hr, ← hp, mul_zpow]
    ac_rfl

lemma elim_iff (a b : ℂˣ) (rs : List Row) :
    (∀ r ∈ rs, holds a b r) ↔ holds a b (pivot rs) ∧
      ∀ r ∈ nextRows rs, holds b 1 r := by
  have step (hp : holds a b (pivot rs)) (r : Row) (hr : r ∈ rs) :
      holds b 1 (reduce (pivot rs) r) ↔ holds a b r := by
    have hk : (pivot rs).m * (r.m / (pivot rs).m) = r.m := by
      rw [mul_comm, Int.ediv_mul_cancel (pivot_dvd rs r hr)]
    unfold holds at *
    simp only [reduce,one_zpow,mul_one,← hp,zpow_sub,mul_zpow,← zpow_mul,hk]
    rw [← div_eq_mul_inv, ← div_div, div_left_inj]
    constructor
    · intro e
      rw [e,mul_comm,div_mul_cancel]
    · intro e
      rw [← e,mul_comm (a^r.m),mul_div_cancel_right]
  simp only [nextRows,List.forall_mem_map]
  exact ⟨fun h => ⟨pivot_holds a b rs h,fun r hr =>
    (step (pivot_holds a b rs h) r hr).mpr (h r hr)⟩,
    fun h r hr => (step h.1 r hr).mp (h.2 r hr)⟩

lemma triangular (a b : ℂˣ) (rs : List Row) :
    (∀ r ∈ rs, holds a b r) ↔ compatible rs ∧ parameters rs a b := by
  rw [elim_iff,elim_iff b 1]
  simp only [compatible,parameters,holds,one_zpow,mul_one]
  simp only [eq_comm (a := (1 : ℂˣ))]
  constructor
  · rintro ⟨ha,hb,h⟩
    exact ⟨h,hb,by rw [← ha,mul_div_cancel_right]⟩
  · rintro ⟨h,hb,ha⟩
    exact ⟨by rw [ha,div_mul_cancel],hb,h⟩

lemma pivot_zero (rs : List Row) :
    (pivot rs).m = 0 → (pivot rs).n = 0 ∧ (pivot rs).w = 1 := by
  induction rs with
  | nil => simp [pivot]
  | cons r rs ih =>
    simp only [pivot, Int.natCast_eq_zero, Int.gcd_eq_zero_iff]
    rintro ⟨h,k⟩
    simpa [h,k,Int.gcdA,Int.gcdB] using ih k

lemma pivot_root (rs : List Row) (b : ℂˣ) :
    ∃ a : ℂˣ, a^(pivot rs).m = (pivot rs).w / b^(pivot rs).n := by
  by_cases h : (pivot rs).m = 0
  · obtain ⟨hn,hw⟩ := pivot_zero rs h
    exact ⟨1,by simp [hn,hw]⟩
  have hpos : 0 < (pivot rs).m := by
    have hn : 0 ≤ (pivot rs).m := by cases rs <;> simp [pivot]
    omega
  let w := (pivot rs).w / b^(pivot rs).n
  have ht : 0 < (pivot rs).m.toNat := by omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) ht
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow ht.ne'] at hz
    exact w.ne_zero hz.symm
  refine ⟨Units.mk0 z hn,?_⟩
  conv_lhs => rw [show (pivot rs).m = ((pivot rs).m.toNat : ℤ) by omega,zpow_natCast]
  exact Units.ext hz

lemma get_params (rs : List Row) : ∃ a b, parameters rs a b := by
  obtain ⟨b,hb⟩ := pivot_root (nextRows rs) 1
  obtain ⟨a,ha⟩ := pivot_root rs b
  exact ⟨a,b,by simpa using hb,ha⟩
abbrev emb (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p

def RepresentsAt (x : ℂ) (f : RatFunc ℂ) (u : ℂ) : Prop :=
  ∃ p q : ℂ[X], p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ f=emb p/emb q ∧ u=p.eval x/q.eval x

lemma RepresentsAt.eval {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) :
    RatFunc.eval (RingHom.id ℂ) x f = u := by
  obtain ⟨p,q,hp,hq,hf,rfl⟩ := h
  have hq' : q ≠0 := fun he => hq (by simp [he])
  have hd : f.denom ∣ q := (RatFunc.denom_dvd hq').mpr ⟨p,hf⟩
  have hd' : f.denom.eval x ≠ 0 := by
    obtain ⟨r,hr⟩ := hd
    exact fun he => hq (by rw [hr,Polynomial.eval_mul,he,zero_mul])
  have heq := congrArg (fun r : ℂ[X] => r.eval x)
    ((RatFunc.num_mul_eq_mul_denom_iff hq').mpr hf)
  simp only [Polynomial.eval_mul] at heq
  simpa [RatFunc.eval] using (div_eq_div_iff hd' hq).mpr heq

lemma RepresentsAt.mul {x u v : ℂ} {f g : RatFunc ℂ}
    (h : RepresentsAt x f u) (k : RepresentsAt x g v) : RepresentsAt x (f*g) (u*v) := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl,rfl⟩ := k
  exact ⟨p*r,q*s,by simpa only [Polynomial.eval_mul] using mul_ne_zero hp hr,
    by simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs,
    by simp [emb,div_mul_div_comm], by simp [div_mul_div_comm]⟩

lemma RepresentsAt.inv {x u : ℂ} {f : RatFunc ℂ}
    (h : RepresentsAt x f u) : RepresentsAt x f⁻¹ u⁻¹ := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  exact ⟨q,p,hq,hp,by simp, by simp⟩

lemma represents_one (x : ℂ) : RepresentsAt x 1 1 :=
  ⟨1,1,by simp,by simp,by simp [emb],by simp⟩

lemma RepresentsAt.pow {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) (n : ℕ) :
    RepresentsAt x (f^n) (u^n) := by
  induction n with
  | zero => simpa using represents_one x
  | succ k ih => simpa [pow_succ] using ih.mul h

lemma RepresentsAt.zpow {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) (n : ℤ) :
    RepresentsAt x (f^n) (u^n) := by
  cases n with
  | ofNat k => simpa using h.pow k
  | negSucc k => simpa using (h.pow (k+1)).inv

lemma poly_cons (y : ℂ) (l : List ℂ) : poly (y :: l) = (X-C y)*poly l := by
  simp [poly]

lemma poly_ne (l : List ℂ) : poly l ≠ 0 := by
  induction l with
  | nil => simp [poly]
  | cons y l ih => rw [poly_cons]; exact mul_ne_zero (X_sub_C_ne_zero y) ih

lemma poly_mult (l : List ℂ) (x : ℂ) : (poly l).rootMultiplicity x = l.count x := by
  induction l with
  | nil => simp [poly]
  | cons y l ih =>
    rw [poly_cons,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero y) (poly_ne l)),
      rootMultiplicity_X_sub_C,ih,List.count_cons]
    by_cases h : x = y
    · simp [h,add_comm]
    · simp [h,Ne.symm h]

lemma num_ne (D : Data) (a : ℂˣ) : C (a:ℂ) * poly D.1 ≠ 0 :=
  mul_ne_zero (by simp) (poly_ne _)

lemma build_ne (D : Data) (a : ℂˣ) : build D a ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero (num_ne D a))
    (RatFunc.algebraMap_ne_zero (poly_ne _))

lemma build_ord (D : Data) (a : ℂˣ) (x : ℂ) : ord (build D a) x = weight D x := by
  have he := congrArg (fun p : ℂ[X] => p.rootMultiplicity x)
    ((RatFunc.num_mul_eq_mul_denom_iff (poly_ne D.2)).mpr
      (show build D a = emb (C (a:ℂ)*poly D.1) / emb (poly D.2) from rfl))
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero (build_ne D a)) (poly_ne _)),
    rootMultiplicity_mul (mul_ne_zero (num_ne D a) (build D a).denom_ne_zero),
    rootMultiplicity_mul (num_ne D a),rootMultiplicity_C,poly_mult,poly_mult] at he
  unfold ord weight
  omega

lemma split_poly (p : ℂ[X]) : p = C p.leadingCoeff * poly p.roots.toList := by
  unfold poly
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact (IsAlgClosed.splits p).eq_prod_roots

lemma complete_build (f : RatFunc ℂ) (hf : f ≠ 0) : ∃ D a, f = build D a := by
  refine ⟨(f.num.roots.toList,f.denom.roots.toList),
    Units.mk0 f.num.leadingCoeff (leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf)),?_⟩
  have hd := split_poly f.denom
  rw [f.monic_denom.leadingCoeff, map_one,one_mul] at hd
  change f = emb (C f.num.leadingCoeff * poly f.num.roots.toList) / emb (poly f.denom.roots.toList)
  rw [← split_poly f.num, ← hd]
  exact (RatFunc.num_div_denom f).symm

def t (x : ℂ) := emb (X-C x)

lemma t_ne (x : ℂ) : t x ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero x)

lemma rep_poly (x : ℂ) (l : List ℂ) :
    RepresentsAt x (emb (poly l) / t x ^ l.count x) ((l.map (gap x)).prod : ℂˣ).val := by
  induction l with
  | nil => simpa [poly,emb] using represents_one x
  | cons y l ih =>
    rw [poly_cons,List.count_cons,List.map_cons,List.prod_cons,Units.val_mul]
    by_cases h : x = y
    · subst y
      have e : emb ((X-C x)*poly l) = t x * emb (poly l) := map_mul _ _ _
      rw [e,if_pos (by simp),pow_succ',mul_div_mul_left _ _ (t_ne x)]
      simpa [gap] using ih
    · have hr : RepresentsAt x (emb (X-C y)) (gap x y).val := by
        refine ⟨X-C y,1,by simpa using sub_ne_zero.mpr h,by simp,by simp [emb],?_⟩
        simp [gap,h]
      simpa [emb,Ne.symm h,mul_div_assoc] using hr.mul ih

def reg (D : Data) (a : ℂˣ) (x : ℂ) := build D a / t x ^ weight D x

lemma rep_build (D : Data) (a : ℂˣ) (x : ℂ) :
    RepresentsAt x (reg D a x) (a * coeff D x).val := by
  have hc : RepresentsAt x (emb (C (a:ℂ))) (a:ℂ) :=
    ⟨C (a:ℂ),1,by simp,by simp,by simp [emb],by simp⟩
  have h := hc.mul ((rep_poly x D.1).mul (rep_poly x D.2).inv)
  unfold reg build weight
  rw [zpow_sub₀ (t_ne x),zpow_natCast,zpow_natCast,map_mul]
  simpa only [emb,coeff,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_inv_rev,
    inv_inv,mul_comm,mul_left_comm,mul_assoc] using h

lemma eval_ratio (D E : Data) (a b : ℂˣ) (x : ℂ) :
    RatFunc.eval (RingHom.id ℂ) x
      (build D a ^ weight E x / build E b ^ weight D x) =
      (((a * coeff D x)^weight E x / (b * coeff E x)^weight D x : ℂˣ) : ℂ) := by
  have he := (((rep_build D a x).zpow (weight E x)).mul
    ((rep_build E b x).zpow (weight D x)).inv).eval
  rw [←div_eq_mul_inv,←div_eq_mul_inv] at he
  unfold reg at he
  rw [div_zpow,div_zpow,←zpow_mul,←zpow_mul,mul_comm (weight D x) (weight E x),
    div_div_div_cancel_right₀ (zpow_ne_zero _ (t_ne x))] at he
  simpa using he

lemma signed (k : ℤ) (z : ℂˣ) :
    ((-1 : ℂ)^k * (z:ℂ) = 1 ∨ (-1 : ℂ)^k * (z:ℂ) = -1) ↔ z^2 = 1 := by
  have e : ((-1 : ℂ)^k * (z:ℂ))^2 = ((z^2 : ℂˣ) : ℂ) := by
    rw [mul_pow,← zpow_natCast,← zpow_mul,mul_comm k,zpow_mul]
    norm_num
  constructor
  · intro h
    apply Units.ext
    rw [← e]
    rcases h with h|h <;> rw [h] <;> norm_num
  · intro h
    rw [h,Units.val_one] at e
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (show ((-1 : ℂ)^k * (z:ℂ))^2 = (1:ℂ)^2 by simpa using e)

lemma row_equiv (a b c d : ℂˣ) (m n : ℤ) :
    ((a*c)^n / (b*d)^m)^2 = 1 ↔
    a^(2*n) * b^(-(2*m)) = (d^m / c^n)^2 := by
  have h : (a*c)^n / (b*d)^m = (a^n / b^m) / (d^m / c^n) := by
    simp only [mul_zpow,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm,mul_left_comm,mul_assoc]
  rw [h,div_pow,div_eq_one,div_pow,zpow_neg,← div_eq_mul_inv,
    mul_comm (2 : ℤ) n,mul_comm (2 : ℤ) m,zpow_mul,zpow_mul]
  norm_num

lemma all_rows (D E : Data) (a b : ℂˣ) :
    sourcePair (build D a) (build E b) ↔ ∀ r ∈ rows D E, holds a b r := by
  simp only [sourcePair,build_ord,eval_ratio,signed,row_equiv,rows,List.forall_mem_map,holds]
  constructor
  · exact fun h x _ => h x
  · intro h x
    by_cases hx : x ∈ D.1 ++ D.2 ++ E.1 ++ E.2
    · exact h x hx
    · simp only [List.mem_append,not_or] at hx
      simp [weight,List.count_eq_zero.mpr hx.1.1.1,List.count_eq_zero.mpr hx.1.1.2,
        List.count_eq_zero.mpr hx.1.2,List.count_eq_zero.mpr hx.2]

lemma classify (D E : Data) (a b : ℂˣ) :
    sourcePair (build D a) (build E b) ↔
      compatible (rows D E) ∧ parameters (rows D E) a b :=
  (all_rows D E a b).trans (triangular a b _)

end OMA.S_mo_366286_c2
open OMA.S_mo_366286_c2

theorem OMA.solution : type_of% @OMA.S_mo_366286_c2.main := by
  constructor
  · intro D E
    constructor
    · intro h
      obtain ⟨a,b,hp⟩ := get_params (rows D E)
      exact ⟨a,b,(classify D E a b).mpr ⟨h,hp⟩⟩
    · rintro ⟨a,b,h⟩
      exact ((classify D E a b).mp h).1
  · refine ⟨classify, ?_⟩
    intro f g
    constructor
    · rintro ⟨hf,hg,h⟩
      obtain ⟨D,a,rfl⟩ := complete_build f hf
      obtain ⟨E,b,rfl⟩ := complete_build g hg
      obtain ⟨hc,hp⟩ := (classify D E a b).mp h
      exact ⟨D,E,a,b,hc,hp,rfl,rfl⟩
    · rintro ⟨D,E,a,b,hc,hp,rfl,rfl⟩
      exact ⟨build_ne D a,build_ne E b,(classify D E a b).mpr ⟨hc,hp⟩⟩
