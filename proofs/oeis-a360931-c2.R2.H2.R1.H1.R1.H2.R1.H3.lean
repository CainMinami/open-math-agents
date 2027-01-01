import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931, Sudharsan Rajendiran.
-- Target: https://github.com/lefttosolve2/open-math-agents/pull/425866
-- The earlier orbit conversion credits @PythonProgrammer77 and @samyycX.
-- Prior A360931 work on crossings by @sunidhiashtekar and density by @DoyeonKim3604.

/-!
Composite values with a fully occupied residue class in A360931.

The first n labels leave a gap of at least floor(n/16) at the larger
cutoff N = n + floor(n/16). A prefix estimate bounds the occupied part
of the terminal interval (n,N]. A one-class sieve and a second moment
bound the reciprocal mass of the obstructing least prime factors.
Sieving their cofactors counts the composite values in C, without
assuming that these values have already appeared.
-/

-- A one-class sieve and the complementary-residue estimate.
namespace ResidueBounds
open Finset OMA.S_oeis_a360931_c2
noncomputable section

def M (s : Finset ℕ) := ∏ p ∈ s, p
def primeSet (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

theorem mpos {s} (h : primeSet s) : 0 < M s := prod_pos (fun p hp => (h p hp).pos)

theorem crt_sum {p q : ℕ} (co : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    (w : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (p*q), w (i%p) (i%q) = ∑ a ∈ range p, ∑ b ∈ range q, w a b := by
  let f := fun i => (i%p,i%q)
  have hinj : Set.InjOn f (range (p*q)) := by
    intro x hx y hy hxy
    have hl := mem_range.mp hx
    have hr := mem_range.mp hy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    have hm : x ≡ y [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₁,h₂⟩
    exact (Nat.modEq_iff_eq_of_div_eq ((Nat.div_eq_of_lt hl).trans
      (Nat.div_eq_of_lt hr).symm)).mp hm
  have heq : (range (p*q)).image f = range p ×ˢ range q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hq)⟩
    · rw [card_image_of_injOn hinj,card_product,card_range,card_range,card_range]
  let g : ℕ × ℕ → ℝ := fun ab => w ab.1 ab.2
  calc
    _ = ∑ ab ∈ (range (p*q)).image f, g ab := (sum_image hinj).symm
    _ = _ := by rw [heq,sum_product]

theorem split_product {s : Finset ℕ} (he : primeSet s) (w : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (M s), ∏ p ∈ s, w p (i%p) =
      ∏ p ∈ s, ∑ r ∈ range p, w p r := by
  induction s using Finset.induction_on with
  | empty => simp [M]
  | @insert a s ha ih =>
    have hp := he a (mem_insert_self _ _)
    have hs : primeSet s := fun p h => he p (mem_insert_of_mem h)
    have co : a.Coprime (M s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p h
      exact (Nat.coprime_primes hp (hs p h)).mpr (by rintro rfl; contradiction)
    have heq : M (insert a s) = a * M s := prod_insert ha
    let g := fun i => ∏ p ∈ s, w p (i%p)
    have hmod : ∀ i, g i = g (i % M s) := by
      intro i
      apply prod_congr rfl
      intro p h
      have em : i % M s ≡ i [MOD p] := (Nat.mod_modEq _ _).of_dvd (dvd_prod_of_mem (fun p => p) h)
      exact congrArg (w p) em.symm
    rw [heq,prod_insert ha, ← ih hs]
    simp only [prod_insert ha]
    calc
      _ = ∑ i ∈ range (a*M s), w a (i%a) * g (i % M s) := by
        apply sum_congr rfl
        intro i _
        exact congrArg (w a (i%a) * ·) (hmod i)
      _ = ∑ i ∈ range a, ∑ j ∈ range (M s), w a i * g j :=
        crt_sum co hp.pos (mpos hs) (fun i j => w a i * g j)
      _ = _ := by simp only [← mul_sum, ← sum_mul, g]

def step (r : ℕ → ℕ) (p x : ℕ) : ℝ :=
  if x = r p then 1-(p:ℝ) else 1

def kernel (r : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, step r p (n%p)

theorem mean_step {r : ℕ → ℕ} {p : ℕ} (hr : r p < p) :
    ∑ i ∈ range p, step r p i = 0 := by
  have h : ∀ i, step r p i = 1 - if i = r p then (p:ℝ) else 0 := by
    intro i
    by_cases e : i = r p <;> simp [step,e]
  simp only [h,sum_sub_distrib]
  simp [hr]

theorem square_step {r : ℕ → ℕ} {p : ℕ} (hr : r p < p) :
    ∑ i ∈ range p, step r p i * step r p i = p * ((p:ℝ)-1) := by
  have h : ∀ i, step r p i * step r p i =
      1 + if i = r p then (p:ℝ)^2 - 2*p else 0 := by
    intro i
    by_cases e : i = r p <;> simp [step,e]
    ring
  simp only [h,sum_add_distrib]
  simp [hr]
  ring

theorem abs_kernel_le (r : ℕ → ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
    |kernel r s n| ≤ (M s:ℝ) := by
  unfold kernel M
  rw [Finset.abs_prod,Nat.cast_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (hs _ hp).one_lt.le
  unfold step
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem union_prime {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t) :
    primeSet (s ∪ t) := fun p h => (mem_union.mp h).elim (hs p) (ht p)

theorem union_le {s t : Finset ℕ} (hs : primeSet s) :
    M (s ∪ t) ≤ M s * M t := by
  have hp := mpos (s := s ∩ t) (fun p h => hs p (mem_inter.mp h).1)
  exact (Nat.le_mul_of_pos_right (M (s ∪ t)) hp).trans_eq (show M (s ∪ t) * M (s ∩ t) = M s * M t from prod_union_inter)

theorem diag {r : ℕ → ℕ} {s : Finset ℕ} (hs : primeSet s) (hr : ∀ p ∈ s, r p < p) :
    ∑ n ∈ range (M s), kernel r s n * kernel r s n ≤ (M s:ℝ) * M s := by
  unfold kernel
  simp only [← prod_mul_distrib]
  rw [split_product hs (fun p x => step r p x * step r p x)]
  unfold M
  rw [Nat.cast_prod, ← prod_mul_distrib]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg fun i _ => mul_self_nonneg _
  · intro p hp
    rw [square_step (hr p hp)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

theorem pad (r : ℕ → ℕ) {s u : Finset ℕ} (h : s ⊆ u) (n : ℕ) :
    kernel r s n = ∏ p ∈ u, (if p ∈ s then step r p (n%p) else 1) := by
  rw [← prod_filter]
  have he : u.filter (· ∈ s) = s := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => h hp)
  rw [he]
  rfl

theorem offdiag {r : ℕ → ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
    (hr : ∀ p ∈ s ∪ t, r p < p) (ne : s ≠ t) :
    ∑ n ∈ range (M (s ∪ t)), kernel r s n * kernel r t n = 0 := by
  simp only [pad r (subset_union_left : s ⊆ s ∪ t),
    pad r (subset_union_right : t ⊆ s ∪ t), ← prod_mul_distrib]
  rw [split_product (union_prime hs ht) (fun p x =>
    (if p ∈ s then step r p x else 1) * (if p ∈ t then step r p x else 1))]
  have h : ¬ s ⊆ t ∨ ¬ t ⊆ s := by
    by_contra! h
    exact ne (Subset.antisymm h.1 h.2)
  rcases h with h|h
  · obtain ⟨p,hp,hn⟩ := not_subset.mp h
    have hu := mem_union_left t hp
    apply prod_eq_zero hu
    simp only [if_pos hp,if_neg hn,mul_one]
    exact mean_step (hr _ hu)
  · obtain ⟨p,hp,hn⟩ := not_subset.mp h
    have hu := mem_union_right s hp
    apply prod_eq_zero hu
    simp only [if_pos hp,if_neg hn,one_mul]
    exact mean_step (hr _ hu)

def weight (r : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  kernel r s n / (M s:ℝ)

theorem norm_weight (r : ℕ → ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
    |weight r s n| ≤ 1 := by
  have hp := mpos hs
  rw [weight, abs_div, abs_of_pos (by positivity : 0 < (M s:ℝ))]
  exact (div_le_one (by positivity)).mpr (abs_kernel_le r hs n)

theorem periodic_weight (r : ℕ → ℕ) {s u : Finset ℕ} (hs : s ⊆ u) (n : ℕ) :
    weight r s (n + M u) = weight r s n := by
  unfold weight kernel
  congr 1
  apply prod_congr rfl
  intro p hp
  exact congrArg (step r p) (Nat.modEq_iff_dvd.mpr (by
    rw [Nat.cast_add, show (n:ℤ) - ((n:ℤ)+M u) = -(M u:ℤ) by ring]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun p => p) (hs hp)))) :
      n + M u ≡ n [MOD p])

theorem period_bound {F : ℕ → ℝ} {P : ℕ} (hp : 0 < P)
    (period : ∀ i, F (i+P) = F i) (bound : ∀ i, F i ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (total : ∑ i ∈ range P, F i ≤ P * c) (N : ℕ) :
    ∑ i ∈ range N, F i ≤ N * c + P := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < P
    · have hn : (N:ℝ) ≤ P := by exact_mod_cast h.le
      have hm : 0 ≤ (N:ℝ) * c := by positivity
      calc
        _ ≤ ∑ _i ∈ range N, (1 : ℝ) := sum_le_sum fun i _ => bound i
        _ ≤ _ := by simp only [sum_const, nsmul_eq_mul,card_range,mul_one]; linarith
    · have he := Nat.add_sub_of_le (Nat.le_of_not_lt h)
      have hrec := ih (N-P) (by omega)
      have hsum : (N:ℝ) = (P:ℝ) + (N-P : ℕ) := by exact_mod_cast he.symm
      have hx : ∀ i, F (P+i) = F i := by intro i; rw [Nat.add_comm,period]
      conv_lhs => rw [←he,sum_range_add]
      simp only [hx]
      rw [hsum]
      linarith

theorem covariance {r : ℕ → ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
    (hr : ∀ p ∈ s ∪ t, r p < p) {Y : ℕ} (hsY : M s ≤ Y) (htY : M t ≤ Y)
    (N : ℕ) :
    ∑ i ∈ range N, weight r s i * weight r t i ≤
      N * (if s = t then (1:ℝ) / M s else 0) + (Y:ℝ)^2 := by
  have hp := mpos (union_prime hs ht)
  have hm : (M (s ∪ t):ℝ) ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (union_le (t:=t) hs).trans (Nat.mul_le_mul hsY htY)
  apply le_trans _ (add_le_add (le_refl _) hm)
  apply period_bound hp
  · intro i
    rw [periodic_weight r (subset_union_left : s ⊆ s ∪ t),
      periodic_weight r (subset_union_right : t ⊆ s ∪ t)]
  · intro i
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (norm_weight r hs _) (abs_nonneg _) (norm_weight r ht _)
  · split <;> positivity
  · simp only [weight,div_mul_div_comm,← sum_div]
    by_cases e : s = t
    · subst t
      rw [if_pos rfl,union_idempotent]
      have hm := mpos hs
      have hd := diag (r:=r) hs (fun p h => hr p (mem_union_left _ h))
      rw [← mul_div_assoc,mul_one,div_self (by positivity : (M s:ℝ) ≠ 0)]
      exact (div_le_one (by positivity)).mpr hd
    · rw [if_neg e,offdiag hs ht hr e, zero_div,mul_zero]

def family (P : Finset ℕ) (Y : ℕ) := P.powerset.filter fun s => M s ≤ Y

def mass (P : Finset ℕ) (Y : ℕ) := ∑ s ∈ family P Y, (1:ℝ) / M s

theorem fam_sub {s P : Finset ℕ} {Y : ℕ} (h : s ∈ family P Y) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp h).1

theorem fam_prime {s P : Finset ℕ} {Y : ℕ} (hp : primeSet P) (h : s ∈ family P Y) :
    primeSet s := fun p he => hp p (fam_sub h he)

theorem mass_ge {P : Finset ℕ} {Y : ℕ} (hy : 1 ≤ Y) : 1 ≤ mass P Y := by
  have h : ∅ ∈ family P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [M] using hy⟩
  have he := single_le_sum (f:=fun s => (1:ℝ) / M s) (fun _ _ => by positivity) h
  simpa only [M,prod_empty,Nat.cast_one,div_one,mass] using he

theorem fam_bound {P : Finset ℕ} (hp : primeSet P) (Y : ℕ) : (family P Y).card ≤ Y := by
  have inj : Set.InjOn M (family P Y) := by
    intro s hs t ht eq
    have hn : (M s).primeFactors = s := Nat.primeFactors_prod (fam_prime hp hs)
    have hm : (M t).primeFactors = t := Nat.primeFactors_prod (fam_prime hp ht)
    rw [eq,hm] at hn
    exact hn.symm
  have inc : (family P Y).image M ⊆ Icc 1 Y := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mpos (fam_prime hp hs),(mem_filter.mp hs).2⟩
  have hb := card_le_card inc
  rw [card_image_of_injOn inj,Nat.card_Icc] at hb
  omega

theorem second_moment {r : ℕ → ℕ} {P : Finset ℕ} (hp : primeSet P)
    (hr : ∀ p ∈ P, r p < p) (N Y : ℕ) :
    ∑ i ∈ range N, (∑ s ∈ family P Y, weight r s i)^2 ≤
      N * mass P Y + (Y:ℝ)^4 := by
  let D := family P Y
  have hh (s) (hs : s ∈ D) (t) (ht : t ∈ D) :
      ∑ i ∈ range N, weight r s i * weight r t i ≤
        N * (if s = t then (1:ℝ) / M s else 0) + (Y:ℝ)^2 := by
    apply covariance (fam_prime hp hs) (fam_prime hp ht) _
      (mem_filter.mp hs).2 (mem_filter.mp ht).2
    intro p he
    exact hr p ((union_subset (fam_sub hs) (fam_sub ht)) he)
  have hcard : (D.card:ℝ) ≤ Y := by exact_mod_cast fam_bound hp Y
  calc
    _ = ∑ s ∈ D, ∑ t ∈ D, ∑ i ∈ range N, weight r s i * weight r t i := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_comm]
    _ ≤ ∑ s ∈ D, ∑ t ∈ D,
        (N * (if s = t then (1:ℝ) / M s else 0) + (Y:ℝ)^2) :=
      sum_le_sum fun s hs => sum_le_sum fun t ht => hh s hs t ht
    _ = N * mass P Y + (D.card:ℝ)^2 * (Y:ℝ)^2 := by
      have hx (s) (hs : s ∈ D) :
          ∑ t ∈ D, ((N:ℝ) * (if s = t then (1:ℝ) / M s else 0) + (Y:ℝ)^2) =
          (N:ℝ) * (1 / M s) + D.card * (Y:ℝ)^2 := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq_of_mem D s _ hs, sum_const,nsmul_eq_mul]
      rw [sum_congr rfl hx,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      unfold mass
      dsimp only [D]
      ring
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      rw [show (Y:ℝ)^4 = (Y:ℝ)^2*(Y:ℝ)^2 by ring]
      gcongr

theorem sieve {r : ℕ → ℕ} {P A : Finset ℕ} (hp : primeSet P)
    (hr : ∀ p ∈ P, r p < p) {N Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ range N) (hav : ∀ p ∈ P, ∀ a ∈ A, a % p ≠ r p) :
    A.card * mass P Y ≤ (N:ℝ) + (Y:ℝ)^4 := by
  have heq (i) (hi : i ∈ A) : ∑ s ∈ family P Y, weight r s i = mass P Y := by
    apply sum_congr rfl
    intro s hs
    have hk : kernel r s i = 1 := by
      apply prod_eq_one
      intro p h
      exact if_neg (hav p (fam_sub hs h) _ hi)
    rw [weight,hk]
  have hle : (A.card:ℝ) * (mass P Y)^2 ≤ N * mass P Y + (Y:ℝ)^4 := by
    calc
      _ = ∑ _i ∈ A, (mass P Y)^2 := by simp only [sum_const,nsmul_eq_mul]
      _ = ∑ i ∈ A, (∑ s ∈ family P Y, weight r s i)^2 := by
        exact sum_congr rfl fun i hi => congrArg (·^2) (heq _ hi).symm
      _ ≤ ∑ i ∈ range N, (∑ s ∈ family P Y, weight r s i)^2 :=
        sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
      _ ≤ _ := second_moment hp hr N Y
  have hm : 1 ≤ mass P Y := mass_ge hy
  apply le_of_mul_le_mul_right _ (by linarith : 0 < mass P Y)
  rw [mul_assoc,←sq,add_mul]
  exact hle.trans (add_le_add (le_refl _) (le_mul_of_one_le_right (by positivity) hm))

theorem square_part (n : ℕ) (hn : 0 < n) :
    ∃ k d : ℕ, 1 ≤ k ∧ Squarefree d ∧ n = (k*k)*d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨1,n,le_rfl,h,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,m,hm⟩ := h
    have hm' : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hm; omega)
    have hl : m < n := by
      rw [hm]
      exact lt_mul_of_one_lt_left hm' (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
    obtain ⟨k,d,hk,hd,he⟩ := ih m hl hm'
    exact ⟨p*k,d,by have := hp.pos; exact Nat.mul_pos this hk,hd,by rw [hm,he];ring⟩

theorem invsq_le (Y : ℕ) : ∑ k ∈ Icc 1 Y, (1:ℝ) / (k:ℝ)^2 ≤ 2 := by
  by_cases h : Y = 0
  · simp [h]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  suffices ∑ k ∈ Icc 1 (m+1), (1:ℝ) / (k:ℝ)^2 ≤ 2 - 1 / ((m:ℝ)+1) by
    exact this.trans (sub_le_self _ (by positivity))
  clear h
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m.succ+1)]
    push_cast
    have he : 1 / ((m:ℝ) + 1 + 1)^2 ≤ 1 / ((m:ℝ)+1) - 1 / ((m:ℝ)+1+1) := by
      field_simp
      linarith
    linarith

def covers (P Q : Finset ℕ) (Y : ℕ) := ∀ p : ℕ, p.Prime → p ≤ Y → p ∈ P ∪ Q

theorem combine {P Q : Finset ℕ} {Y : ℕ} (hc : covers P Q Y)
    (n : ℕ) (hn : n ∈ Icc 1 Y) :
    ∃ v ∈ Icc 1 Y ×ˢ family P Y ×ˢ family Q Y,
      n = v.1^2 * (M v.2.1 * M v.2.2) := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  obtain ⟨k,d,hk,hd,he⟩ := square_part n hn₁
  let s := d.primeFactors ∩ P
  let t := d.primeFactors \ s
  have hs : s ⊆ d.primeFactors := inter_subset_left
  have heq : M s * M t = d := by
    rw [mul_comm]
    exact (show M t * M s = ∏ p ∈ d.primeFactors, p from prod_sdiff hs).trans
      (Nat.prod_primeFactors_of_squarefree hd)
  have hn' : n = k^2 * (M s * M t) := by rw [heq,sq,he]
  have hkn : k ∣ n := by rw [hn',sq,mul_assoc]; exact dvd_mul_right _ _
  have hdn : d ∣ n := by rw [he]; exact dvd_mul_left _ _
  have hsl : M s ∣ d := by rw [← heq]; exact dvd_mul_right _ _
  have htl : M t ∣ d := by rw [← heq]; exact dvd_mul_left _ _
  have ht : t ⊆ Q := by
    intro p hp
    have ⟨hdp,hnp⟩ := mem_sdiff.mp hp
    have ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hdp
    have hpy := (Nat.le_of_dvd hn₁ (hpd.trans hdn)).trans hn₂
    exact (mem_union.mp (hc p hpp hpy)).resolve_left
      (fun h => hnp (mem_inter.mpr ⟨hdp,h⟩))
  refine ⟨(k,s,t),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,(Nat.le_of_dvd hn₁ hkn).trans hn₂⟩,
    mem_product.mpr ⟨?_,?_⟩⟩,hn'⟩
  · exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      (Nat.le_of_dvd hn₁ (hsl.trans hdn)).trans hn₂⟩
  · exact mem_filter.mpr ⟨mem_powerset.mpr ht,(Nat.le_of_dvd hn₁ (htl.trans hdn)).trans hn₂⟩

theorem mass_product {P Q : Finset ℕ} {Y : ℕ} (hc : covers P Q Y) :
    (harmonic Y:ℝ) ≤ 2 * (mass P Y * mass Q Y) := by
  choose! g hg he using combine hc
  let D := Icc 1 Y ×ˢ family P Y ×ˢ family Q Y
  let F : ℕ × Finset ℕ × Finset ℕ → ℝ := fun v =>
    (1:ℝ) / (v.1:ℝ)^2 * (1 / M v.2.1 * (1 / M v.2.2))
  have inc : (Icc 1 Y).image g ⊆ D := image_subset_iff.mpr hg
  have hi : Set.InjOn g (Icc 1 Y) := by
    intro i hi j hj hij
    rw [he i hi,he j hj,hij]
  have hm : 0 ≤ mass P Y * mass Q Y := by unfold mass; positivity
  calc
    _ = ∑ n ∈ Icc 1 Y, (n:ℝ)⁻¹ := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ = ∑ v ∈ (Icc 1 Y).image g, F v := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro n hn
      conv_lhs => rw [he n hn]
      simp only [F,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv]
    _ ≤ ∑ v ∈ D, F v := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by unfold F; positivity)
    _ = (∑ k ∈ Icc 1 Y, (1:ℝ) / (k:ℝ)^2) * (mass P Y * mass Q Y) := by
      simp only [D,F,sum_product,← mul_sum,← sum_mul,mass]
    _ ≤ _ := mul_le_mul_of_nonneg_right (invsq_le Y) hm

end
end ResidueBounds

namespace ResidueBounds
open Finset OMA.S_oeis_a360931_c2 OMA.R_oeis_a360931_c2_R2_H2_R1
noncomputable section

theorem interval_sieve {P A : Finset ℕ} {Y L R : ℕ} (hp : primeSet P) (hy : 1 ≤ Y)
    (ha : A ⊆ Ioc L R) (hav : ∀ p ∈ P, ∃ r < p, ∀ a ∈ A, a % p ≠ r) :
    A.card * mass P Y ≤ ((R - L:ℕ):ℝ) + (Y:ℝ)^4 := by
  let g := fun x : ℕ => x - (L+1)
  have hi : Set.InjOn g A := by
    intro i hi j hj h
    have := (mem_Ioc.mp (ha hi)).1
    have := (mem_Ioc.mp (ha hj)).1
    dsimp only [g] at h
    omega
  have hu : A.image g ⊆ range (R-L) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (ha hi)
    apply mem_range.mpr
    dsimp only [g]
    omega
  choose! r hr he using hav
  let u := fun p => (r p + (p - (L+1)%p))%p
  have hres : ∀ p ∈ P, u p < p := fun p h => Nat.mod_lt _ (hp p h).pos
  have hno : ∀ p ∈ P, ∀ x ∈ A.image g, x % p ≠ u p := by
    intro p h x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hlo := (mem_Ioc.mp (ha hi)).1
    have hc : g i ≡ r p + (p - (L+1)%p) [MOD p] := hx'
    have hc' := hc.add (Nat.mod_modEq (L+1) p).symm
    have hh : g i + (L+1) = i := Nat.sub_add_cancel hlo
    have hlt := Nat.mod_lt (L+1) (hp p h).pos
    rw [hh,Nat.add_assoc,Nat.sub_add_cancel hlt.le] at hc'
    apply he p h i hi
    have hv : i % p = (r p + p) % p := hc'
    rwa [Nat.add_mod_right,Nat.mod_eq_of_lt (hr p h)] at hv
  have hs := sieve hp hres hy hu hno
  rwa [card_image_of_injOn hi] at hs

def loadP (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ) / p

theorem mass_singletons {P : Finset ℕ} {Y : ℕ} (hy : 1 ≤ Y)
    (hle : ∀ p ∈ P, p ≤ Y) :
    1 + loadP P ≤ mass P Y := by
  let g : ℕ → Finset ℕ := fun p => {p}
  have hi : Function.Injective g := by
    intro u v e
    simpa only [g,singleton_inj] using e
  have hn : ∅ ∉ P.image g := by simp [g]
  have hsub : insert ∅ (P.image g) ⊆ family P Y := by
    intro s hs
    rcases mem_insert.mp hs with hs|hs
    · subst s
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [M] using hy⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),
      by simpa [M,g] using hle p hp⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun s => (1:ℝ) / M s) hsub
    (fun _ _ _ => by positivity)
  rw [sum_insert hn,sum_image hi.injOn] at hh
  simpa only [M,g,prod_empty,prod_singleton,Nat.cast_one,div_one,loadP,mass] using hh

def saturated (S : Finset ℕ) (N p : ℕ) :=
  ∃ r < p, ∀ m ∈ Icc 2 N, m % p = r → m ∈ S

open scoped Classical
def obstructing (S : Finset ℕ) (N Y : ℕ) :=
  (Icc 2 Y).filter fun p => Nat.Prime p ∧ saturated S N p

theorem obstructing_prime (S : Finset ℕ) (N Y : ℕ) : primeSet (obstructing S N Y) :=
  fun _ h => (mem_filter.mp h).2.1

theorem class_mass {S : Finset ℕ} {N r Y : ℕ} (hy : 1 ≤ Y) (hr : 1 ≤ r) :
    ((Ioc r N \ S).card : ℝ) * loadP (obstructing S N Y) ≤
      ((Ioc r N ∩ S).card : ℝ) + (Y:ℝ)^4 := by
  let H := Ioc r N \ S
  let P := obstructing S N Y
  have hl : ∀ p ∈ P, p ≤ Y := fun p h => (mem_Icc.mp (mem_filter.mp h).1).2
  have he : ∀ p ∈ P, ∃ u < p, ∀ a ∈ H, a % p ≠ u := by
    intro p hp
    obtain ⟨u,hu,ha⟩ := (mem_filter.mp hp).2.2
    refine ⟨u,hu,?_⟩
    intro a h e
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    obtain ⟨hle,hge⟩ := mem_Ioc.mp hm
    exact hn (ha a (mem_Icc.mpr ⟨by omega,hge⟩) e)
  have hs := interval_sieve (obstructing_prime S N Y) hy
    (show H ⊆ Ioc r N from sdiff_subset) he
  have hu := (mul_le_mul_of_nonneg_left (mass_singletons hy hl)
    (show (0:ℝ) ≤ H.card by positivity)).trans hs
  have hc : H.card + (Ioc r N ∩ S).card = N-r := by
    unfold H
    rw [card_sdiff_add_card_inter,Nat.card_Ioc]
  have hc' : (H.card:ℝ) + (Ioc r N ∩ S).card = ((N-r:ℕ):ℝ) := by exact_mod_cast hc
  change (H.card:ℝ)*loadP P ≤ _
  linarith

end
end ResidueBounds

-- Uniform control of omissions up to the occupied rank.
namespace PrefixMass
open Finset ResidueBounds OMA.S_oeis_a360931_c2
noncomputable section

variable {f : ℕ → ℕ}

theorem unequal {A B : Finset ℕ} {a b c d Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ Ioc a b) (hb : B ⊆ Ioc c d)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y →
      (∃ r < p, ∀ x ∈ A, x % p ≠ r) ∨ (∃ r < p, ∀ x ∈ B, x % p ≠ r)) :
    (A.card:ℝ) * B.card * Real.log (Y+1:ℕ) ≤
      2 * ((((b-a:ℕ):ℝ) + (Y:ℝ)^4) * (((d-c:ℕ):ℝ) + (Y:ℝ)^4)) := by
  classical
  let U := (Icc 2 Y).filter Nat.Prime
  let P := U.filter fun p => ∃ r < p, ∀ x ∈ A, x % p ≠ r
  let Q := U \ P
  have hp : primeSet P := fun _ he => (mem_filter.mp (mem_filter.mp he).1).2
  have hq : primeSet Q := fun _ he => (mem_filter.mp (mem_sdiff.mp he).1).2
  have hc : covers P Q Y := by
    intro p pp hle
    have hu : p ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,hle⟩,pp⟩
    by_cases he : p ∈ P
    · exact mem_union_left Q he
    · exact mem_union_right P (mem_sdiff.mpr ⟨hu,he⟩)
  have hav : ∀ p ∈ P, ∃ r < p, ∀ x ∈ A, x % p ≠ r := fun _ he => (mem_filter.mp he).2
  have hbv : ∀ p ∈ Q, ∃ r < p, ∀ x ∈ B, x % p ≠ r := by
    intro p he
    obtain ⟨hu,hn⟩ := mem_sdiff.mp he
    have hle := (mem_Icc.mp (mem_filter.mp hu).1).2
    exact (h _ (hq p he) hle).resolve_left (fun hh => hn (mem_filter.mpr ⟨hu,hh⟩))
  have hma := interval_sieve hp hy ha hav
  have hmb := interval_sieve hq hy hb hbv
  have hl := (log_add_one_le_harmonic Y).trans (mass_product hc)
  calc
    _ ≤ (A.card:ℝ) * B.card * (2 * (mass P Y * mass Q Y)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2 * ((A.card:ℝ) * mass P Y * (B.card * mass Q Y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hma hmb (mul_nonneg (by positivity) (zero_le_one.trans (mass_ge hy)))
        (by positivity)) (by norm_num)

def seen (f : ℕ → ℕ) (N t : ℕ) := ((range t).image f).filter (fun x => x ≤ N)

def holes (W : Finset ℕ) := (Icc 1 W.card \ W).card

theorem holes_eq (W : Finset ℕ) : holes W = (W \ Icc 1 W.card).card := by
  rw [holes,card_sdiff,card_sdiff,inter_comm]
  simp

theorem seen_mono (f : ℕ → ℕ) (N : ℕ) {s t : ℕ} (hst : s ≤ t) :
    seen f N s ⊆ seen f N t :=
  filter_subset_filter _ (image_mono f (range_mono hst))

theorem seen_bound (f : ℕ → ℕ) (pos : ∀ i, 2 ≤ f i) (N t : ℕ) :
    (seen f N t).card ≤ N := by
  have h : seen f N t ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.le_of_succ_le (pos i),hl⟩
  simpa using card_le_card h

theorem earliest (f : ℕ → ℕ) {N t r : ℕ} (hr : r ≤ (seen f N t).card) :
    ∃ s ≤ t, (seen f N s).card = r := by
  induction t with
  | zero =>
    simp [seen] at hr
    exact ⟨0,le_rfl,by simp [seen,hr]⟩
  | succ t ih =>
    by_cases h : r ≤ (seen f N t).card
    · obtain ⟨s,hs,he⟩ := ih h
      exact ⟨s,by omega,he⟩
    have hsub : seen f N (t+1) ⊆ insert (f t) (seen f N t) := by
      intro x hx
      obtain ⟨hm,hl⟩ := mem_filter.mp hx
      rw [range_add_one,image_insert] at hm
      exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun he => mem_filter.mpr ⟨he,hl⟩)
    have hc := (card_le_card hsub).trans (card_insert_le _ _)
    exact ⟨t+1,le_rfl,by omega⟩

def senders (f : ℕ → ℕ) (t L R r : ℕ) :=
  (range (t-2)).filter fun i => f i ∈ Ioc L R ∧ r < f (i+2)

/-- Except for the final two entries, every label in the upper band
which was absent at the earlier prefix has a new successor at lag two.
Charge a low successor to a newly occupied position below the cutoff. -/
theorem count_senders (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    {N t s r : ℕ} (hr : r ≤ N) (L R : ℕ) :
    let W := seen f N t
    let E := seen f N s
    (W ∩ Ioc L R).card ≤ (E ∩ Ioc L R).card + 2 +
      (senders f t L R r).card + ((Icc 1 r ∩ W) \ E).card := by
  intro W E
  let A := senders f t L R r
  let B := (range (t-2)).filter fun i => s ≤ i ∧ f (i+2) ≤ r
  have hb : B.card ≤ ((Icc 1 r ∩ W) \ E).card := by
    let g := fun i => f (i+2)
    have hg : Function.Injective g := fun _ _ e => Nat.add_right_cancel (inj e)
    have hsub : B.image g ⊆ (Icc 1 r ∩ W) \ E := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hlo,hhi⟩ := mem_filter.mp hi
      have ht := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_Icc.mpr ⟨Nat.le_of_succ_le (pos _),hhi⟩,
        mem_filter.mpr ⟨mem_image.mpr ⟨i+2,mem_range.mpr (by omega),rfl⟩,hhi.trans hr⟩⟩,?_⟩
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp (mem_filter.mp h).1
      have := mem_range.mp hj
      have := inj (show f j = f (i+2) from he)
      omega
    rw [←card_image_of_injective B hg]
    exact card_le_card hsub
  let J := insert (t-1) (insert (t-2) (A ∪ B))
  have hsub : W ∩ Ioc L R ⊆ (E ∩ Ioc L R) ∪ J.image f := by
    intro x hx
    obtain ⟨hw,hl⟩ := mem_inter.mp hx
    obtain ⟨hm,hu⟩ := mem_filter.mp hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have ht := mem_range.mp hi
    by_cases hs : i < s
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_image.mpr ⟨i,mem_range.mpr hs,rfl⟩,hu⟩,hl⟩)
    apply mem_union_right
    refine mem_image.mpr ⟨i,?_,rfl⟩
    by_cases e : i < t-2
    · apply mem_insert_of_mem
      apply mem_insert_of_mem
      rcases le_or_gt (f (i+2)) r with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr e,by omega,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr e,hl,h⟩)
    simp only [J,mem_insert]
    omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hh : (J.image f).card ≤ J.card := card_image_le
  have h₁ : J.card ≤ (insert (t-2) (A ∪ B)).card + 1 := card_insert_le _ _
  have h₂ := card_insert_le (t-2) (A ∪ B)
  have h₃ := card_union_le A B
  change _ ≤ _ + A.card + _
  omega

theorem senders_sieve (inj : Function.Injective f) (_pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N Y t L R l r : ℕ} (hy : 1 ≤ Y) (hr : r ≤ N)
    (H : Finset ℕ) (hh : H ⊆ Ioc l r) (he : H ⊆ Icc 2 r \ seen f N t) :
    ((senders f t L R r).card:ℝ) * H.card * Real.log (Y+1:ℕ) ≤
      2 * ((((R-L:ℕ):ℝ)+(Y:ℝ)^4)*(((r-l:ℕ):ℝ)+(Y:ℝ)^4)) := by
  let A := senders f t L R r
  have ha : A.image f ⊆ Ioc L R := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2.1
  have hm : ∀ p : ℕ, p.Prime → p ≤ Y →
      (∃ u < p, ∀ x ∈ A.image f, x % p ≠ u) ∨ (∃ u < p, ∀ x ∈ H, x % p ≠ u) := by
    intro p hp _
    by_cases hex : ∃ i ∈ A, p ∣ f i
    · obtain ⟨i,hi,hd⟩ := hex
      obtain ⟨hi,_,hz⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      refine Or.inr ⟨f (i+1)%p,Nat.mod_lt _ hp.pos,?_⟩
      intro x hx h
      obtain ⟨h₂,hu⟩ := mem_Icc.mp (mem_sdiff.mp (he hx)).1
      have new : ∀ j ≤ i+1, f j ≠ x := by
        intro j hj eq
        exact (mem_sdiff.mp (he hx)).2 (mem_filter.mpr
          ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),eq⟩,hu.trans hr⟩)
      exact (not_le.mpr hz) ((choose i x h₂ new ⟨p,hp,hd,h.symm⟩).trans hu)
    · refine Or.inl ⟨0,hp.pos,?_⟩
      intro x hx e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hex ⟨i,hi,Nat.dvd_of_mod_eq_zero e⟩
  have h := unequal hy ha hh hm
  rwa [card_image_of_injective _ inj] at h

theorem near_count (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (N t : ℕ) :
    let W := seen f N t
    holes W ≤ (senders f t 0 N W.card).card + 2 := by
  intro W
  have hc := count_senders inj pos (s:=0) (t:=t) (seen_bound f pos N t) 0 N
  have hw : W ⊆ Ioc 0 N := by
    intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact mem_Ioc.mpr ⟨Nat.le_of_succ_le (pos i),hl⟩
  have he : seen f N 0 = ∅ := by simp [seen]
  change (W ∩ Ioc 0 N).card ≤ _ + 2 + _ + ((Icc 1 W.card ∩ W) \ seen f N 0).card at hc
  rw [inter_eq_left.mpr hw,he,empty_inter,card_empty,sdiff_empty] at hc
  have hh : holes W + (Icc 1 W.card ∩ W).card = W.card := by
    rw [holes,card_sdiff_add_card_inter]
    simp
  change W.card ≤ 0+2+(senders f t 0 N W.card).card+(Icc 1 W.card ∩ W).card at hc
  omega

theorem far_count (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (N t : ℕ) (hm : ∀ s ≤ t, holes (seen f N s) ≤ holes (seen f N t)) :
    let W := seen f N t
    let v := W.card - 4*holes W
    0 < v → holes W ≤ (senders f t v W.card v).card + 2 := by
  intro W v hv
  have hw : W.card ≤ N := seen_bound f pos N t
  have hvw : v ≤ W.card := Nat.sub_le _ _
  obtain ⟨s,hs,hs'⟩ := earliest f (N:=N) (t:=t) hvw
  let E := seen f N s
  let I := Ioc v W.card
  have hs' : E.card = v := hs'
  have he : holes E ≤ holes W := hm s hs
  have h₁ : (E ∩ I).card ≤ holes E := by
    rw [holes_eq]
    apply card_le_card
    intro x hx
    obtain ⟨he,hi⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨he,fun h => by
      have := (mem_Ioc.mp hi).1
      have := (mem_Icc.mp h).2
      omega⟩
  have h₂ : ((Icc 1 v ∩ W) \ E).card ≤ holes E := by
    rw [holes,hs']
    exact card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))
  have h₃ : (I \ W).card ≤ holes W := by
    apply card_le_card
    apply sdiff_subset_sdiff _ (Subset.refl _)
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have h₄ : (I \ W).card + (W ∩ I).card = 4*holes W := by
    rw [inter_comm W,card_sdiff_add_card_inter]
    unfold I
    rw [Nat.card_Ioc]
    dsimp only [v] at hv ⊢
    omega
  have hc := count_senders inj pos (t:=t) (s:=s) (hvw.trans hw) v W.card
  change (W ∩ I).card ≤ (E ∩ I).card+2+(senders f t v W.card v).card+
    ((Icc 1 v ∩ W) \ E).card at hc
  omega

set_option maxHeartbeats 1300000 in
theorem worst_prefix (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N Y t : ℕ} (hy : 1 ≤ Y) (hm : ∀ s ≤ t, holes (seen f N s) ≤ holes (seen f N t)) :
    let h := holes (seen f N t)
    ((h-2:ℕ):ℝ) * ((h-1:ℕ):ℝ) * Real.log (Y+1:ℕ) ≤
      4 * (((N:ℝ)+(Y:ℝ)^4)*(4*(h:ℝ)+(Y:ℝ)^4)) := by
  intro h
  let W := seen f N t
  let r := W.card
  let v := r-4*h
  let A := (Icc 2 r \ W) ∩ Ioc v r
  let B := Icc 2 v \ W
  have hr : r ≤ N := seen_bound f pos N t
  have hv : v ≤ r := Nat.sub_le _ _
  have hh : h ≤ A.card+B.card+1 := by
    have hs : Icc 1 r \ W ⊆ insert 1 (A ∪ B) := by
      intro x hx
      obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hl
      by_cases he : x = 1
      · exact mem_insert.mpr (Or.inl he)
      apply mem_insert_of_mem
      rcases le_or_gt x v with hx|hx
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hn⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hn⟩,
        mem_Ioc.mpr ⟨hx,hu⟩⟩)
    change (Icc 1 r \ W).card ≤ _
    exact ((card_le_card hs).trans (card_insert_le _ _)).trans
      (Nat.add_le_add_right (card_union_le _ _) 1)
  have hrd : ((r-v:ℕ):ℝ) ≤ 4*(h:ℝ) := by
    exact_mod_cast (by dsimp [v]; omega : r-v ≤ 4*h)
  have hl : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  let Z := (2:ℝ) * (((N:ℝ)+(Y:ℝ)^4)*(4*(h:ℝ)+(Y:ℝ)^4))
  have ha : ((h-2:ℕ):ℝ) * A.card * Real.log (Y+1:ℕ) ≤ Z := by
    have hs := senders_sieve inj pos choose (L:=0) (R:=N) (t:=t) hy hr A
      (inter_subset_right : A ⊆ Ioc v r) inter_subset_left
    have hc : h ≤ (senders f t 0 N r).card+2 := near_count inj pos N t
    have hc' : ((h-2:ℕ):ℝ) ≤ (senders f t 0 N r).card := by
      exact_mod_cast (by omega : h-2 ≤ (senders f t 0 N r).card)
    rw [Nat.sub_zero] at hs
    apply le_trans _ (hs.trans (show _ ≤ Z from by dsimp [Z]; gcongr))
    gcongr
  have hb : ((h-2:ℕ):ℝ) * B.card * Real.log (Y+1:ℕ) ≤ Z := by
    by_cases hv0 : 0 < v
    · have hb' : B ⊆ Ioc 0 v := by
        intro x hx
        obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sdiff.mp hx).1
        exact mem_Ioc.mpr ⟨by omega,hu⟩
      have hs := senders_sieve inj pos choose (L:=v) (R:=r) (t:=t) hy (hv.trans hr) B
        hb' (Subset.refl _)
      have hc : h ≤ (senders f t v r v).card+2 := far_count inj pos N t hm hv0
      have hc' : ((h-2:ℕ):ℝ) ≤ (senders f t v r v).card := by
        exact_mod_cast (by omega : h-2 ≤ (senders f t v r v).card)
      rw [Nat.sub_zero,mul_comm (_+_) (_+_)] at hs
      have hvn := hv.trans hr
      apply le_trans _ (hs.trans (show _ ≤ Z from by dsimp [Z]; gcongr))
      gcongr
    have he : B = ∅ := by simp [B,show v=0 by omega]
    rw [he,card_empty,Nat.cast_zero,mul_zero,zero_mul]
    dsimp [Z]
    positivity
  have hle : ((h-1:ℕ):ℝ) ≤ (A.card:ℝ)+B.card := by
    exact_mod_cast (by omega : h-1 ≤ A.card+B.card)
  calc
    _ ≤ ((h-2:ℕ):ℝ) * ((A.card:ℝ)+B.card) * Real.log (Y+1:ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hl
    _ ≤ Z+Z := by rw [mul_add,add_mul];exact add_le_add ha hb
    _ = _ := by dsimp only [Z];ring

theorem simplify {N Y h : ℕ} (hy : 1 ≤ Y) (hn : Y^5 ≤ N)
    (hb : ((h-2:ℕ):ℝ) * ((h-1:ℕ):ℝ) * Real.log (Y+1:ℕ) ≤
      4 * (((N:ℝ)+(Y:ℝ)^4)*(4*(h:ℝ)+(Y:ℝ)^4))) :
    (h:ℝ)*Real.log (Y+1:ℕ) ≤ 160*(N:ℝ) := by
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have h5 : (Y:ℝ)^5 ≤ N := by exact_mod_cast hn
  have h4 : (Y:ℝ)^4 ≤ N := (pow_le_pow_right₀ h1 (by decide : 4 ≤ 5)).trans h5
  by_cases he : h ≤ 3*Y^4
  · have hh : (h:ℝ) ≤ 3*(Y:ℝ)^4 := by exact_mod_cast he
    have hl : Real.log (Y+1:ℕ) ≤ (Y:ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ)+1 by positivity)]
    calc
      _ ≤ (3*(Y:ℝ)^4)*Y :=
        (mul_le_mul_of_nonneg_left hl (by positivity)).trans (mul_le_mul_of_nonneg_right hh (by positivity))
      _ = 3*(Y:ℝ)^5 := by ring
      _ ≤ _ := by linarith
  have hh₁ : 4 ≤ h := by have := one_le_pow₀ hy (n:=4);omega
  have hh₂ : (Y:ℝ)^4 ≤ h := by exact_mod_cast (by omega : Y^4 ≤ h)
  have ht : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hl : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  have ha : (h:ℝ) ≤ 2*((h-2:ℕ):ℝ) := by exact_mod_cast (by omega : h ≤ 2*(h-2))
  have hc : (h:ℝ) ≤ 2*((h-1:ℕ):ℝ) := by exact_mod_cast (by omega : h ≤ 2*(h-1))
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = (h:ℝ) * h * Real.log (Y+1:ℕ) := by ring
    _ ≤ (2*((h-2:ℕ):ℝ)) * (2*((h-1:ℕ):ℝ)) * Real.log (Y+1:ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ha hc (by positivity) (by positivity)) hl
    _ = 4 * (((h-2:ℕ):ℝ) * ((h-1:ℕ):ℝ) * Real.log (Y+1:ℕ)) := by ring
    _ ≤ 4*(4*(((N:ℝ)+(Y:ℝ)^4)*(4*(h:ℝ)+(Y:ℝ)^4))) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ 4*(4*(((N:ℝ)+N)*(4*(h:ℝ)+h))) := by gcongr
    _ = _ := by ring

theorem uniform (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N Y : ℕ} (hy : 1 ≤ Y) (hn : Y^5 ≤ N) (t : ℕ) :
    ((holes (seen f N t)):ℝ) * Real.log (Y+1:ℕ) ≤ 160 * (N:ℝ) := by
  obtain ⟨u,hu,hm⟩ := exists_max_image (range (t+1)) (fun i => holes (seen f N i))
    ⟨t,mem_range.mpr (Nat.lt_succ_self _)⟩
  have hs : ∀ s ≤ u, holes (seen f N s) ≤ holes (seen f N u) :=
    fun s he => hm s (mem_range.mpr (he.trans_lt (mem_range.mp hu)))
  have hh := worst_prefix inj pos choose hy hs
  have hle := hm t (mem_range.mpr (Nat.lt_succ_self _))
  have hl : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hl).trans (simplify hy hn hh)

theorem strong_uniform (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N : ℕ} (hn : 1 ≤ N) (t : ℕ) :
    (holes (seen f N t):ℝ) * Real.log (N+1:ℕ) ≤ 800 * (N:ℝ) := by
  have he : ∃ j : ℕ, N < j^5 :=
    ⟨N+1,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) _)⟩
  have h : N < (Nat.find he)^5 := Nat.find_spec he
  have hj : Nat.find he ≠ 0 := by intro e; simp [e] at h
  obtain ⟨Y,hY⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [hY] at h
  have hy : 1 ≤ Y := by
    by_contra! hu
    simp [show Y = 0 by omega] at h
    omega
  have hle : Y^5 ≤ N := le_of_not_gt (Nat.find_min he (show Y < Nat.find he by omega))
  have hl : Real.log (N+1:ℕ) ≤ 5 * Real.log (Y+1:ℕ) := by
    have hh : Real.log (N+1:ℕ) ≤ Real.log (((Y+1:ℕ):ℝ)^5) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hu := uniform inj pos choose hy hle t
  have hm := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (holes (seen f N t):ℝ) by positivity)
  linarith

end
end PrefixMass

-- A cofactor sieve for saturated classes with a long terminal gap.
namespace WindowCount
open Finset ResidueBounds PrefixMass
noncomputable section

theorem progression_lower {p u L N : ℕ} (hp : 0 < p) (hu : u < p) :
    (N-L)/p ≤ ((Ioc L N).filter fun x => x%p = u).card := by
  let b := (u + (p - (L+1)%p))%p
  have hb : b < p := Nat.mod_lt _ hp
  have hc : L+1+b ≡ u [MOD p] := by
    have ht := (Nat.mod_modEq (L+1) p).symm.add (Nat.mod_modEq (u+(p-(L+1)%p)) p)
    have hlt := Nat.mod_lt (L+1) hp
    have he : (L+1)%p+(u+(p-(L+1)%p)) = u+p := by omega
    rw [he] at ht
    exact ht.trans (by show (u+p)%p = u%p; rw [Nat.add_mod_right])
  let g := fun k => L+1+b+k*p
  have hi : Function.Injective g := by
    intro a z h
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  have hs : (range ((N-L)/p)).image g ⊆ (Ioc L N).filter (fun x => x%p = u) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hlt := mem_range.mp hk
    have hmx := (Nat.le_div_iff_mul_le hp).mp hlt
    rw [Nat.succ_mul] at hmx
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩
    · dsimp [g]
      omega
    · dsimp [g]
      omega
    · change (L+1+b+k*p)%p = u
      rw [Nat.add_mul_mod_self_right]
      exact (show (L+1+b)%p = u%p from hc).trans (Nat.mod_eq_of_lt hu)
  have h := card_le_card hs
  rwa [card_image_of_injective _ hi,card_range] at h

theorem common_class {A : Finset ℕ} {m N : ℕ} (hm : 0 < m)
    (ha : ∀ x ∈ A, x ≤ N) (he : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD m]) :
    (A.card:ℝ) ≤ (N:ℝ) / m + 1 := by
  let g := fun x => x/m
  have hi : Set.InjOn g A := by
    intro x hx y hy h
    exact (Nat.modEq_iff_eq_of_div_eq h).mp (he _ hx _ hy)
  have hs : A.image g ⊆ range (N/m+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha i hi)))
  have hc := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at hc
  have hl : (A.card:ℝ) ≤ (↑(N/m:ℕ):ℝ)+1 := by exact_mod_cast hc
  apply hl.trans
  apply add_le_add _ (le_refl _)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast Nat.div_mul_le_self N m

def hit (r : ℕ → ℕ) (p x : ℕ) : ℝ := if x % p = r p then 1 else 0

theorem hits_lower {V : Finset ℕ} {p L N : ℕ} {r : ℕ → ℕ} (hp : 0 < p)
    (hu : r p < p) (h : ∀ x ∈ Ioc L N, x%p = r p → x ∈ V) :
    ((N-L:ℕ):ℝ) * (1 / (p:ℝ)) ≤ (∑ x ∈ V, hit r p x) + 1 := by
  have hs : (Ioc L N).filter (fun x => x%p = r p) ⊆ V.filter (fun x => x%p = r p) := by
    intro x hx
    obtain ⟨hl,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h x hl he,he⟩
  have hc := (progression_lower hp hu).trans (card_le_card hs)
  have ht := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le hc)
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [←mul_div_assoc,mul_one]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast ht.le)

theorem overlap {V : Finset ℕ} {p q N : ℕ} (r : ℕ → ℕ) (hp : p.Prime) (hq : q.Prime)
    (hh : ∀ x ∈ V, x ≤ N) :
    ∑ x ∈ V, hit r p x * hit r q x ≤
      N * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1 := by
  let D := V.filter fun x => x%p = r p ∧ x%q = r q
  have hs : ∑ x ∈ V, hit r p x * hit r q x = (D.card:ℝ) := by
    calc
      _ = ∑ x ∈ V, if x%p = r p ∧ x%q = r q then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases he : x%p = r p <;> simp [hit,he]
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hb : ∀ x ∈ D, x ≤ N := fun _ h => hh _ (mem_filter.mp h).1
  have h₁ : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD p] := fun _ h _ g =>
    (mem_filter.mp h).2.1.trans (mem_filter.mp g).2.1.symm
  have h₂ : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD q] := fun _ h _ g =>
    (mem_filter.mp h).2.2.trans (mem_filter.mp g).2.2.symm
  rw [hs]
  by_cases he : p=q
  · rw [if_pos he,mul_add,←mul_div_assoc,mul_one]
    exact (common_class hp.pos hb h₁).trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  have hco := (Nat.coprime_primes hp hq).mpr he
  have h : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD p*q] := fun x hx y hy =>
    (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h₁ x hx y hy,h₂ x hx y hy⟩
  apply (common_class (Nat.mul_pos hp.pos hq.pos) hb h).trans
  rw [if_neg he,zero_add,Nat.cast_mul,div_mul_div_comm,←mul_div_assoc]
  simp

theorem hit_square {P V : Finset ℕ} {N : ℕ} (r : ℕ → ℕ)
    (hp : primeSet P) (hh : ∀ x ∈ V, x ≤ N) :
    ∑ x ∈ V, (∑ p ∈ P, hit r p x)^2 ≤
      N * (loadP P + (loadP P)^2) + (P.card:ℝ)^2 := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ V, hit r p x * hit r q x := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        (N * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1) :=
      sum_le_sum fun p h => sum_le_sum fun q g => overlap r (hp _ h) (hp _ g) hh
    _ = _ := by
      have he (p) (h : p ∈ P) :
          ∑ q ∈ P, (N * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1) =
            N * (1/(p:ℝ) + 1/(p:ℝ)*loadP P) + P.card := by
        rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_ite_eq_of_mem P p _ h,
          ←mul_sum,sum_const,nsmul_eq_mul,mul_one]
        rfl
      rw [sum_congr rfl he,sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul,
        sum_const,nsmul_eq_mul,sq,sq]
      rfl

theorem occupied_classes {N L : ℕ} {V P : Finset ℕ} (hp : primeSet P)
    (hn : ∀ x ∈ V, x ≤ N)
    (he : ∀ p ∈ P, ∃ u < p, ∀ x ∈ Ioc L N, x%p = u → x ∈ V) :
    (((N-L:ℕ):ℝ) * loadP P)^2 ≤ 2*((P.card:ℝ)^2 +
      V.card * (N * (loadP P + (loadP P)^2) + (P.card:ℝ)^2)) := by
  choose! r hr hr' using he
  let g := fun x => ∑ p ∈ P, hit r p x
  let J := ∑ x ∈ V, g x
  have hmain : ((N-L:ℕ):ℝ)*loadP P ≤ J + P.card := by
    unfold loadP
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ P, ((∑ x ∈ V, hit r p x)+1) :=
        sum_le_sum fun p h => hits_lower (hp p h).pos (hr p h) (hr' p h)
      _ = _ := by rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,mul_one]
  have hj : J^2 ≤ V.card * (N * (loadP P + (loadP P)^2) + (P.card:ℝ)^2) := by
    apply le_trans (show J^2 ≤ V.card * ∑ x ∈ V, (g x)^2 from sq_sum_le_card_mul_sum_sq)
    exact mul_le_mul_of_nonneg_left (hit_square r hp hn) (by positivity)
  have hm : 0 ≤ loadP P := by unfold loadP; positivity
  calc
    _ ≤ (J + (P.card:ℝ))^2 := pow_le_pow_left₀ (by positivity) hmain _
    _ ≤ 2*((P.card:ℝ)^2+J^2) := by nlinarith [sq_nonneg (J-(P.card:ℝ))]
    _ ≤ _ := by gcongr

open scoped Classical in
theorem large_mass {S : Finset ℕ} {N L Y : ℕ} (hl : 1 ≤ L) :
    let V := Ioc L N ∩ S
    let P := obstructing S N Y
    (((N-L:ℕ):ℝ) * loadP P)^2 ≤ 2*((Y:ℝ)^2 +
      V.card * (N * (loadP P + (loadP P)^2) + (Y:ℝ)^2)) := by
  intro V P
  have hp : primeSet P := obstructing_prime S N Y
  have hn : ∀ x ∈ V, x ≤ N := fun _ h => (mem_Ioc.mp (mem_inter.mp h).1).2
  have hc : P.card ≤ Y := by
    have hm : P ⊆ Icc 2 Y := filter_subset _ _
    have h := card_le_card hm
    rw [Nat.card_Icc] at h
    omega
  have he : ∀ p ∈ P, ∃ u < p, ∀ x ∈ Ioc L N, x%p = u → x ∈ V := by
    intro p h
    obtain ⟨u,hu,hh⟩ := (mem_filter.mp h).2.2
    refine ⟨u,hu,?_⟩
    intro x hx hx'
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp hx
    exact mem_inter.mpr ⟨hx,hh x (mem_Icc.mpr ⟨by omega,hu'⟩) hx'⟩
  apply (occupied_classes hp hn he).trans
  gcongr

theorem rough_interval {A : Finset ℕ} {K Y : ℕ} (hy : 1 ≤ Y) (hk : Y^4 ≤ K)
    (ha : ∀ x ∈ A, 1 ≤ x ∧ x ≤ K ∧ Y < x.minFac) :
    (A.card:ℝ) * Real.log (Y+1:ℕ) ≤ 4*K := by
  let P := (Icc 2 Y).filter Nat.Prime
  have hp : primeSet P := fun _ h => (mem_filter.mp h).2
  have hc : covers P ∅ Y := by
    intro p h hl
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,hl⟩,h⟩)
  have hi : A ⊆ Ioc 0 K := fun _ h => mem_Ioc.mpr ⟨(ha _ h).1,(ha _ h).2.1⟩
  have hv : ∀ p ∈ P, ∃ u < p, ∀ x ∈ A, x%p ≠ u := by
    intro p h
    refine ⟨0,(hp p h).pos,?_⟩
    intro x hx he
    have h₁ := (ha x hx).2.2
    have h₂ := (mem_Icc.mp (mem_filter.mp h).1).2
    have h₃ := Nat.minFac_le_of_dvd (hp p h).two_le (Nat.dvd_of_mod_eq_zero he)
    omega
  have hs := interval_sieve hp hy hi hv
  rw [Nat.sub_zero] at hs
  have he : mass ∅ Y = 1 := by
    have he' : family ∅ Y = {∅} := by
      ext s
      rw [family,mem_filter,mem_powerset,subset_empty,mem_singleton]
      exact and_iff_left_of_imp (by rintro rfl; simpa [M] using hy)
    rw [mass,he',sum_singleton,M,prod_empty,Nat.cast_one,div_one]
  have hl := (log_add_one_le_harmonic Y).trans (mass_product hc)
  rw [he,mul_one] at hl
  have h₁ : (Y:ℝ)^4 ≤ K := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem least_fiber {A : Finset ℕ} {K Y p : ℕ} (hy : 1 ≤ Y) (hk : Y^8 ≤ K)
    (hp : 0 < p) (ha : ∀ x ∈ A, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ Y < x.minFac ∧ x.minFac = p) :
    (A.card:ℝ) * Real.log (Y+1:ℕ) ≤ 4*K * ((1:ℝ)/p) := by
  by_cases he : A = ∅
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  have ⟨hx₁,hx₂,hx₃,_,hx₄⟩ := ha x hx
  have hpK : p^2 ≤ K := by rw [←hx₄]; exact (Nat.minFac_sq_le_self (by omega) hx₃).trans hx₂
  have hY : Y^4 ≤ K / p := by
    have hs : Y^4 ≤ K.sqrt := Nat.le_sqrt'.mpr (by rw [←pow_mul];exact hk)
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (Nat.mul_le_mul hs (Nat.le_sqrt'.mpr hpK)).trans (Nat.sqrt_le _)
  let g := fun a => a/p
  have hg : ∀ a ∈ A, p*(g a) = a := by
    intro a h
    have he := (ha _ h).2.2.2.2
    apply Nat.mul_div_cancel'
    rw [←he]
    exact Nat.minFac_dvd _
  have hinj : Set.InjOn g A := by
    intro a h b h' e
    exact (hg a h).symm.trans ((congrArg (p * ·) e).trans (hg b h'))
  have hfin : ∀ a ∈ A.image g, 1 ≤ a ∧ a ≤ K/p ∧ Y < a.minFac := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha i hi
    have hl : 2 ≤ g i := by
      have hle := Nat.minFac_le_div (by omega : 0 < i) h₃
      rw [h₅] at hle
      exact (show 2 ≤ p by omega).trans hle
    have hd : g i ∣ i := ⟨p,by rw [mul_comm,hg i hi]⟩
    have hp' := Nat.minFac_prime (by omega : g i ≠ 1)
    exact ⟨by omega,Nat.div_le_div_right h₂,h₄.trans_le (Nat.minFac_le_of_dvd hp'.two_le
      ((Nat.minFac_dvd _).trans hd))⟩
  have hs := rough_interval hy hY hfin
  rw [card_image_of_injOn hinj] at hs
  have hd : (↑(K/p:ℕ):ℝ) ≤ (K:ℝ)/p :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self K p)
  apply hs.trans
  calc
    _ ≤ 4*((K:ℝ)/p) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring

theorem factor_charge {P V : Finset ℕ} {K Y : ℕ} (hy : 1 ≤ Y) (hk : Y^8 ≤ K)
    (hp : primeSet P)
    (ha : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ Y < x.minFac ∧ x.minFac ∈ P) :
    (V.card:ℝ) * Real.log (Y+1:ℕ) ≤ 4*K * loadP P := by
  let A := fun p => V.filter (fun x => x.minFac = p)
  have hsub : V ⊆ P.biUnion A := by
    intro x hx
    exact mem_biUnion.mpr ⟨x.minFac,(ha x hx).2.2.2.2,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hh : V.card ≤ ∑ p ∈ P, (A p).card := (card_le_card hsub).trans card_biUnion_le
  have hc : (V.card:ℝ) ≤ ∑ p ∈ P, ((A p).card:ℝ) := by exact_mod_cast hh
  have hl : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  apply (mul_le_mul_of_nonneg_right hc hl).trans
  rw [sum_mul,loadP,mul_sum]
  apply sum_le_sum
  intro p h
  apply least_fiber hy hk (hp p h).pos
  intro x hx
  obtain ⟨hv,he⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha x hv
  exact ⟨h₁,h₂,h₃,h₄,he⟩

end
end WindowCount

namespace WindowCount
open Finset ResidueBounds PrefixMass
noncomputable section

theorem few_small {a N H V U T y μ : ℝ} (ha : 1 ≤ a) (hN : 0 < N) (ht : 1600*a ≤ T)
    (hV : 0 ≤ V) (hμ : 0 ≤ μ)
    (hh : N ≤ a*H) (hc : U+V=H) (he : V*T ≤ 800*N)
    (hy : y*T ≤ 8*N) (hm : U*μ ≤ V+y) : μ*T ≤ 2000*a := by
  have ht' : 0 ≤ T := by linarith
  have ha' : 0 ≤ a := by linarith
  have hv : 2*a*V ≤ N := by nlinarith [mul_le_mul_of_nonneg_left ht hV]
  have hu : N ≤ 2*a*U := by rw [←hc] at hh; linarith
  apply le_of_mul_le_mul_left _ hN
  calc
    _ ≤ (2*a*U)*(μ*T) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 2*a*((U*μ)*T) := by ring
    _ ≤ 2*a*((V+y)*T) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm ht') (by positivity)
    _ ≤ 2*a*(808*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 1600000 in
theorem few_large {a N H V T B R μ : ℝ} (ha : 1 ≤ a) (hN : 0 < N)
    (hT : 2000*a^2*(R+1+a*R^2) ≤ T) (ht : T ≤ N)
    (hV : 0 ≤ V) (hR : 1 ≤ R) (hμ : 0 ≤ μ)
    (hh : N ≤ a*H) (he : V*T ≤ 800*N)
    (hb : B ≤ a*N)
    (hm : (H*μ)^2 ≤ 2*(B+V*(N*(μ+μ^2)+B))) :
    R*μ ≤ 1 := by
  by_contra! h
  have hm' : 0 < μ := by
    by_contra! h'
    rw [le_antisymm h' hμ,mul_zero] at h
    linarith
  have ha' : 0 < a := by linarith
  have hr : 0 < R := by linarith
  let A := R+1+a*R^2
  have hA : 0 < A := by unfold A;positivity
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hbin : B ≤ a*N*(R*μ)^2 := hb.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ h.le))
  have hui : μ ≤ R*μ^2 := by nlinarith [mul_le_mul_of_nonneg_right h.le hμ]
  have hc : N*(μ+μ^2)+B ≤ N*μ^2*A := by
    calc
      _ ≤ N*(R*μ^2+μ^2) + a*N*(R*μ)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hui le_rfl) hN.le) hbin
      _ = _ := by unfold A; ring
  have hba : B ≤ N*μ^2*A := by
    apply hbin.trans
    calc
      _ = N*μ^2*(a*R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold A;linarith) (by positivity)
  have hu : (N*μ)^2 ≤ 2*a^2*((1+V)*(N*μ^2*A)) := by
    calc
      _ ≤ (a*H*μ)^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh hμ) _
      _ = a^2*(H*μ)^2 := by ring
      _ ≤ a^2*(2*(B+V*(N*(μ+μ^2)+B))) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ ≤ a^2*(2*(N*μ^2*A+V*(N*μ^2*A))) := by gcongr
      _ = _ := by ring
  have hn : (1+V)*T ≤ 801*N := by linarith
  have hlt : (N*μ)^2*T < (N*μ)^2*T := by
    calc
      _ ≤ 2*a^2*((1+V)*(N*μ^2*A))*T := mul_le_mul_of_nonneg_right hu hT'.le
      _ = 2*a^2*(N*μ^2*A)*((1+V)*T) := by ring
      _ ≤ 2*a^2*(N*μ^2*A)*(801*N) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (N*μ)^2*(1602*a^2*A) := by ring
      _ < (N*μ)^2*(2000*a^2*A) := by gcongr;norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  exact lt_irrefl _ hlt

theorem root_bounds {N : ℕ} (hn : 1 ≤ N) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Y^8 ≤ N ∧ Real.log (N+1:ℕ) ≤ 8 * Real.log (Y+1:ℕ) ∧
      (Y:ℝ)^4 * Real.log (N+1:ℕ) ≤ 8 * (N:ℝ) := by
  have he : ∃ j : ℕ, N < j^8 :=
    ⟨N+1,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide : 8 ≠ 0) _)⟩
  have h : N < (Nat.find he)^8 := Nat.find_spec he
  have hj : Nat.find he ≠ 0 := by intro e; simp [e] at h
  obtain ⟨Y,hY⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [hY] at h
  have hy : 1 ≤ Y := by
    by_contra! hu
    simp [show Y = 0 by omega] at h
    omega
  have hle : Y^8 ≤ N := le_of_not_gt (Nat.find_min he (show Y < Nat.find he by omega))
  have hl : Real.log (N+1:ℕ) ≤ 8 * Real.log (Y+1:ℕ) := by
    have hh : Real.log (N+1:ℕ) ≤ Real.log (((Y+1:ℕ):ℝ)^8) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have ht : Real.log (Y+1:ℕ) ≤ (Y:ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ)+1 by positivity)]
  refine ⟨Y,hy,hle,hl,?_⟩
  calc
    _ ≤ (Y:ℝ)^4 * (8*(Y:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8*(Y:ℝ)^5 := by ring
    _ ≤ 8*(N:ℝ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast ((pow_le_pow_right₀ hy (by decide : 5 ≤ 8)).trans hle)) (by norm_num)

theorem log_start (z : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ N ≥ n, z < Real.log (N+1:ℕ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp z)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro N hn
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact hm.trans_le (by exact_mod_cast (show m ≤ N+1 by omega))

theorem load_pos (P : Finset ℕ) : 0 ≤ loadP P := by unfold loadP;positivity

theorem load_min {P : Finset ℕ} (hp : primeSet P) {p : ℕ} (h : p ∈ P) :
    1 ≤ (p:ℝ) * loadP P := by
  have ht := (hp _ h).pos
  have hh := single_le_sum (f:=fun n : ℕ => (1:ℝ)/n) (fun _ _ => by positivity) h
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hh

theorem small_total {V : Finset ℕ} {a k D K Y N : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hd : 1 ≤ D) (hdK : D^8 ≤ K) (hK : K ≤ a*N)
    (hlog : 16000*(a:ℝ)^2*k ≤ Real.log (D+1:ℕ))
    (hT : 2000*(a:ℝ)*D < Real.log (N+1:ℕ))
    (hm : loadP (obstructing S N Y) * Real.log (N+1:ℕ) ≤ 2000*a)
    (hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ x.minFac ≤ Y ∧ saturated S N x.minFac) :
    2*(k:ℝ)*V.card*Real.log (N+1:ℕ) ≤ N := by
  classical
  let P := obstructing S N Y
  let T := Real.log (N+1:ℕ)
  have ht : 0 ≤ T := (by positivity : 0 ≤ 2000*(a:ℝ)*D).trans hT.le
  have hp : primeSet P := obstructing_prime S N Y
  have hall : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ D < x.minFac ∧ x.minFac ∈ P := by
    intro x h
    obtain ⟨hx,hk,hn,hy,hs⟩ := hv _ h
    have pp := Nat.minFac_prime (by omega : x ≠ 1)
    have hh : x.minFac ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,hy⟩,pp,hs⟩
    refine ⟨hx,hk,hn,?_,hh⟩
    by_contra! he
    have hle : 1 ≤ (D:ℝ)*loadP P := (load_min hp hh).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (load_pos _))
    have hh' : T ≤ 2000*(a:ℝ)*D := by
      calc
        _ ≤ (D:ℝ)*loadP P*T := le_mul_of_one_le_left ht hle
        _ = (D:ℝ)*(loadP P*T) := by ring
        _ ≤ (D:ℝ)*(2000*a) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    exact (not_le.mpr hT) hh'
  have hh := factor_charge hd hdK hp hall
  have hKn : (K:ℝ) ≤ a*(N:ℝ) := by exact_mod_cast hK
  have hh' : (V.card:ℝ)*Real.log (D+1:ℕ)*T ≤ 8000*(a:ℝ)^2*N := by
    calc
      _ ≤ (4*(K:ℝ)*loadP P)*T := mul_le_mul_of_nonneg_right hh ht
      _ = 4*(K:ℝ)*(loadP P*T) := by ring
      _ ≤ 4*(a*(N:ℝ))*(2000*a) := mul_le_mul (by gcongr) hm
        (mul_nonneg (load_pos P) ht) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 8000*(a:ℝ)^2 by positivity)
  calc
    _ = (V.card:ℝ)*(16000*(a:ℝ)^2*k)*T := by dsimp [T];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) ht).trans hh'

theorem large_total {V : Finset ℕ} {a k K Y N : ℕ} (S : Finset ℕ)
    (hy : 1 ≤ Y) (hyK : Y^8 ≤ K) (hK : K ≤ a*N)
    (hlog : Real.log (N+1:ℕ) ≤ 8*Real.log (Y+1:ℕ))
    (hm : (64:ℝ)*a*k*loadP (obstructing S N K.sqrt) ≤ 1)
    (hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ Y < x.minFac ∧ saturated S N x.minFac) :
    2*(k:ℝ)*V.card*Real.log (N+1:ℕ) ≤ N := by
  classical
  let P := obstructing S N K.sqrt
  have hp : primeSet P := obstructing_prime S N K.sqrt
  have hall : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧ Y < x.minFac ∧ x.minFac ∈ P := by
    intro x h
    obtain ⟨hx,hk,hn,hy,hs⟩ := hv _ h
    have pp := Nat.minFac_prime (by omega : x ≠ 1)
    have hl := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega : 0 < x) hn).trans hk)
    exact ⟨hx,hk,hn,hy,mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,hl⟩,pp,hs⟩⟩
  have hh := factor_charge hy hyK hp hall
  have hKn : (K:ℝ) ≤ a*(N:ℝ) := by exact_mod_cast hK
  have hl := load_pos P
  calc
    _ ≤ 2*(k:ℝ)*V.card*(8*Real.log (Y+1:ℕ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 16*(k:ℝ)*(V.card*Real.log (Y+1:ℕ)) := by ring
    _ ≤ 16*(k:ℝ)*(4*K*loadP P) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 16*(k:ℝ)*(4*(a*(N:ℝ))*loadP P) := by gcongr
    _ = (N:ℝ)*(64*a*k*loadP P) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hm

set_option maxHeartbeats 1800000 in
theorem separated (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ L : ℕ, 1 ≤ L → N ≤ a*(N-L) →
      ∀ S : Finset ℕ,
        ((Ioc L N ∩ S).card:ℝ)*Real.log (N+1:ℕ) ≤ 800*N →
        ∀ C : Finset ℕ,
        (∀ x ∈ C, 2 ≤ x ∧ x ≤ a*N ∧ ¬ x.Prime ∧ saturated S N x.minFac) →
        (k:ℝ)*C.card * Real.log (N+1:ℕ) ≤ N := by
  classical
  let R := 64*(a:ℝ)*k
  obtain ⟨D,hd,hD⟩ := log_start (16000*(a:ℝ)^2*k)
  obtain ⟨b,hb,hb'⟩ := log_start (2000*(a:ℝ)*D)
  obtain ⟨c,_,hc'⟩ := log_start (2000*(a:ℝ)^2*(R+1+a*R^2))
  refine ⟨(b+c)+D^8,?_⟩
  intro N hn L hL hgap S hwin C hC
  let T := Real.log (N+1:ℕ)
  let K := a*N
  let U := Ioc L N \ S
  let V := Ioc L N ∩ S
  have hN : 1 ≤ N := by omega
  have hNK : N ≤ K := Nat.le_mul_of_pos_left _ ha
  have hna : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hr : 1 ≤ R := by
    have hnk : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold R
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hna) hnk
  have ht₁ : 2000*(a:ℝ)*D < T := hb' N (by omega)
  have ht₂ : 2000*(a:ℝ)^2*(R+1+a*R^2) ≤ T := (hc' N (by omega)).le
  have ht₃ : 1600*(a:ℝ) ≤ T := by
    have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (a:ℝ))]
  have ht₄ : T ≤ N := by
    unfold T
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)+1 by positivity)]
  have hv : (U.card:ℝ)+(V.card:ℝ) = ((N-L:ℕ):ℝ) := by
    have hu : U.card + V.card = N-L := by
      unfold U V
      rw [card_sdiff_add_card_inter,Nat.card_Ioc]
    exact_mod_cast hu
  have hg : (N:ℝ) ≤ a*((N-L:ℕ):ℝ) := by exact_mod_cast hgap
  obtain ⟨Y,hy,hY,hl,hy'⟩ := root_bounds hN
  have hm : loadP (obstructing S N Y) * T ≤ 2000*a :=
    few_small hna hn' ht₃ (by positivity : (0:ℝ) ≤ V.card) (load_pos _)
      hg hv hwin hy' (class_mass hy hL)
  have hx : (K.sqrt:ℝ)^2 ≤ (a:ℝ)*N := by exact_mod_cast Nat.sqrt_le' K
  have hlarge : R * loadP (obstructing S N K.sqrt) ≤ 1 :=
    few_large hna hn' ht₂ ht₄ (by positivity : (0:ℝ) ≤ V.card) hr (load_pos _)
      hg hwin hx (large_mass hL)
  let A := C.filter fun x => x.minFac ≤ Y
  let B := C \ A
  have ha' : 2*(k:ℝ)*A.card*T ≤ N := by
    apply small_total S ha hd (by omega : D^8 ≤ K) (le_refl K) (hD D le_rfl).le ht₁ hm
    intro x h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨hx,hk,hn,hs'⟩ := hC x h
    exact ⟨hx,hk,hn,hp,hs'⟩
  have hb'' : 2*(k:ℝ)*B.card*T ≤ N := by
    apply large_total S hy (hY.trans hNK) (le_refl K) hl hlarge
    intro x h
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    have hp : Y < x.minFac := lt_of_not_ge fun he => hn (mem_filter.mpr ⟨h,he⟩)
    obtain ⟨hx,hk,hn,hs'⟩ := hC x h
    exact ⟨hx,hk,hn,hp,hs'⟩
  have he : (B.card:ℝ) + (A.card:ℝ) = C.card := by
    exact_mod_cast (show B.card + A.card = C.card from card_sdiff_add_card_eq_card (filter_subset _ _))
  change (k:ℝ)*C.card*T ≤ N
  rw [←he]
  linarith

end
end WindowCount

open Finset WindowCount PrefixMass ResidueBounds OMA.S_oeis_a360931_c2

/- The upper bound on the size of W, rather than membership in W,
is enough to send every occupied label above n to a hole. -/
theorem terminal_bound (n N : ℕ) (hN : 1 ≤ N) :
    let f := fun i => a (i+1)
    let S := (range n).image f
    ((Ioc n N ∩ S).card:ℝ)*Real.log (N+1:ℕ) ≤ 800*(N:ℝ) := by
  intro f S
  obtain ⟨inj,pos,choose,_⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1.orbit_facts
  let W := seen f N n
  have hcard : W.card ≤ n :=
    (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_range _)))
  have hsub : Ioc n N ∩ S ⊆ W \ Icc 1 W.card := by
    intro x hx
    obtain ⟨hi,hs⟩ := mem_inter.mp hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hx₂⟩,fun h =>
      (not_le.mpr hx₁) ((mem_Icc.mp h).2.trans hcard)⟩
  have hle : (Ioc n N ∩ S).card ≤ holes W := by
    rw [holes_eq]
    exact card_le_card hsub
  have ht := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega) :
    (1:ℝ) ≤ ((N+1:ℕ):ℝ))
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle :
    ((Ioc n N ∩ S).card:ℝ) ≤ holes W) ht).trans (strong_uniform inj pos choose hN n)

theorem composite_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℕ, ∀ n ≥ b,
    let S := (range n).image (fun i => a (i+1))
    ∀ C : Finset ℕ,
      (∀ x ∈ C, 2 ≤ x ∧ x ≤ 2*n ∧ ¬ x.Prime ∧ saturated S (n+n/16) x.minFac) →
      (k:ℝ)*C.card*Real.log (2*n+1:ℕ) ≤ n := by
  obtain ⟨b,hb⟩ := WindowCount.separated 34 (4*k) (by decide) (by omega)
  refine ⟨b+32,?_⟩
  intro n hn S C hc
  let N := n+n/16
  have hN : 1 ≤ N := by unfold N; omega
  have hnN : n ≤ N := by unfold N; omega
  have hNn : N ≤ 2*n := by unfold N; omega
  have hgap : N ≤ 34*(N-n) := by unfold N; omega
  have hc' : ∀ x ∈ C, 2 ≤ x ∧ x ≤ 34*N ∧ ¬ x.Prime ∧ saturated S N x.minFac := by
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc x hx
    exact ⟨h₁,by omega,h₃,h₄⟩
  have h := hb N (by omega) n (by omega) hgap S (terminal_bound n N hN) C hc'
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have hlog : Real.log (2*n+1:ℕ) ≤ 2*Real.log (N+1:ℕ) := by
    have he : 2*n+1 ≤ (N+1)^2 := by nlinarith
    have h' := Real.log_le_log (by positivity : (0:ℝ) < ((2*n+1:ℕ):ℝ))
      (by exact_mod_cast he : ((2*n+1:ℕ):ℝ) ≤ ((N+1:ℕ):ℝ)^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h'
  have hN' : (N:ℝ) ≤ 2*n := by exact_mod_cast hNn
  linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ)*C.card by positivity)]

theorem OMA.solution : OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro k hk
  exact composite_bound k hk
