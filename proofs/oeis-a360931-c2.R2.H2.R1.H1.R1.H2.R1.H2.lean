import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931, Sudharsan Rajendiran.
-- Target: https://github.com/lefttosolve2/open-math-agents/pull/425866
-- The earlier orbit conversion credits @PythonProgrammer77 and @samyycX.
-- Prior A360931 work on crossings by @sunidhiashtekar and density by @DoyeonKim3604.

/-!
Uniform control of old omissions in A360931.

Transfer the tail bound at time 2n to every prefix s above n/16 by
bounding the holes in the occupied part of the terminal interval.
A window of length floor(n/32) then exposes two different popular
offsets. The greedy rule excludes two residue classes for the old
omissions. The resulting second moment gives an inverse square of
the logarithm, leaving one logarithm to absorb any fixed factor k.
For shorter prefixes the interval of possible omissions is empty.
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

theorem complementary {A B : Finset ℕ} {N Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ range N) (hb : B ⊆ range N)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y →
      (∃ r < p, ∀ a ∈ A, a % p ≠ r) ∨ (∃ r < p, ∀ b ∈ B, b % p ≠ r)) :
    (A.card:ℝ) * B.card * Real.log (Y+1:ℕ) ≤ 2 * ((N:ℝ) + (Y:ℝ)^4)^2 := by
  classical
  let U := (Icc 2 Y).filter Nat.Prime
  let P := U.filter (fun p => ∃ r < p, ∀ a ∈ A, a % p ≠ r)
  let Q := U \ P
  have hp : primeSet P := fun _ he => (mem_filter.mp (mem_filter.mp he).1).2
  have hq : primeSet Q := fun _ he => (mem_filter.mp (mem_sdiff.mp he).1).2
  have hc : covers P Q Y := by
    intro p pp hle
    have hu : p ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,hle⟩,pp⟩
    by_cases he : p ∈ P
    · exact mem_union_left Q he
    · exact mem_union_right P (mem_sdiff.mpr ⟨hu,he⟩)
  have hav : ∀ p ∈ P, ∃ r < p, ∀ a ∈ A, a % p ≠ r := fun _ he => (mem_filter.mp he).2
  have hbv : ∀ p ∈ Q, ∃ r < p, ∀ b ∈ B, b % p ≠ r := by
    intro p he
    obtain ⟨hu,hn⟩ := mem_sdiff.mp he
    have hle := (mem_Icc.mp (mem_filter.mp hu).1).2
    exact (h _ (hq p he) hle).resolve_left (fun hh => hn (mem_filter.mpr ⟨hu,hh⟩))
  choose! r hr hr' using hav
  choose! s hs hs' using hbv
  have hma := sieve hp hr hy ha hr'
  have hmb := sieve hq hs hy hb hs'
  have hl := (log_add_one_le_harmonic Y).trans (mass_product hc)
  calc
    _ ≤ (A.card:ℝ) * B.card * (2 * (mass P Y * mass Q Y)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2 * ((A.card:ℝ) * mass P Y * (B.card * mass Q Y)) := by ring
    _ ≤ _ := by
      have hm := mass_ge (P:=Q) hy
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hma hmb (mul_nonneg (by positivity) (zero_le_one.trans hm))
          (by positivity)) (by norm_num)

def threshold (N Y b : ℕ) : Prop :=
  2 * (((N+1:ℕ):ℝ) + (Y:ℝ)^4)^2 < ((b+1:ℕ):ℝ)^2 * Real.log (Y+1:ℕ)

theorem small_side {N Y b : ℕ} (hy : 1 ≤ Y) (ht : threshold N Y b)
    (A B : Finset ℕ) (ha : ∀ a ∈ A, a ≤ N) (hb : ∀ x ∈ B, x ≤ N)
    (h : ∀ p : ℕ, p.Prime → (∃ r, ∀ a ∈ A, ¬ a ≡ r [MOD p]) ∨
      (∃ r, ∀ x ∈ B, ¬ x ≡ r [MOD p])) :
    A.card ≤ b ∨ B.card ≤ b := by
  have hi : A ⊆ range (N+1) := fun _ he => mem_range.mpr (Nat.lt_succ_of_le (ha _ he))
  have hj : B ⊆ range (N+1) := fun _ he => mem_range.mpr (Nat.lt_succ_of_le (hb _ he))
  have hs : ∀ p : ℕ, p.Prime → p ≤ Y →
      (∃ r < p, ∀ a ∈ A, a % p ≠ r) ∨ (∃ r < p, ∀ x ∈ B, x % p ≠ r) := by
    intro p pp _
    rcases h p pp with ⟨r,hr⟩|⟨r,hr⟩
    · exact Or.inl ⟨r%p,Nat.mod_lt _ pp.pos,hr⟩
    · exact Or.inr ⟨r%p,Nat.mod_lt _ pp.pos,hr⟩
  have hl := complementary hy hi hj hs
  by_contra! hm
  apply (not_le.mpr ht)
  apply le_trans _ hl
  have hh : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast hm.1) (by exact_mod_cast hm.2) (by positivity) (by positivity)) hh

/-- Split any finite set in chronological order, leaving one unit of
distance between the two selected pieces. -/
theorem spaced_split (S : Finset ℕ) (b : ℕ) (hs : 2*b+2 < S.card) :
    ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ b < A.card ∧ b < B.card ∧
      ∀ i ∈ A, ∀ j ∈ B, i+1 < j := by
  classical
  let L := fun k => S.filter (fun i => i < k)
  have h : ∃ k : ℕ, b < (L k).card := by
    refine ⟨S.sup id + 1,?_⟩
    have he : L (S.sup id + 1) = S := by
      apply filter_true_of_mem
      exact fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)
    rw [he]
    omega
  let k := Nat.find h
  have hk : b < (L k).card := Nat.find_spec h
  have hk0 : 0 < k := by
    by_contra! hh
    have : k = 0 := by omega
    simp [this,L] at hk
  let B := S.filter (fun j => k < j)
  have hprev : (L (k-1)).card ≤ b := le_of_not_gt (Nat.find_min h (show k-1 < k by omega))
  have sub : S ⊆ insert k (insert (k-1) (L (k-1) ∪ B)) := by
    intro i hi
    simp only [L,B,mem_insert,mem_union, mem_filter]
    by_cases hi' : i < k-1
    · exact Or.inr (Or.inr (Or.inl ⟨hi,hi'⟩))
    by_cases hi'' : k < i
    · exact Or.inr (Or.inr (Or.inr ⟨hi,hi''⟩))
    omega
  have bB : b < B.card := by
    have m := card_le_card sub
    have l := card_insert_le k (insert (k-1) (L (k-1) ∪ B))
    have r := card_insert_le (k-1) (L (k-1) ∪ B)
    have u := card_union_le (L (k-1)) B
    omega
  refine ⟨L k,B,filter_subset _ _,filter_subset _ _,hk,bB,?_⟩
  intro i hi j hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

/-- In a crossing from x through an intermediate value y to an output
above N, every subsequent low value past y must avoid y's class modulo
each prime divisor of x. -/
theorem lag_control {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N Y b : ℕ} (hy : 1 ≤ Y) (ht : threshold N Y b) :
    ∀ S : Finset ℕ, (∀ i ∈ S, f i ≤ N ∧ N < f (i+2)) →
      S.card ≤ 2 * b + 2 := by
  intro S hs
  by_contra! many
  obtain ⟨A,B,hA,hB,ha,hb,space⟩ := spaced_split S _ many
  have h₁ : ∀ u ∈ A.image f, u ≤ N := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (hs i (hA hi)).1
  have h₂ : ∀ v ∈ B.image f, v ≤ N := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (hs j (hB hj)).1
  have h₃ : ∀ p : ℕ, p.Prime → (∃ r, ∀ x ∈ A.image f, ¬ x ≡ r [MOD p]) ∨
      (∃ r, ∀ x ∈ B.image f, ¬ x ≡ r [MOD p]) := by
    intro p hp
    by_cases h : ∃ i ∈ A, p ∣ f i
    · obtain ⟨i,hi,hd⟩ := h
      refine Or.inr ⟨f (i+1),?_⟩
      intro x hx he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have lt := space i hi j hj
      have hl := choose i _ (pos j) (fun l hl eq => by have := inj eq; omega)
        ⟨p,hp,hd,he.symm⟩
      exact (not_le.mpr (hs i (hA hi)).2) (hl.trans (hs j (hB hj)).1)
    · refine Or.inl ⟨0,?_⟩
      intro x hx he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact h ⟨i,hi,Nat.modEq_zero_iff_dvd.mp he⟩
  have h := small_side hy ht _ _ h₁ h₂ h₃
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj] at h
  omega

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

-- Large local differences occur rarely among bounded windows.
namespace GreedyRises
open OMA.S_oeis_a360931_c2 Finset ResidueBounds
noncomputable section
def F (i : ℕ) := a (i + 1)
def Eligible (f : ℕ → ℕ) (i z : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]
def LeastRule (f : ℕ → ℕ) := ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) → Eligible f i z → f (i+2) ≤ z
structure Good (f : ℕ → ℕ) : Prop where
  inj : Function.Injective f
  pos : ∀ i, 2 ≤ f i
  eligible : ∀ i, Eligible f i (f (i+2))
  choose : LeastRule f

theorem goodF : Good F := by
  obtain ⟨hi,hp,hc,hv,_⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1.orbit_facts
  exact ⟨hi,hp,hv,hc⟩

variable {f : ℕ → ℕ}
theorem ceiling (hf : Good f) {p i j : ℕ} (hp : p.Prime) (hd : p ∣ f i)
    (hij : i < j) (h : f (i+1) ≡ f (j+1) [MOD p]) : f (i+2) ≤ f (j+1) := by
  apply hf.choose i _ (hf.pos _) _ ⟨p, hp, hd, h⟩
  exact fun k hk hke => (by have := hf.inj hke; omega)

def Crosses (f : ℕ → ℕ) (t i : ℕ) := f (i+1) ≤ t ∧ t < f (i+2)

theorem cross_inj (hf : Good f) {t p i j : ℕ} (hp : p.Prime)
    (hi : Crosses f t i) (hj : Crosses f t j) (hdi : p ∣ f i) (hdj : p ∣ f j)
    (h : f (i+1) % p = f (j+1) % p) : i = j := by
  rcases lt_trichotomy i j with hjj | e | hii
  · exact False.elim ((not_le.mpr hi.2) ((ceiling hf hp hdi hjj h).trans hj.1))
  · exact e
  · exact False.elim ((not_le.mpr hj.2) ((ceiling hf hp hdj hii h.symm).trans hi.1))

theorem cross_bound (hf : Good f) {t p : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (hs : ∀ i ∈ s, Crosses f t i ∧ p ∣ f i) : s.card ≤ p := by
  let g := fun i => f (i+1) % p
  have hinj : Set.InjOn g s := by
    intro i hi j hj hij
    exact cross_inj hf hp (hs i hi).1 (hs j hj).1 (hs i hi).2 (hs j hj).2 hij
  rw [← card_image_of_injOn hinj, ← card_range p]
  apply card_le_card
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  exact mem_range.mpr (Nat.mod_lt _ hp.pos)

def tag (f : ℕ → ℕ) (i : ℕ) := ((f i).minFac,f (i+1) % (f i).minFac)

theorem tag_ceiling (hf : Good f) {i j : ℕ} (hij : i < j) (he : tag f i = tag f j) :
    f (i+2) ≤ f (j+1) := by
  have hp : (f i).minFac.Prime := Nat.minFac_prime (by have := hf.pos i; omega)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply ceiling hf hp (Nat.minFac_dvd _) hij
  rw [← h₁] at h₂
  exact h₂

theorem tag_range (hf : Good f) {L i : ℕ} (h : (f i).minFac ≤ L) :
    tag f i ∈ range (L+1) ×ˢ range (L+1) := by
  have hp : (f i).minFac.Prime := Nat.minFac_prime (by have := hf.pos i; omega)
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.mod_lt (f (i+1)) hp.pos).le.trans h))⟩

/-- Distinct starts of an upward crossing cannot share the same tag.
Count all the cutoffs passed by each rise, even if its endpoint is unbounded. -/
theorem big_rises (hf : Good f) (S : Finset ℕ) {N L D : ℕ}
    (hs : ∀ i ∈ S, (f i).minFac ≤ L ∧ f (i+1) ≤ N ∧ f (i+1)+D ≤ f (i+2)) :
    S.card * D ≤ (N+D) * ((L+1)*(L+1)) := by
  let a := fun v : ℕ × ℕ => (f (v.1+1)+v.2,tag f v.1)
  let H := S ×ˢ range D
  have sep {v w : ℕ × ℕ} (hv : v ∈ H) (_hw : w ∈ H) (he : a v = a w) : w.1 ≤ v.1 := by
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    have hlt := mem_range.mp hd
    have hu := (hs _ hi).2.2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    by_contra! hn
    have := tag_ceiling hf hn h₂
    omega
  have hinj : Set.InjOn a H := by
    intro v hv w hw he
    have h₁ := Nat.le_antisymm (sep hw hv he.symm) (sep hv hw he)
    have h₂ := (Prod.mk.inj he).1
    rw [h₁] at h₂
    exact Prod.ext h₁ (Nat.add_left_cancel h₂)
  have hsub : H.image a ⊆ range (N+D) ×ˢ range (L+1) ×ˢ range (L+1) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.add_lt_add_of_le_of_lt
      (hs _ hi).2.1 (mem_range.mp hd)),tag_range hf (hs _ hi).1⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj] at h
  simpa only [H,card_product,card_range] using h

theorem drops_separated (hf : Good f) {i j K D : ℕ}
    (hd : f (i+3) + K*D < f (i+2))
    (hr : ∀ u < K, f (i+u+4) ≤ f (i+u+3)+D)
    (hi : i+2 ≤ j) (hj : j ≤ i+K+2) (ht : tag f i = tag f j) : False := by
  have hac : ∀ u ≤ K, f (i+u+3) ≤ f (i+3)+u*D := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have hh := hr u hu
      have h' := ih (by omega)
      rw [Nat.succ_mul,show i+u.succ+3 = i+u+4 by omega]
      omega
  have lo := tag_ceiling hf (by omega : i < j) ht
  have hu : j-(i+2) ≤ K := by omega
  have h := hac _ hu
  rw [show i+(j-(i+2))+3 = j+1 by omega] at h
  have := Nat.mul_le_mul_right D hu
  omega

theorem big_drops (hf : Good f) (S : Finset ℕ) {m L K D : ℕ}
    (hs : ∀ i ∈ S, i < m ∧ (f i).minFac ≤ L ∧ f (i+3) + K*D < f (i+2) ∧
      ∀ u < K, f (i+u+4) ≤ f (i+u+3)+D) :
    S.card * K ≤ (m+K) * (2*((L+1)*(L+1))) := by
  let a := fun v : ℕ × ℕ => (v.1+v.2,v.1%2,tag f v.1)
  let H := S ×ˢ range K
  have sep {v w : ℕ × ℕ} (hv : v ∈ H) (_hw : w ∈ H) (he : a v = a w) : w.1 ≤ v.1 := by
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    have hlt := mem_range.mp hd
    have hh := (hs _ hi).2.2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨hmod,htag⟩ := Prod.mk.inj h₂
    by_contra! hn
    exact drops_separated hf hh.1 hh.2 (by omega) (by omega) htag
  have hinj : Set.InjOn a H := by
    intro v hv w hw he
    have h₁ := Nat.le_antisymm (sep hw hv he.symm) (sep hv hw he)
    have h₂ := (Prod.mk.inj he).1
    rw [h₁] at h₂
    exact Prod.ext h₁ (Nat.add_left_cancel h₂)
  have hsub : H.image a ⊆ range (m+K) ×ˢ range 2 ×ˢ range (L+1) ×ˢ range (L+1) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.add_lt_add_of_le_of_lt
      (hs _ hi).1.le (mem_range.mp hd)),mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),tag_range hf (hs _ hi).2.1⟩⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj] at h
  simpa only [H,card_product,card_range] using h

theorem minfac_limit (hf : Good f) (k : ℕ) :
    ∃ L ≥ 1, ∃ b : ℕ, ∀ N ≥ b, ∀ S : Finset ℕ,
      (∀ i ∈ S, f i ≤ N ∧ L < (f i).minFac) → k*S.card ≤ N := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (4*(k:ℝ)))
  let L := m+1
  have hL : 1 ≤ L := Nat.succ_pos _
  let P := (Icc 2 L).filter Nat.Prime
  have hP : primeSet P := fun _ h => (mem_filter.mp h).2
  have hc : covers P ∅ L := by
    intro p hp h
    exact mem_union_left ∅ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩)
  have he : mass ∅ L = 1 := by
    have hh : family ∅ L = {∅} := by
      ext s
      rw [family,mem_filter,mem_powerset,subset_empty,mem_singleton]
      exact and_iff_left_of_imp (by rintro rfl; simpa [M] using hL)
    rw [mass,hh,sum_singleton,M,prod_empty,Nat.cast_one,div_one]
  have hl : 4*(k:ℝ) ≤ Real.log (L+1:ℕ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hm.le.trans (by exact_mod_cast (show m ≤ L+1 by dsimp [L]; omega))
  have hh := hl.trans ((log_add_one_le_harmonic L).trans (mass_product hc))
  rw [he,mul_one] at hh
  refine ⟨L,hL,L^4+1,?_⟩
  intro N hN S hs
  have ha : S.image f ⊆ range (N+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (hs _ hi).1)
  have hav : ∀ p ∈ P, ∀ x ∈ S.image f, x % p ≠ 0 := by
    intro p hp x hx h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hle := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hx := Nat.minFac_le_of_dvd (hP p hp).two_le (Nat.dvd_of_mod_eq_zero h)
    have := (hs i hi).2
    omega
  have hsieve := sieve (r:=fun _ => 0) hP (fun p h => (hP p h).pos) hL ha hav
  rw [card_image_of_injective _ hf.inj,Nat.cast_add,Nat.cast_one] at hsieve
  have h1 : (L:ℝ)^4 + 1 ≤ N := by exact_mod_cast hN
  have h2 : (k:ℝ) * S.card ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) S.card)]
  exact_mod_cast h2

theorem local_drops (hf : Good f) (S : Finset ℕ) {N L K D : ℕ}
    (hs : ∀ i ∈ S, (∀ u < K, f (i+u) ≤ N) ∧ (f i).minFac ≤ L ∧ f (i+3) + K*D < f (i+2) ∧
      ∀ u < K, f (i+u+4) ≤ f (i+u+3)+D) :
    S.card * K ≤ (N+1) * (2*((L+1)*(L+1))) := by
  let a := fun v : ℕ × ℕ => (f (v.1+v.2),v.1%2,tag f v.1)
  let H := S ×ˢ range K
  have sep {v w : ℕ × ℕ} (hv : v ∈ H) (_hw : w ∈ H) (he : a v = a w) : w.1 ≤ v.1 := by
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    have hlt := mem_range.mp hd
    have hh := (hs _ hi).2.2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have htime := hf.inj h₁
    obtain ⟨hmod,htag⟩ := Prod.mk.inj h₂
    by_contra! hn
    exact drops_separated hf hh.1 hh.2 (by omega) (by omega) htag
  have hinj : Set.InjOn a H := by
    intro v hv w hw he
    have h₁ := Nat.le_antisymm (sep hw hv he.symm) (sep hv hw he)
    have h₂ := hf.inj (Prod.mk.inj he).1
    rw [h₁] at h₂
    exact Prod.ext h₁ (Nat.add_left_cancel h₂)
  have hsub : H.image a ⊆ range (N+1) ×ˢ range 2 ×ˢ range (L+1) ×ˢ range (L+1) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hd⟩ := mem_product.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((hs _ hi).1 _ (mem_range.mp hd))),mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),tag_range hf (hs _ hi).2.1⟩⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj] at h
  simpa only [H,card_product,card_range] using h

theorem rise_limit (hf : Good f) (k : ℕ) :
    ∃ D ≥ 1, ∃ b : ℕ, ∀ N ≥ b, ∀ S : Finset ℕ,
      (∀ i ∈ S, f i ≤ N ∧ f (i+1) ≤ N ∧ f (i+1)+D < f (i+2)) →
      k*S.card ≤ N := by
  obtain ⟨L,_,b,hb⟩ := minfac_limit hf (2*k)
  let d := (L+1)*(L+1)
  let D := 4*(k+1)*d
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨D,by dsimp [D]; exact Nat.mul_pos (by positivity) hd,max b D,?_⟩
  intro N hn S h
  have hN : D ≤ N := by omega
  let A := S.filter fun i => (f i).minFac ≤ L
  let B := S \ A
  have hB : 2*k*B.card ≤ N := by
    apply hb N (by omega)
    intro i hi
    obtain ⟨hi,ha⟩ := mem_sdiff.mp hi
    exact ⟨(h i hi).1,lt_of_not_ge (fun he => ha (mem_filter.mpr ⟨hi,he⟩))⟩
  have ha : A.card * D ≤ (N+D)*d := by
    apply big_rises hf
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact ⟨hl,(h i hi).2.1,(h i hi).2.2.le⟩
  have hA : 2*k*A.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*d by positivity)
    calc
      _ = A.card * (4*k*d) := by ring
      _ ≤ A.card * D := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      _ ≤ _ := ha.trans (by rw [← mul_assoc N 2 d]; exact Nat.mul_le_mul_right d (by omega))
  have hs : B.card + A.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [←hs]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem local_limit (hf : Good f) (k : ℕ) :
    ∃ B W b : ℕ, ∀ N ≥ b, ∀ S : Finset ℕ,
      (∀ i ∈ S, (∀ u ≤ W, f (i+u) ≤ N) ∧
        (f (i+3) + B < f (i+2) ∨ f (i+2) + B < f (i+3))) →
      k*S.card ≤ N := by
  obtain ⟨L,_,b,hb⟩ := minfac_limit hf (3*k)
  let d := (L+1)*(L+1)
  let K := 12*(k+1)*d
  have hd : 0 < d := by dsimp [d]; positivity
  have hk : 1 ≤ K := Nat.mul_pos (by positivity) hd
  obtain ⟨D,_,c,hc⟩ := rise_limit hf (3*k*(K+2))
  refine ⟨K*D,K+2,b+c+1,?_⟩
  intro N hn S hs
  let E := (S ×ˢ range (K+2)).image (fun v => v.1+v.2)
  let J := E.filter fun i => f i ≤ N ∧ f (i+1) ≤ N ∧ f (i+1)+D < f (i+2)
  let X := (J ×ˢ range (K+2)).image (fun v => v.1-v.2)
  let R := S.filter fun i => L < (f i).minFac
  let A := S \ (X ∪ R)
  have hX : 3*k*X.card ≤ N := by
    have le : X.card ≤ J.card*(K+2) := by
      apply card_image_le.trans
      rw [card_product,card_range]
    apply (Nat.mul_le_mul_left (3*k) le).trans
    rw [Nat.mul_comm J.card,←Nat.mul_assoc]
    exact hc N (by omega) J (fun _ h => (mem_filter.mp h).2)
  have hR : 3*k*R.card ≤ N := by
    apply hb N (by omega)
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact ⟨(hs i hi).1 0 (by omega),hl⟩
  have ha : A.card * K ≤ (N+1)*(2*d) := by
    apply local_drops hf A (D:=D)
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hv := hs i hi
    have hm : (f i).minFac ≤ L := by
      exact le_of_not_gt fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    have hdown : ∀ u < K+2, f (i+u+2) ≤ f (i+u+1)+D := by
      intro u hu
      by_contra! h
      apply hn
      apply mem_union_left
      have hj : i+u ∈ J := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(i,u),
          mem_product.mpr ⟨hi,mem_range.mpr hu⟩,rfl⟩,hv.1 u hu.le,?_,h⟩
        rw [Nat.add_assoc]
        exact hv.1 _ hu
      exact mem_image.mpr ⟨(i+u,u),mem_product.mpr ⟨hj,mem_range.mpr hu⟩,Nat.add_sub_cancel _ _⟩
    refine ⟨fun u hu => hv.1 u (by omega),hm,?_,?_⟩
    · have h := hdown 1 (by omega)
      have hl := Nat.le_mul_of_pos_left D hk
      rw [show i+1+2 = i+3 by omega,show i+1+1 = i+2 by omega] at h
      exact hv.2.resolve_right (by omega)
    · intro u hu
      have h := hdown (u+2) (by omega)
      rwa [show i+(u+2)+2 = i+u+4 by omega,show i+(u+2)+1 = i+u+3 by omega] at h
  have hA : 3*k*A.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*d by positivity)
    calc
      _ = A.card * (12*k*d) := by ring
      _ ≤ A.card * K := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      _ ≤ _ := ha.trans (by
        rw [← mul_assoc (N+1) 2 d,← mul_assoc N 4 d]
        exact Nat.mul_le_mul_right d (by omega))
  have hsub : S ⊆ A ∪ (X ∪ R) := by
    intro i hi
    by_cases h : i ∈ X ∪ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have ht := (card_le_card hsub).trans (card_union_le _ _)
  have hu := card_union_le X R
  apply (Nat.mul_le_mul_left k (ht.trans (Nat.add_le_add_left hu _))).trans
  nlinarith

end
end GreedyRises

namespace GreedyRises
open Finset ResidueBounds
noncomputable section
variable {f : ℕ → ℕ}

theorem thresholds_exist (k : ℕ) :
    ∃ Y ≥ 1, ∃ b : ℕ, ∀ N ≥ b, ∃ d : ℕ, threshold N Y d ∧ k*(2*d+2) ≤ N := by
  let c := 4*(k+1)
  have hc : 0 < c := by dsimp [c]; omega
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (8 * (c:ℝ)^2))
  let Y := m+1
  have hy : 1 ≤ Y := Nat.succ_pos _
  have hlog : 8*(c:ℝ)^2 ≤ Real.log (Y+1:ℕ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hm.le.trans (by exact_mod_cast (show m ≤ Y+1 by dsimp [Y]; omega))
  refine ⟨Y,hy,Y^4+1+c,?_⟩
  intro N hN
  let d := N/c
  have hd : d*c ≤ N := Nat.div_mul_le_self _ _
  have hdc : N < (d+1)*c := by
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self d)
  refine ⟨d,?_,?_⟩
  · have h₁ : ((N+1:ℕ):ℝ)+(Y:ℝ)^4 ≤ 2*N := by
      exact_mod_cast (by omega : N+1+Y^4 ≤ 2*N)
    have h₂ : (N:ℝ) < ((d+1:ℕ):ℝ)*c := by exact_mod_cast hdc
    unfold threshold
    calc
      _ ≤ 2 * ((2:ℝ)*N)^2 := by gcongr
      _ < 2 * ((2:ℝ)*(((d+1:ℕ):ℝ)*c))^2 := by gcongr
      _ = ((d+1:ℕ):ℝ)^2 * (8 * (c:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
  · have hc' : c ≤ N := by omega
    dsimp only [c] at hd hc'
    nlinarith

theorem lag_limit (hf : Good f) (k : ℕ) :
    ∃ b : ℕ, ∀ N ≥ b, ∀ S : Finset ℕ,
      (∀ i ∈ S, f i ≤ N ∧ N < f (i+2)) → k*S.card ≤ N := by
  obtain ⟨Y,hy,b,hb⟩ := thresholds_exist k
  refine ⟨b,?_⟩
  intro N hn S hs
  obtain ⟨d,hd,hk⟩ := hb N hn
  exact (Nat.mul_le_mul_left k (lag_control hf.inj hf.pos hf.choose hy hd S hs)).trans hk

theorem first_exit {N i W : ℕ} (hi : f i ≤ N) (hi' : f (i+1) ≤ N)
    (h : ¬ ∀ u ≤ W, f (i+u) ≤ N) :
    ∃ j ≤ W, f (i+j) ≤ N ∧ N < f (i+j+2) := by
  by_contra! hno
  apply h
  intro u hu
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hlow : u < 2
    · interval_cases u
      · exact hi
      · exact hi'
    let j := u-2
    have hj : j < u := by dsimp [j]; omega
    have he := hno j (by omega) (ih j hj (by omega))
    rwa [show i+j+2 = i+u by dsimp [j]; omega] at he

theorem adjacent_limit (hf : Good f) (k : ℕ) :
    ∃ B b : ℕ, ∀ N ≥ b, ∀ S : Finset ℕ,
      (∀ i ∈ S, f i ≤ N ∧ f (i+1) ≤ N ∧
        (f (i+3) + B < f (i+2) ∨ f (i+2) + B < f (i+3))) →
      k*S.card ≤ N := by
  classical
  obtain ⟨B,W,b,hb⟩ := local_limit hf (2*k)
  obtain ⟨c,hc⟩ := lag_limit hf (2*k*(W+1))
  refine ⟨B,b+c,?_⟩
  intro N hn S hs
  let A := S.filter fun i => ∀ u ≤ W, f (i+u) ≤ N
  let E := (S ×ˢ range (W+1)).image (fun v => v.1+v.2)
  let J := E.filter (fun j => f j ≤ N ∧ N < f (j+2))
  let X := (J ×ˢ range (W+1)).image (fun v => v.1-v.2)
  have ha : 2*k*A.card ≤ N := by
    apply hb N (by omega)
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    exact ⟨hu,(hs _ hi).2.2⟩
  have hx : 2*k*X.card ≤ N := by
    have hh : X.card ≤ J.card*(W+1) := by
      apply card_image_le.trans
      rw [card_product,card_range]
    apply (Nat.mul_le_mul_left (2*k) hh).trans
    rw [Nat.mul_comm J.card,←Nat.mul_assoc]
    exact hc N (by omega) J (fun _ h => (mem_filter.mp h).2)
  have hsub : S ⊆ A ∪ X := by
    intro i hi
    by_cases h : ∀ u ≤ W, f (i+u) ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨j,hj,hf⟩ := first_exit (hs i hi).1 (hs i hi).2.1 h
    have hj' := mem_range.mpr (Nat.lt_succ_of_le hj)
    have he : i+j ∈ E := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj'⟩,rfl⟩
    have hjm : i+j ∈ J := mem_filter.mpr ⟨he,hf⟩
    exact mem_union_right _ (mem_image.mpr ⟨(i+j,j),mem_product.mpr
      ⟨hjm,hj'⟩,Nat.add_sub_cancel _ _⟩)
  apply (Nat.mul_le_mul_left k ((card_le_card hsub).trans (card_union_le _ _))).trans
  nlinarith

end
end GreedyRises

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

end
end WindowCount

-- Two different offsets yield two excluded classes for many primes.
namespace DoubleClass
open Finset ResidueBounds
noncomputable section

def admissible (r : ℕ → ℕ × ℕ) (p : ℕ) :=
  (r p).1 < p ∧ (r p).2 < p ∧ (r p).1 ≠ (r p).2

def omitted (r : ℕ → ℕ × ℕ) (p x : ℕ) := x = (r p).1 ∨ x = (r p).2

instance (r : ℕ → ℕ × ℕ) (p x : ℕ) : Decidable (omitted r p x) := by
  unfold omitted
  infer_instance

def step (r : ℕ → ℕ × ℕ) (p x : ℕ) : ℝ :=
  if omitted r p x then 2-(p:ℝ) else 2

def kernel (r : ℕ → ℕ × ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, step r p (n%p)

theorem mean_step {r : ℕ → ℕ × ℕ} {p : ℕ} (hr : admissible r p) :
    ∑ i ∈ range p, step r p i = 0 := by
  have h : ∀ i, step r p i = 2 - (if i = (r p).1 then (p:ℝ) else 0)
      - (if i = (r p).2 then (p:ℝ) else 0) := by
    intro i
    by_cases e : i = (r p).1
    · subst i; simp [step,omitted,hr.2.2]
    by_cases e' : i = (r p).2 <;> simp [step,omitted,e,e',hr.2.2.symm]
  simp only [h,sum_sub_distrib]
  simp [hr.1,hr.2.1]
  ring

theorem square_step {r : ℕ → ℕ × ℕ} {p : ℕ} (hr : admissible r p) :
    ∑ i ∈ range p, step r p i * step r p i = p * (2*((p:ℝ)-2)) := by
  have h : ∀ i, step r p i * step r p i =
      4 + (if i = (r p).1 then (p:ℝ)^2 - 4*p else 0)
        + (if i = (r p).2 then (p:ℝ)^2 - 4*p else 0) := by
    intro i
    by_cases e : i = (r p).1
    · subst i; simp [step,omitted,hr.2.2]; ring
    by_cases e' : i = (r p).2 <;> simp [step,omitted,e,e',hr.2.2.symm] <;> ring
  simp only [h,sum_add_distrib]
  simp [hr.1,hr.2.1]
  ring

theorem abs_kernel_le (r : ℕ → ℕ × ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
    |kernel r s n| ≤ (M s:ℝ) := by
  unfold kernel M
  rw [Finset.abs_prod,Nat.cast_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hs _ hp).two_le
  unfold step
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem diag {r : ℕ → ℕ × ℕ} {s : Finset ℕ} (hs : primeSet s) (hr : ∀ p ∈ s, admissible r p) :
    ∑ n ∈ range (M s), kernel r s n * kernel r s n ≤ (M s:ℝ) * M s * (2:ℝ)^s.card := by
  unfold kernel
  simp only [← prod_mul_distrib]
  rw [split_product hs (fun p x => step r p x * step r p x)]
  unfold M
  rw [Nat.cast_prod, ← prod_mul_distrib, ← prod_const (s := s) (b := (2:ℝ)), ← prod_mul_distrib]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg fun i _ => mul_self_nonneg _
  · intro p hp
    rw [square_step (hr p hp)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) p]

theorem pad (r : ℕ → ℕ × ℕ) {s u : Finset ℕ} (h : s ⊆ u) (n : ℕ) :
    kernel r s n = ∏ p ∈ u, (if p ∈ s then step r p (n%p) else 1) := by
  rw [← prod_filter]
  have he : u.filter (· ∈ s) = s := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => h hp)
  rw [he]
  rfl

theorem offdiag {r : ℕ → ℕ × ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
    (hr : ∀ p ∈ s ∪ t, admissible r p) (ne : s ≠ t) :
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

def weight (r : ℕ → ℕ × ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  kernel r s n / (M s:ℝ)

theorem norm_weight (r : ℕ → ℕ × ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
    |weight r s n| ≤ 1 := by
  have hp := mpos hs
  rw [weight, abs_div, abs_of_pos (by positivity : 0 < (M s:ℝ))]
  exact (div_le_one (by positivity)).mpr (abs_kernel_le r hs n)

theorem periodic_weight (r : ℕ → ℕ × ℕ) {s u : Finset ℕ} (hs : s ⊆ u) (n : ℕ) :
    weight r s (n + M u) = weight r s n := by
  unfold weight kernel
  congr 1
  apply prod_congr rfl
  intro p hp
  exact congrArg (step r p) (Nat.modEq_iff_dvd.mpr (by
    rw [Nat.cast_add, show (n:ℤ) - ((n:ℤ)+M u) = -(M u:ℤ) by ring]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun p => p) (hs hp)))) :
      n + M u ≡ n [MOD p])

theorem covariance {r : ℕ → ℕ × ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
    (hr : ∀ p ∈ s ∪ t, admissible r p) {Y : ℕ} (hsY : M s ≤ Y) (htY : M t ≤ Y)
    (N : ℕ) :
    ∑ i ∈ range N, weight r s i * weight r t i ≤
      N * (if s = t then (2:ℝ)^s.card / M s else 0) + (Y:ℝ)^2 := by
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
      rw [mul_div_cancel₀ _ (by positivity : (M s:ℝ) ≠ 0)]
      apply (div_le_iff₀ (by positivity)).mpr
      exact hd.trans_eq (by ring)
    · rw [if_neg e,offdiag hs ht hr e, zero_div,mul_zero]

def densityWeight (P : Finset ℕ) (Y : ℕ) := ∑ s ∈ family P Y, (2:ℝ)^s.card / M s

theorem weight_ge {P : Finset ℕ} {Y : ℕ} (hy : 1 ≤ Y) : 1 ≤ densityWeight P Y := by
  have h : ∅ ∈ family P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [M] using hy⟩
  have he := single_le_sum (f:=fun s => (2:ℝ)^s.card / M s) (fun _ _ => by positivity) h
  simpa only [M,prod_empty,Nat.cast_one,div_one,card_empty,pow_zero,densityWeight] using he

theorem second_moment {r : ℕ → ℕ × ℕ} {P : Finset ℕ} (hp : primeSet P)
    (hr : ∀ p ∈ P, admissible r p) (N Y : ℕ) :
    ∑ i ∈ range N, (∑ s ∈ family P Y, weight r s i)^2 ≤
      N * densityWeight P Y + (Y:ℝ)^4 := by
  let D := family P Y
  have hh (s) (hs : s ∈ D) (t) (ht : t ∈ D) :
      ∑ i ∈ range N, weight r s i * weight r t i ≤
        N * (if s = t then (2:ℝ)^s.card / M s else 0) + (Y:ℝ)^2 := by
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
        (N * (if s = t then (2:ℝ)^s.card / M s else 0) + (Y:ℝ)^2) :=
      sum_le_sum fun s hs => sum_le_sum fun t ht => hh s hs t ht
    _ = N * densityWeight P Y + (D.card:ℝ)^2 * (Y:ℝ)^2 := by
      have hx (s) (hs : s ∈ D) :
          ∑ t ∈ D, ((N:ℝ) * (if s = t then (2:ℝ)^s.card / M s else 0) + (Y:ℝ)^2) =
          (N:ℝ) * ((2:ℝ)^s.card / M s) + D.card * (Y:ℝ)^2 := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq_of_mem D s _ hs, sum_const,nsmul_eq_mul]
      rw [sum_congr rfl hx,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      unfold densityWeight
      dsimp only [D]
      ring
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      rw [show (Y:ℝ)^4 = (Y:ℝ)^2*(Y:ℝ)^2 by ring]
      gcongr

theorem sieve {r : ℕ → ℕ × ℕ} {P A : Finset ℕ} (hp : primeSet P)
    (hr : ∀ p ∈ P, admissible r p) {N Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ range N) (hav : ∀ p ∈ P, ∀ a ∈ A, ¬ omitted r p (a % p)) :
    A.card * densityWeight P Y ≤ (N:ℝ) + (Y:ℝ)^4 := by
  have heq (i) (hi : i ∈ A) : ∑ s ∈ family P Y, weight r s i = densityWeight P Y := by
    apply sum_congr rfl
    intro s hs
    have hk : kernel r s i = (2:ℝ)^s.card := by
      unfold kernel
      rw [← prod_const (s:=s) (b:=(2:ℝ))]
      apply prod_congr rfl
      intro p h
      exact if_neg (hav p (fam_sub hs h) _ hi)
    rw [weight,hk]
  have hle : (A.card:ℝ) * (densityWeight P Y)^2 ≤ N * densityWeight P Y + (Y:ℝ)^4 := by
    calc
      _ = ∑ _i ∈ A, (densityWeight P Y)^2 := by simp only [sum_const,nsmul_eq_mul]
      _ = ∑ i ∈ A, (∑ s ∈ family P Y, weight r s i)^2 := by
        exact sum_congr rfl fun i hi => congrArg (·^2) (heq _ hi).symm
      _ ≤ ∑ i ∈ range N, (∑ s ∈ family P Y, weight r s i)^2 :=
        sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
      _ ≤ _ := second_moment hp hr N Y
  have hm : 1 ≤ densityWeight P Y := weight_ge hy
  apply le_of_mul_le_mul_right _ (by linarith : 0 < densityWeight P Y)
  rw [mul_assoc,←sq,add_mul]
  exact hle.trans (add_le_add (le_refl _) (le_mul_of_one_le_right (by positivity) hm))

theorem product_pair {s t : Finset ℕ} :
    M s * M t = (M (s ∩ t))^2 * M ((s ∪ t) \ (s ∩ t)) := by
  have h : s ∩ t ⊆ s ∪ t := subset_trans inter_subset_left subset_union_left
  have hu : M (s ∪ t) * M (s ∩ t) = M s * M t := prod_union_inter
  have hs : M ((s ∪ t) \ (s ∩ t)) * M (s ∩ t) = M (s ∪ t) := prod_sdiff h
  rw [←hu,←hs]
  ring

theorem recover {a b c d : Prop} (j : a ∧ b ↔ c ∧ d)
    (k : (a ∨ b) ∧ ¬(a ∧ b) ↔ (c ∨ d) ∧ ¬(c ∧ d))
    (l : a ∧ ¬b ↔ c ∧ ¬d) : (a ↔ c) ∧ (b ↔ d) := by
  grind

set_option maxHeartbeats 1400000 in
theorem square_mass {P : Finset ℕ} (hp : primeSet P) (Y : ℕ) :
    (mass P Y)^2 ≤ 2 * densityWeight P (Y^2) := by
  let A := family P Y ×ˢ family P Y
  let B : Finset (ℕ × (Σ _ : Finset ℕ, Finset ℕ)) :=
    Icc 1 (Y^2) ×ˢ (family P (Y^2)).sigma (fun s => s.powerset)
  let g : Finset ℕ × Finset ℕ → (ℕ × (Σ _ : Finset ℕ, Finset ℕ)) := fun z =>
    (M (z.1 ∩ z.2), ⟨(z.1 ∪ z.2) \ (z.1 ∩ z.2), z.1 \ z.2⟩)
  have inc : A.image g ⊆ B := by
    apply image_subset_iff.mpr
    rintro ⟨s,t⟩ h
    obtain ⟨hs,ht⟩ := mem_product.mp h
    have h₁ := (mem_filter.mp hs).2
    have h₂ := (mem_filter.mp ht).2
    have h₃ : primeSet (s ∩ t) := fun p e => fam_prime hp hs _ (mem_inter.mp e).1
    have h₄ : (s ∪ t) \ (s ∩ t) ⊆ P :=
      subset_trans sdiff_subset (union_subset (fam_sub hs) (fam_sub ht))
    have h₅ : primeSet ((s ∪ t) \ (s ∩ t)) := fun p e => hp p (h₄ e)
    have hprod : (M (s ∩ t))^2 * M ((s ∪ t) \ (s ∩ t)) ≤ Y^2 := by
      rw [←product_pair,sq]
      exact Nat.mul_le_mul h₁ h₂
    have hb := mpos h₃
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hb,?_⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr h₄,?_⟩,mem_powerset.mpr ?_⟩⟩
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        ((Nat.le_mul_of_pos_right _ (mpos h₅)).trans hprod)
    · exact (Nat.le_mul_of_pos_left _ (pow_pos hb 2)).trans hprod
    · intro p h
      obtain ⟨h,h'⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun he => h' (mem_inter.mp he).2⟩
  have hi : Set.InjOn g A := by
    rintro ⟨s,t⟩ h ⟨u,v⟩ h' eq
    have h₁ : M (s ∩ t) = M (u ∩ v) := congrArg Prod.fst eq
    have h₂ : (s ∪ t) \ (s ∩ t) = (u ∪ v) \ (u ∩ v) :=
      congrArg (fun z => z.2.1) eq
    have h₃ : s \ t = u \ v := congrArg (fun z => z.2.2) eq
    have hs : primeSet (s ∩ t) := fun p e =>
      fam_prime hp (mem_product.mp h).1 p (mem_inter.mp e).1
    have hu : primeSet (u ∩ v) := fun p e =>
      fam_prime hp (mem_product.mp h').1 p (mem_inter.mp e).1
    have he : s ∩ t = u ∩ v := by
      have e := congrArg Nat.primeFactors h₁
      simpa only [M,Nat.primeFactors_prod hs,Nat.primeFactors_prod hu] using e
    have mem (p : ℕ) : (p ∈ s ↔ p ∈ u) ∧ (p ∈ t ↔ p ∈ v) := by
      have j := Finset.ext_iff.mp he p
      have k := Finset.ext_iff.mp h₂ p
      have l := Finset.ext_iff.mp h₃ p
      simp only [mem_sdiff,mem_union,mem_inter] at j k l
      exact recover j k l
    exact Prod.ext (Finset.ext fun p => (mem p).1) (Finset.ext fun p => (mem p).2)
  let F : (ℕ × (Σ _ : Finset ℕ, Finset ℕ)) → ℝ := fun v =>
    (1:ℝ) / (v.1:ℝ)^2 * (1 / M v.2.1)
  have hm : 0 ≤ densityWeight P (Y^2) := by unfold densityWeight; positivity
  calc
    _ = ∑ z ∈ A, (1:ℝ) / ((M z.1 * M z.2:ℕ):ℝ) := by
      simp only [sq,A,mass,sum_product,sum_mul_sum,Nat.cast_mul,one_div,mul_inv]
    _ = ∑ v ∈ A.image g, F v := by
      rw [sum_image hi]
      apply sum_congr rfl
      rintro ⟨s,t⟩ _
      simp only [g,F,product_pair,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv]
    _ ≤ ∑ v ∈ B, F v := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by unfold F; positivity)
    _ = (∑ k ∈ Icc 1 (Y^2), (1:ℝ) / (k:ℝ)^2) * densityWeight P (Y^2) := by
      simp only [B,F,sum_product,sum_sigma,sum_const,card_powerset,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,densityWeight,← sum_mul,← mul_sum]
      simp only [div_eq_mul_inv,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (invsq_le _) hm

theorem submass {P B C : Finset ℕ} (hp : primeSet P) (h : P ⊆ B ∪ C) (Y : ℕ) :
    mass P Y ≤ mass B Y * mass C Y := by
  let g := fun s : Finset ℕ => (s ∩ B, s \ (s ∩ B))
  have he (s : Finset ℕ) : M (g s).1 * M (g s).2 = M s := by
    rw [mul_comm]
    exact prod_sdiff inter_subset_left
  have hi : Set.InjOn g (family P Y) := by
    have recov : ∀ s, (g s).1 ∪ (g s).2 = s := by
      intro s
      ext p
      simp only [g,mem_union,mem_inter,mem_sdiff]
      tauto
    intro s _ t _ e
    exact (recov s).symm.trans ((congrArg (fun z : Finset ℕ × Finset ℕ => z.1 ∪ z.2) e).trans
      (recov t))
  have inc : (family P Y).image g ⊆ family B Y ×ˢ family C Y := by
    apply image_subset_iff.mpr
    intro s hs
    have h₁ := (mem_filter.mp hs).2
    have h₂ := mpos (fam_prime hp hs)
    have h₃ : M (g s).1 ∣ M s := ⟨M (g s).2,(he s).symm⟩
    have h₄ : M (g s).2 ∣ M s := ⟨M (g s).1,by rw [mul_comm,he]⟩
    have h₅ : (g s).2 ⊆ C := by
      intro p e
      obtain ⟨e,hn⟩ := mem_sdiff.mp e
      exact (mem_union.mp (h (fam_sub hs e))).resolve_left (fun hm => hn (mem_inter.mpr ⟨e,hm⟩))
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(Nat.le_of_dvd h₂ h₃).trans h₁⟩,
       mem_filter.mpr ⟨mem_powerset.mpr h₅,(Nat.le_of_dvd h₂ h₄).trans h₁⟩⟩
  let F : Finset ℕ × Finset ℕ → ℝ := fun z => (1:ℝ) / M z.1 * (1 / M z.2)
  calc
    _ = ∑ v ∈ (family P Y).image g, F v := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro s _
      simp only [F,div_mul_div_comm,one_mul,←Nat.cast_mul,he]
    _ ≤ ∑ v ∈ family B Y ×ˢ family C Y, F v :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by unfold F;positivity)
    _ = _ := by simp only [F,sum_product,mass,sum_mul_sum]

theorem finite_mass {P : Finset ℕ} (hp : primeSet P) (Y : ℕ) :
    mass P Y ≤ (2:ℝ)^P.card := by
  calc
    _ ≤ ∑ _s ∈ family P Y, (1:ℝ) := by
      apply sum_le_sum
      intro s hs
      exact (div_le_one (by exact_mod_cast mpos (fam_prime hp hs) : (0:ℝ) < M s)).mpr
        (by exact_mod_cast mpos (fam_prime hp hs))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_le_card (show family P Y ⊆ P.powerset from filter_subset _ _)
      rw [card_powerset] at he
      exact_mod_cast he

theorem combine_bound {A B C a b c d v x y z t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (_hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) (ht : 0 ≤ t)
    (hs : t ≤ 2*(a*(b*(c*d)))) (hw : a^2 ≤ 2*v)
    (hu : A*v ≤ x) (hi : B*b ≤ y) (hj : C*c ≤ z) :
    A * (B*C*t)^2 ≤ 8*x*(y*z*d)^2 := by
  calc
    _ ≤ A * (B*C*(2*(a*(b*(c*d)))))^2 := by gcongr
    _ = 4*A*a^2*((B*b)*(C*c)*d)^2 := by ring
    _ ≤ 4*A*(2*v)*(y*z*d)^2 := by gcongr
    _ = 8*(A*v)*(y*z*d)^2 := by ring
    _ ≤ _ := by gcongr

/- Three sets, two missing classes on the first. A prime up to Y may
instead miss one class on a witness set, or be at most D. -/
set_option maxHeartbeats 2000000 in
theorem combined {A B C : Finset ℕ} {N b c d e D Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ range N) (hb : B ⊆ Ioc b c) (hc : C ⊆ Ioc d e)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y → D < p →
      (∃ i < p, ∃ j < p, i ≠ j ∧ ∀ x ∈ A, x % p ≠ i ∧ x % p ≠ j) ∨
      (∀ x ∈ B, ¬ p ∣ x) ∨ (∀ x ∈ C, ¬ p ∣ x)) :
    (A.card:ℝ) * ((B.card:ℝ)*C.card*Real.log (Y+1:ℕ))^2 ≤
      8*((N:ℝ)+((↑(Y^2:ℕ):ℝ))^4) *
      ((((c-b:ℕ):ℝ)+(Y:ℝ)^4)*(((e-d:ℕ):ℝ)+(Y:ℝ)^4)*(2:ℝ)^D)^2 := by
  classical
  let U := (Icc 2 Y).filter Nat.Prime
  let P := U.filter fun p => ∃ i < p, ∃ j < p, i ≠ j ∧ ∀ x ∈ A, x % p ≠ i ∧ x % p ≠ j
  let Q := U.filter fun p => ∀ x ∈ B, ¬ p ∣ x
  let R := U.filter fun p => ∀ x ∈ C, ¬ p ∣ x
  let W := U.filter fun p => p ≤ D
  have hu : primeSet U := fun _ he => (mem_filter.mp he).2
  have hp : primeSet P := fun _ he => hu _ (mem_filter.mp he).1
  have hq : primeSet Q := fun _ he => hu _ (mem_filter.mp he).1
  have hr : primeSet R := fun _ he => hu _ (mem_filter.mp he).1
  have hw : primeSet W := fun _ he => hu _ (mem_filter.mp he).1
  have hcover : covers P (Q ∪ (R ∪ W)) Y := by
    intro p pp he
    have hu' : p ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,he⟩,pp⟩
    simp only [mem_union]
    by_cases le : p ≤ D
    · exact .inr (.inr (.inr (mem_filter.mpr ⟨hu',le⟩)))
    rcases h p pp he (by omega) with h|h|h
    · exact .inl (mem_filter.mpr ⟨hu',h⟩)
    · exact .inr (.inl (mem_filter.mpr ⟨hu',h⟩))
    · exact .inr (.inr (.inl (mem_filter.mpr ⟨hu',h⟩)))
  have he : ∀ p ∈ P, ∃ i < p, ∃ j < p, i ≠ j ∧ ∀ x ∈ A, x % p ≠ i ∧ x % p ≠ j :=
    fun _ e => (mem_filter.mp e).2
  choose! i hi j hj hij hh using he
  let r := fun p => (i p,j p)
  have hres : ∀ p ∈ P, admissible r p :=
    fun p e => ⟨hi p e,hj p e,hij p e⟩
  have hno : ∀ p ∈ P, ∀ x ∈ A, ¬ omitted r p (x % p) :=
    fun p e x hx => not_or_intro (hh p e x hx).1 (hh p e x hx).2
  have hma := sieve hp hres (by exact pow_pos (show 0 < Y by omega) 2 : 1 ≤ Y^2) ha hno
  have hmb := interval_sieve hq hy hb (fun p he => ⟨0,(hq p he).pos,fun x hx e =>
    (mem_filter.mp he).2 x hx (Nat.dvd_of_mod_eq_zero e)⟩)
  have hmc := interval_sieve hr hy hc (fun p he => ⟨0,(hr p he).pos,fun x hx e =>
    (mem_filter.mp he).2 x hx (Nat.dvd_of_mod_eq_zero e)⟩)
  have hsmall : mass W Y ≤ (2:ℝ)^D := by
    apply (finite_mass hw Y).trans
    have hs : W ⊆ Icc 1 D := by
      intro p h
      exact mem_Icc.mpr ⟨(hw _ h).pos,(mem_filter.mp h).2⟩
    have hcard : W.card ≤ D := by simpa using card_le_card hs
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hm (S : Finset ℕ) : 0 ≤ mass S Y := zero_le_one.trans (mass_ge hy)
  have hl : Real.log (Y+1:ℕ) ≤ 2*(mass P Y*(mass Q Y*(mass R Y*(2:ℝ)^D))) := by
    apply ((log_add_one_le_harmonic Y).trans (mass_product hcover)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (hm P)
    apply (submass (union_prime hq (union_prime hr hw)) (Subset.refl _) Y).trans
    apply mul_le_mul_of_nonneg_left _ (hm Q)
    apply (submass (union_prime hr hw) (Subset.refl _) Y).trans
    exact mul_le_mul_of_nonneg_left hsmall (hm R)
  have ht : 0 ≤ Real.log (Y+1:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  have hv : 0 ≤ densityWeight P (Y^2) := by unfold densityWeight; positivity
  exact combine_bound (by positivity) (by positivity) (by positivity)
    (hm _) (hm _) (hm _) (by positivity) hv (by positivity) (by positivity)
    (by positivity) ht hl (square_mass hp Y) hma hmb hmc

theorem shifted_residue {p x y K u : ℕ} (hp : x % p = 0) (he : x + u = y+K)
    (hu : u < p) : (y+K) % p = u := by
  rw [←he,Nat.add_mod,hp,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hu]

theorem two_offsets {f : ℕ → ℕ}
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {A B C : Finset ℕ} {b c r t K u v D Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ Icc 2 r \ (range t).image f)
    (hb : B ⊆ Ioc b c) (hc : C ⊆ Ioc b c)
    (hu : u ≤ D) (hv : v ≤ D) (hne : u ≠ v)
    (hs : ∀ x ∈ B, ∃ i : ℕ, i+1 < t ∧ f i = x ∧ x+u = f (i+1)+K ∧ r < f (i+2))
    (hs' : ∀ x ∈ C, ∃ i : ℕ, i+1 < t ∧ f i = x ∧ x+v = f (i+1)+K ∧ r < f (i+2)) :
    (A.card:ℝ) * ((B.card:ℝ)*C.card*Real.log (Y+1:ℕ))^2 ≤
      8*(((r+1:ℕ):ℝ)+((↑(Y^2:ℕ):ℝ))^4) *
      ((((c-b:ℕ):ℝ)+(Y:ℝ)^4)*(((c-b:ℕ):ℝ)+(Y:ℝ)^4)*(2:ℝ)^D)^2 := by
  have ha' : A ⊆ range (r+1) := by
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_sdiff.mp (ha hz)).1).2)
  apply combined hy ha' hb hc
  intro p pp _ hdp
  by_cases h₁ : ∀ x ∈ B, ¬ p ∣ x
  · exact .inr (.inl h₁)
  by_cases h₂ : ∀ x ∈ C, ¬ p ∣ x
  · exact .inr (.inr h₂)
  push Not at h₁ h₂
  obtain ⟨x,hx,hpx⟩ := h₁
  obtain ⟨y,hy',hpy⟩ := h₂
  obtain ⟨i,hi,rfl,hui,hzi⟩ := hs x hx
  obtain ⟨j,hj,rfl,hvj,hzj⟩ := hs' y hy'
  have hn : f (i+1) % p ≠ f (j+1) % p := by
    intro e
    have hι := shifted_residue (Nat.mod_eq_zero_of_dvd hpx) hui (hu.trans_lt hdp)
    have hκ := shifted_residue (Nat.mod_eq_zero_of_dvd hpy) hvj (hv.trans_lt hdp)
    rw [Nat.add_mod,e,←Nat.add_mod,hκ] at hι
    exact hne hι.symm
  refine .inl ⟨_,Nat.mod_lt _ pp.pos,_,Nat.mod_lt _ pp.pos,hn,?_⟩
  intro z hz
  obtain ⟨hr,hfresh⟩ := mem_sdiff.mp (ha hz)
  obtain ⟨hz₂,hzr⟩ := mem_Icc.mp hr
  have fresh : ∀ k < t, f k ≠ z := fun k h e =>
    hfresh (mem_image.mpr ⟨k,mem_range.mpr h,e⟩)
  constructor
  · intro h
    exact (not_le.mpr hzi) ((choose i z hz₂ (fun k hk => fresh k (by omega))
      ⟨p,pp,hpx,h.symm⟩).trans hzr)
  · intro h
    exact (not_le.mpr hzj) ((choose j z hz₂ (fun k hk => fresh k (by omega))
      ⟨p,pp,hpy,h.symm⟩).trans hzr)

end
end DoubleClass

-- Force both offsets in any fixed final proportion of a dense prefix.
namespace FarWindow
open Finset GreedyRises DoubleClass WindowCount
noncomputable section

variable {f : ℕ → ℕ}

def high (f : ℕ → ℕ) (N : ℕ) := (range N).filter (fun i => N < f i)
def bad (f : ℕ → ℕ) (N D : ℕ) := (range N).filter fun i =>
  f (i+1)+D < f i ∨ f i + D < f (i+1)

theorem bad_limit (hf : Good f) (k : ℕ) :
    ∃ D b : ℕ, ∀ N ≥ b,
      k*(bad f N D).card ≤ N + k*(2+2*(high f N).card) := by
  obtain ⟨D,b,h⟩ := adjacent_limit hf k
  refine ⟨D,b,?_⟩
  intro N hn
  let A := (range N).filter fun i => f i ≤ N ∧ f (i+1) ≤ N ∧
    (f (i+3) + D < f (i+2) ∨ f (i+2) + D < f (i+3))
  let B := high f N
  have ha : k*A.card ≤ N := h N hn A (fun _ e => (mem_filter.mp e).2)
  have inc : bad f N D ⊆ ((A.image (·+2)) ∪ (range 2)) ∪
      ((B.image (·+2)) ∪ (B.image (·+1))) := by
    intro i hi
    obtain ⟨hin,he⟩ := mem_filter.mp hi
    have hiN := mem_range.mp hin
    by_cases hi₂ : i < 2
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr hi₂))
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    by_cases hj : N < f j
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩,rfl⟩))
    by_cases hj' : N < f (j+1)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨j+1,mem_filter.mpr ⟨mem_range.mpr (by omega),hj'⟩,rfl⟩))
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,he⟩,rfl⟩))
  have hle : (bad f N D).card ≤ A.card + (2+2*B.card) := by
    have ht := (card_le_card inc).trans (card_union_le _ _)
    have hl := (card_union_le (A.image (·+2)) (range 2)).trans
      (Nat.add_le_add_right card_image_le _)
    have hr := (card_union_le (B.image (·+2)) (B.image (·+1))).trans
      (Nat.add_le_add card_image_le card_image_le)
    rw [card_range] at hl
    omega
  exact (Nat.mul_le_mul_left k hle).trans (by rw [mul_add];exact Nat.add_le_add_right ha _)

def clean (f : ℕ → ℕ) (N D : ℕ) (X : Finset ℕ) :=
  (range N).filter fun i => f i ∈ X ∧ i+3 < N ∧ i ∉ bad f N D ∧
    i+1 ∉ bad f N D ∧ i+2 ∉ bad f N D

theorem clean_count (hf : Good f) {X : Finset ℕ} {N : ℕ} (hx : X ⊆ Icc 1 N)
    (D : ℕ) :
    X.card ≤ (clean f N D X).card + (high f N).card + 3 + 3*(bad f N D).card := by
  let A := (range N).filter (fun i => f i ∈ X)
  let S := (range N).image f
  let W := S.filter fun x => x ≤ N
  have hw : W ⊆ Icc 1 N := by
    intro x h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨by have := hf.pos i; omega,h'⟩
  have he : W.card + (high f N).card = N := by
    rw [show W = ((range N).filter (fun i => f i ≤ N)).image f from by
      ext x
      simp only [W,S,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,h⟩
        exact ⟨i,⟨hi,h⟩,rfl⟩
      · rintro ⟨i,⟨hi,h⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,h⟩,card_image_of_injective _ hf.inj]
    simpa [high] using card_filter_add_card_filter_not (s:=range N) (fun i => f i ≤ N)
  have inc : X ⊆ A.image f ∪ (Icc 1 N \ W) := by
    intro x h
    by_cases h' : x ∈ W
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp h').1
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx h,h'⟩)
  have ha := (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  rw [card_sdiff_of_subset hw,Nat.card_Icc] at ha
  let B := bad f N D
  let U := (B ×ˢ range 3).image (fun z : ℕ × ℕ => z.1-z.2)
  have hu : U.card ≤ B.card * 3 := card_image_le.trans (by rw [card_product,card_range])
  have sub : A ⊆ (clean f N D X ∪ Ico (N-3) N) ∪ U := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    by_cases he : i+3 < N
    · have key : ∀ j < 3, i+j ∈ B → i ∈ U := by
        intro j hj h
        exact mem_image.mpr ⟨(i+j,j),mem_product.mpr ⟨h,mem_range.mpr hj⟩,by dsimp; omega⟩
      by_cases e : i ∈ U
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hi,hx,he,fun h => e (key 0 (by decide) h),fun h => e (key 1 (by decide) h),
          fun h => e (key 2 (by decide) h)⟩))
    exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,hi'⟩))
  have h' := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hu))
  rw [Nat.card_Ico] at h'
  unfold B at h'
  omega

theorem clean_diffs {X : Finset ℕ} {N D i : ℕ} (hi : i ∈ clean f N D X) :
    f i ∈ X ∧ i+3 < N ∧ ∀ j ≤ 2,
      f (i+j) ≤ f (i+j+1)+D ∧ f (i+j+1) ≤ f (i+j)+D := by
  obtain ⟨_,hx,hn,ha,hb,hc⟩ := mem_filter.mp hi
  refine ⟨hx,hn,?_⟩
  intro j hj
  have he : i+j ∉ bad f N D := by
    interval_cases j
    · exact ha
    · exact hb
    · exact hc
  by_contra! h
  apply he
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩

theorem popular {S : Finset ℕ} {m : ℕ} (g : ℕ → ℕ) (h : ∀ i ∈ S, g i ≤ m) :
    ∃ u ≤ m, ∃ A ⊆ S, (∀ i ∈ A, g i = u) ∧ S.card ≤ (m+1)*A.card := by
  let w := fun u => (S.filter (fun i => g i = u)).card
  obtain ⟨a,ha,hb⟩ := exists_max_image (range (m+1)) w
    ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨a,Nat.le_of_lt_succ (mem_range.mp ha),_,filter_subset _ S,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  have hc : (↑S : Set ℕ).MapsTo g (range (m+1)) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h i hi))
  calc
    _ = ∑ u ∈ range (m+1), w u := card_eq_sum_card_fiberwise hc
    _ ≤ ∑ _ ∈ range (m+1), w a := sum_le_sum hb
    _ = _ := by simp [w]

theorem dense_count {N P A B C X : ℕ} (hp : 1 ≤ P) (hn : 96*P ≤ N)
    (hA : (N-N/2)/P ≤ X) (hB : 128*P*B ≤ N+128*P*(2+2*C))
    (hC : 128*P*C ≤ N) (he : X ≤ A+C+3+3*B) :
    N ≤ (8*P)*A := by
  have hm : N-N/2 < (X+1)*P :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le hA)
  have ht := Nat.mul_le_mul_left P he
  linarith [show N ≤ 2*(N-N/2) by omega]

theorem prime_obstruction (hf : Good f) {u D i : ℕ}
    (hu : u ≤ 2*D) (hne : u ≠ D) (hx : f i ≡ 1 [MOD (2*D).factorial]) :
    f (i+1) + u ≠ f (i+2) + D := by
  intro h
  obtain ⟨p,hp,hd,he⟩ := hf.eligible i
  have he' : f (i+1) + u ≡ f (i+2) + D [MOD p] := by rw [h]
  have hes : u % p = D % p := he.add_left_cancel he'
  have hle : p ≤ 2*D := by
    by_contra! hl
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hes
    contradiction
  have hh : f i % p = 1 % p := hx.of_dvd (Nat.dvd_factorial hp.pos hle)
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.mod_eq_of_lt hp.one_lt] at hh
  contradiction

theorem scale {N H B C I J t L S : ℝ} (hN : 0 < N)
    (hh : 0 ≤ H) (hb : 0 ≤ B) (hc : 0 ≤ C) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hl : 0 ≤ L) (_ht : 0 ≤ t)
    (hbl : N ≤ I*B) (hcl : N ≤ J*C) (hlog : L ≤ 8*t)
    (h : H*(B*C*t)^2 ≤ 8*(3*N)*((3*N)*(3*N)*S)^2) :
    H*L^2 ≤ 124416*(I*J*S)^2*N := by
  apply le_of_mul_le_mul_right _ (show 0 < N^4 by positivity)
  calc
    _ = H*(N*N*L)^2 := by ring
    _ ≤ H*((I*B)*(J*C)*(8*t))^2 := by gcongr
    _ = H*(B*C*t)^2*(8*I*J)^2 := by ring
    _ ≤ 8*(3*N)*((3*N)*(3*N)*S)^2*(8*I*J)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

end
end FarWindow

namespace WideWindow
open Finset GreedyRises DoubleClass WindowCount FarWindow
noncomputable section

variable {f : ℕ → ℕ}

theorem dense_filter (hf : Good f) {N G D P : ℕ} (hg : G ≤ N) (hp : 1 ≤ P) (hn : 96*P ≤ G)
    (hB : 128*P*(bad f N D).card ≤ G+128*P*(2+2*(high f N).card))
    (hC : 128*P*(high f N).card ≤ G) :
    let X := (Ioc (N-G) N).filter fun x => x%P = 1%P
    G ≤ (8*P)*(clean f N D X).card := by
  intro X
  have hx : X ⊆ Icc 1 N := by
    intro x he
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp he).1
    exact mem_Icc.mpr ⟨by omega,hb⟩
  have ha : (N-(N-G))/P ≤ X.card := progression_lower hp (Nat.mod_lt 1 hp)
  have he : (G-G/2)/P ≤ X.card := (Nat.div_le_div_right (by omega : G-G/2 ≤ N-(N-G))).trans ha
  exact dense_count hp hn he hB hC (clean_count hf hx D)

def sends (f : ℕ → ℕ) (N G K u x : ℕ) :=
  ∃ i : ℕ, i+1 < N ∧ f i = x ∧ x+u = f (i+1)+K ∧ N-2*G < f (i+2)

theorem extract (hf : Good f) {N G D K P j : ℕ} (hg : G ≤ N)
    (hp : 1 ≤ P) (hn : 96*P ≤ G) (hbig : 16*K ≤ G)
    (hd : D ≤ K) (hj : j ≤ 1)
    (hB : 128*P*(bad f N D).card ≤ G+128*P*(2+2*(high f N).card))
    (hC : 128*P*(high f N).card ≤ G) :
    ∃ u ≤ 2*D, u ≠ D ∧
      (∃ i, (f i ≡ 1 [MOD P]) ∧ f (i+j) + u = f (i+j+1) + D) ∧
      ∃ A ⊆ Ioc 0 (N+K), G ≤ (8*P*(2*D+1))*A.card ∧
        ∀ x ∈ A, sends f N G K (u+(K-D)) x := by
  let X := (Ioc (N-G) N).filter fun x => x%P = 1%P
  let S := clean f N D X
  let g := fun i => f (i+j+1)+D - f (i+j)
  have hs : G ≤ 8*P*S.card := dense_filter hf hg hp hn hB hC
  have hb : ∀ i ∈ S, g i ≤ 2*D := by
    intro i hi
    obtain ⟨_,_,ht⟩ := clean_diffs hi
    have := ht j (by omega)
    unfold g
    omega
  obtain ⟨u,hu,A,ha,ha',hc⟩ := popular g hb
  have he (i) (hi : i ∈ A) :
      f i ≡ 1 [MOD P] ∧ f (i+j)+u = f (i+j+1)+D ∧
      f (i+j) ∈ Ioc 0 (N+K) ∧ sends f N G K (u+(K-D)) (f (i+j)) := by
    obtain ⟨hx,hn',ht⟩ := clean_diffs (ha hi)
    obtain ⟨hxi,hm⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hxi
    have h₀ := ht 0 (by decide)
    have h₁ := ht 1 (by decide)
    have h₂ := ht 2 (by decide)
    have hj' := ht j (by omega)
    have hu' := ha' i hi
    dsimp [g] at hu'
    have hpos := hf.pos (i+j)
    refine ⟨hm,by omega,mem_Ioc.mpr ⟨by omega,?_⟩,i+j,by omega,rfl,by omega,?_⟩
    · change f i ≤ f (i+1) + D ∧ f (i+1) ≤ f i+D at h₀
      interval_cases j
      · exact hr.trans (Nat.le_add_right _ _)
      · exact h₀.2.trans (Nat.add_le_add hr hd)
    · change f i ≤ f (i+1) + D ∧ f (i+1) ≤ f i+D at h₀
      change f (i+1) ≤ f (i+2) + D ∧ f (i+2) ≤ f (i+1)+D at h₁
      change f (i+2) ≤ f (i+3) + D ∧ f (i+3) ≤ f (i+2)+D at h₂
      interval_cases j
      · change N-2*G < f (i+2); have := hf.pos (i+2); omega
      · change N-2*G < f (i+3); have := hf.pos (i+3); omega
  have hk : G ≤ 8*P*(2*D+1)*A.card := by
    rw [mul_assoc (8*P)]
    exact hs.trans (Nat.mul_le_mul_left (8*P) hc)
  have hpos : A.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have : A.card = 0 := by omega
    rw [this,mul_zero] at hk
    omega
  obtain ⟨i,hi⟩ := hpos
  have hne : u ≠ D := by
    intro e
    have eq := (he i hi).2.1
    rw [e] at eq
    have := hf.inj (Nat.add_right_cancel eq)
    omega
  let F := fun i => f (i+j)
  have hiF : Function.Injective F := fun a b h => Nat.add_right_cancel (hf.inj h)
  refine ⟨u,hu,hne,⟨i,(he i hi).1,(he i hi).2.1⟩,A.image F,
    image_subset_iff.mpr (fun i h => (he i h).2.2.1),?_,?_⟩
  · rwa [card_image_of_injective _ hiF]
  · intro x h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp h
    exact (he i hi').2.2.2

theorem use_offsets (hf : Good f) {N G K u v I J : ℕ} {B C : Finset ℕ}
    (hN : 1 ≤ N) (hk : K ≤ N) (hu : u ≤ 2*K) (hv : v ≤ 2*K) (hne : u ≠ v)
    (hB : B ⊆ Ioc 0 (N+K)) (hC : C ⊆ Ioc 0 (N+K))
    (hb : N ≤ I*B.card) (hc : N ≤ J*C.card)
    (hbu : ∀ x ∈ B, sends f N G K u x)
    (hcv : ∀ x ∈ C, sends f N G K v x) :
    let A := Icc 2 (N-2*G) \ (range N).image f
    (A.card:ℝ)*Real.log (N+1:ℕ)^2 ≤ ((124416*(I*J*2^(2*K))^2:ℕ):ℝ)*N := by
  intro A
  obtain ⟨Y,hy,hy',hl,_⟩ := root_bounds hN
  have hs := two_offsets hf.choose hy (show A ⊆ Icc 2 (N-2*G) \ (range N).image f from
    Subset.refl _) hB hC hu hv hne (K:=K) hbu hcv
  have hy₈ : ((↑(Y^2:ℕ):ℝ))^4 ≤ N := by
    exact_mod_cast (show (Y^2)^4 ≤ N by rw [←pow_mul]; exact hy')
  have hy₄ : (Y:ℝ)^4 ≤ N := by
    exact_mod_cast (pow_le_pow_right₀ hy (by decide : 4 ≤ 8)).trans hy'
  have h₁ : (((N-2*G+1:ℕ):ℝ)+((↑(Y^2:ℕ):ℝ))^4) ≤ 3*(N:ℝ) := by
    have h : ((N-2*G+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N-2*G+1 ≤ 2*N by omega)
    linarith
  have h₂ : (((N+K-0:ℕ):ℝ)+(Y:ℝ)^4) ≤ 3*(N:ℝ) := by
    have h : ((N+K-0:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N+K-0 ≤ 2*N by omega)
    linarith
  have hl' : 0 ≤ Real.log (N+1:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega))
  have ht : 0 ≤ Real.log (Y+1:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply scale (B:=(B.card:ℝ)) (C:=(C.card:ℝ)) (I:=(I:ℝ)) (J:=(J:ℝ))
    (S:=(2:ℝ)^(2*K)) (by exact_mod_cast hN : (0:ℝ)<N) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hl' ht
    (by exact_mod_cast hb) (by exact_mod_cast hc) hl
  exact hs.trans (by gcongr)

theorem rescale {k N G L B H : ℕ} (hl : 1 ≤ L)
    (hN : N ≤ L*G) (hb : L*k*B ≤ N + L*k*(2+2*H)) :
    k*B ≤ G + k*(2+2*H) := by
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [mul_add L G]
  rw [mul_assoc L k B,mul_assoc L k (2+2*H)] at hb
  omega

set_option maxHeartbeats 1800000 in
theorem far_holes (hf : Good f) (L : ℕ) (hl : 1 ≤ L) :
    ∃ k a b : ℕ, 1 ≤ k ∧ ∀ N G : ℕ, b ≤ G → G ≤ N → N ≤ L*G →
      k*(high f N).card ≤ N →
      (((Icc 2 (N-2*G) \ (range N).image f).card:ℝ))*Real.log (N+1:ℕ)^2 ≤ a*(N:ℝ) := by
  obtain ⟨D,b,hD⟩ := bad_limit hf (L*(128*1))
  let P := (2*D).factorial
  have hp : 1 ≤ P := Nat.factorial_pos _
  obtain ⟨E,c,hE⟩ := bad_limit hf (L*(128*P))
  let K := D+E
  let I := 8*1*(2*D+1)
  let J := 8*P*(2*E+1)
  refine ⟨L*(128*P),124416*(L*I*(L*J)*2^(2*K))^2,b+c+96*P+16*K+1,by exact Nat.mul_pos hl (by omega),?_⟩
  intro N G hn hg hng hN
  have hh : 128*P*(high f N).card ≤ G := by
    apply Nat.le_of_mul_le_mul_left _ hl
    rw [←mul_assoc]
    exact hN.trans hng
  have h₀ : 128*1*(high f N).card ≤ G :=
    (Nat.mul_le_mul_right _ (show 128*1 ≤ 128*P by omega)).trans hh
  obtain ⟨u,hu,hne,_,B,hB,hb,hbu⟩ :=
    extract hf (P:=1) (j:=0) (D:=D) (K:=K) hg le_rfl (by omega) (by omega)
      (by unfold K;omega) (by decide) (rescale hl hng (hD N (by omega))) h₀
  obtain ⟨v,hv,_,⟨i,hi,he⟩,C,hC,hc,hcv⟩ :=
    extract hf (P:=P) (j:=1) (D:=E) (K:=K) hg hp (by omega) (by omega)
      (by unfold K;omega) le_rfl (rescale hl hng (hE N (by omega))) hh
  have hneq : u+(K-D) ≠ v+(K-E) := by
    intro eq
    apply prime_obstruction hf hu hne hi
    change f (i+1)+v = f (i+2)+E at he
    unfold K at eq
    omega
  have hb' : N ≤ L*I*B.card := by
    rw [mul_assoc]
    exact hng.trans (Nat.mul_le_mul_left L hb)
  have hc' : N ≤ L*J*C.card := by
    rw [mul_assoc]
    exact hng.trans (Nat.mul_le_mul_left L hc)
  exact use_offsets hf (by omega) (by omega : K ≤ N)
    (by unfold K;omega) (by unfold K;omega) hneq hB hC hb' hc' hbu hcv

end
end WideWindow

namespace PrimeTiming
open Finset GreedyRises FarWindow PrefixMass WindowCount
noncomputable section

variable {f : ℕ → ℕ}

theorem high_compare (hf : Good f) {s N : ℕ} (hs : s ≤ N) :
    (high f s).card ≤ (high f N).card + holes (seen f N s) := by
  let W := seen f N s
  have hw : W.card ≤ s :=
    (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_range _)))
  have hsub : high f s ⊆ high f N ∪ ((range s).filter fun i => f i ∈ W \ Icc 1 W.card) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases hN : N < f i
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr ((mem_range.mp hi).trans_le hs),hN⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,by omega⟩,
        fun he => (not_le.mpr h) ((mem_Icc.mp he).2.trans hw)⟩⟩)
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  rw [←card_image_of_injective _ hf.inj,holes_eq]
  exact card_le_card (image_subset_iff.mpr (fun i h => (mem_filter.mp h).2))

theorem small_at (hf : Good f) {k L N s : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ L)
    (hn : 1 ≤ N) (hs : s ≤ N) (hn' : N ≤ L*s)
    (ht : 800*((2*L*k:ℕ):ℝ) < Real.log (N+1:ℕ))
    (hh : 2*L*k*(high f N).card ≤ N) :
    k*(high f s).card ≤ s := by
  let d := holes (seen f N s)
  have hb := strong_uniform hf.inj hf.pos hf.choose hn s
  have h₁ : 2*L*k*d ≤ N := by
    have hm := mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α:=ℝ) d)
    change (d:ℝ) * Real.log (N+1:ℕ) ≤ _ at hb
    have h : ((2*L*k:ℕ):ℝ) * d ≤ N := by linarith
    exact_mod_cast h
  have hc : 2*L*k*(high f s).card ≤ N + N :=
    (Nat.mul_le_mul_left _ (high_compare hf hs)).trans
      (by rw [mul_add]; exact Nat.add_le_add hh h₁)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*L by omega)
  rw [←mul_assoc]
  linarith

theorem compare {N L s : ℕ} (h : N ≤ L*s) (hl : L ≤ s) :
    Real.log (N+1:ℕ) ≤ 2*Real.log (s+1:ℕ) := by
  have he : N+1 ≤ (s+1)^2 := by nlinarith [Nat.mul_le_mul_right s hl]
  have ht := Real.log_le_log (by positivity : (0:ℝ) < ((N+1:ℕ):ℝ))
    (by exact_mod_cast he : ((N+1:ℕ):ℝ) ≤ ((s+1:ℕ):ℝ)^2)
  simpa only [Real.log_pow,Nat.cast_ofNat] using ht

end
end PrimeTiming

open Finset GreedyRises PrimeTiming FarWindow WindowCount

/- A fixed relative gap permits the transfer from the last prefix to
all the earlier prefixes at once. The permitted number of high values
is independent of the requested accuracy k. -/
set_option maxHeartbeats 1400000 in
theorem early_omissions (k : ℕ) (hk : 1 ≤ k) :
    ∃ c b : ℕ, 1 ≤ c ∧ ∀ n ≥ b,
      c*(high F (2*n)).card ≤ n → ∀ s ≤ n,
      (k:ℝ)*(Icc 2 (s-n/16) \ (range s).image F).card*Real.log (2*n+1:ℕ) ≤ n := by
  obtain ⟨d,A,b,hd,hwin⟩ := WideWindow.far_holes goodF 128 (by decide)
  obtain ⟨b₁,_,hbig⟩ := log_start (800*((2*128*d:ℕ):ℝ))
  obtain ⟨b₂,_,habs⟩ := log_start (4*(k:ℝ)*A)
  refine ⟨2*128*d,32*(b+128)+b₁+b₂,by omega,?_⟩
  intro n hn hh s hs
  by_cases hlow : s ≤ n/16
  · rw [Nat.sub_eq_zero_of_le hlow, Icc_eq_empty_of_lt (by decide : (0:ℕ) < 2)]
    simp
  let G := n/32
  have hgs : G ≤ s := by unfold G; omega
  have hns : 2*n ≤ 128*s := by omega
  have hsg : s ≤ 128*G := by unfold G; omega
  have hsmall := small_at goodF hd (by decide : 1 ≤ 128) (by omega : 1 ≤ 2*n)
    (by omega : s ≤ 2*n) hns (hbig (2*n) (by omega)) (hh.trans (by omega))
  have hw := hwin s G (by unfold G; omega) hgs hsg hsmall
  let E := Icc 2 (s-n/16) \ (range s).image F
  have hsub : E ⊆ Icc 2 (s-2*G) \ (range s).image F := by
    intro x hx
    obtain ⟨h,he⟩ := mem_sdiff.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hl,by unfold G; omega⟩,he⟩
  let t := Real.log (2*n+1:ℕ)
  have hlarge : 4*(k:ℝ)*A < t := habs (2*n) (by omega)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hlarge
  have hlog : t ≤ 2*Real.log (s+1:ℕ) := PrimeTiming.compare hns (by omega)
  have hsq : (E.card:ℝ)*t^2 ≤ 4*A*(n:ℝ) := by
    calc
      _ ≤ (((Icc 2 (s-2*G) \ (range s).image F).card:ℝ))*(2*Real.log (s+1:ℕ))^2 := by
        exact mul_le_mul (by exact_mod_cast card_le_card hsub)
          (pow_le_pow_left₀ ht.le hlog 2) (sq_nonneg _) (by positivity)
      _ = 4*((((Icc 2 (s-2*G) \ (range s).image F).card:ℝ))*Real.log (s+1:ℕ)^2) := by ring
      _ ≤ 4*(A*(s:ℝ)) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ ≤ 4*(A*(n:ℝ)) := by gcongr
      _ = _ := by ring
  change (k:ℝ)*E.card*t ≤ n
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (k:ℝ)*((E.card:ℝ)*t^2) := by ring
    _ ≤ (k:ℝ)*(4*A*(n:ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (n:ℝ)*(4*k*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge.le (by positivity)

theorem OMA.solution : OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro k hk
  exact early_omissions k hk
