import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931, Sudharsan Rajendiran.
-- Target: https://github.com/lefttosolve2/open-math-agents/pull/425866
-- The earlier orbit conversion credits @PythonProgrammer77 and @samyycX.
-- Prior A360931 work on crossings by @sunidhiashtekar and density by @DoyeonKim3604.

/-!
Short displacements between primes in the A360931 reduction.

Separate small q and write z as mq plus or minus a nonzero d for
the others. The multiplier m is bounded independently of n. The
two forbidden residues modulo primes not dividing md give a sieve
bound for each (m,d). A mean square estimate for the exceptional
prime factors keeps the total cost linear in the displacement range.
Finally any fixed multiple of the square root of the binary logarithm
is eventually below the natural logarithm.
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

end
end ResidueBounds

namespace WindowCount
open Finset ResidueBounds
noncomputable section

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

end
end DoubleClass

namespace AffinePairs
open Finset DoubleClass WindowCount
noncomputable section

theorem avoids {p m u v q z j : ℕ} (hp : p.Prime) (hq : q.Prime) (hz : z.Prime)
    (hpq : p < q) (hpz : p < z) (hj : m*j+u ≡ v [MOD p]) (he : m*q+u = z+v) :
    q % p ≠ 0 ∧ q % p ≠ j := by
  constructor
  · intro h
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h))
  intro h
  have hq' : q ≡ j [MOD p] := by rw [←h];exact (Nat.mod_modEq q p).symm
  have h' := (((hq'.mul_left m).add_right u).trans hj)
  rw [he] at h'
  have hx : z + v ≡ 0 + v [MOD p] := by simpa using h'
  have hz' : z ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' v hx
  exact hpz.ne ((Nat.prime_dvd_prime_iff_eq hp hz).mp (Nat.modEq_zero_iff_dvd.mp hz'))

def form (n Y : ℕ) (r : ℕ × ℕ × ℕ) (q : ℕ) :=
  let m := r.1
  let u := r.2.1
  let v := r.2.2
  1 ≤ m ∧ u ≠ v ∧ q.Prime ∧ Y < q ∧ q ≤ 3*n ∧
    ∃ z : ℕ, z.Prime ∧ Y < z ∧ m*q+u = z+v

def blocks (n Y : ℕ) (r : ℕ × ℕ × ℕ) : Finset ℕ := by
  classical
  exact (range (3*n+1)).filter (form n Y r)

theorem small_part {n Y M : ℕ} (hy : 1 ≤ Y) :
    let Q := ((Ioc Y (n/M)).filter Nat.Prime)
    ((Y:ℝ)+Q.card)*Real.log (Y+1:ℕ) ≤ 4*((n/M:ℕ):ℝ) + 5*(Y:ℝ)^4 := by
  intro Q
  have hq : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ n/M+Y^4 ∧ Y < x.minFac := by
    intro x h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hh⟩ := mem_Ioc.mp h
    exact ⟨hp.pos,by omega,by rw [hp.minFac_eq];exact hl⟩
  have he := rough_interval hy (Nat.le_add_left (Y^4) (n/M)) hq
  rw [Nat.cast_add (n/M),Nat.cast_pow] at he
  have ht : Real.log (Y+1:ℕ) ≤ Y := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ)+1 by positivity)]
  have hs : (Y:ℝ)*Real.log (Y+1:ℕ) ≤ (Y:ℝ)^4 :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Y:ℝ))).trans
      (by rw [←sq]; exact pow_le_pow_right₀ (by exact_mod_cast hy) (by decide))
  linarith

theorem scale_counts {t r N S E Z V U k J : ℝ} (hk : 0 < k) (hne : 0 ≤ N)
    (hr : 0 < r) (hs : 0 ≤ S) (_he : 0 ≤ E) (hu : 0 ≤ U)
    (ht : t ≤ 8*r) (h₁ : 1280*k ≤ t) (h₂ : 16*k*J ≤ r)
    (h₃ : U*t ≤ 8*N) (h₄ : 128*k*V ≤ N)
    (hsub : S ≤ Z+E) (hsmall : Z*r ≤ 4*V+5*U)
    (hen : E*r^2 ≤ J*N) : k*S*t ≤ N := by
  have hA : 160*k*U ≤ N := by
    linarith [mul_le_mul_of_nonneg_right h₁ hu]
  have hB : 16*k*E*r ≤ N := by
    apply le_of_mul_le_mul_right _ hr
    linarith [mul_le_mul_of_nonneg_right h₂ hne,
      mul_le_mul_of_nonneg_left hen hk.le]
  have hC := mul_le_mul_of_nonneg_left ht (show 0 ≤ k*S by positivity)
  have hD := mul_le_mul_of_nonneg_right hsub (show 0 ≤ k*r by positivity)
  linarith [mul_le_mul_of_nonneg_left hsmall hk.le]

end
end AffinePairs

namespace WeightedGaps
open Finset ResidueBounds
noncomputable section

def cost (d : ℕ) := ∏ p ∈ d.primeFactors, (1 + 1/(p:ℝ))

theorem cost_nonneg (d : ℕ) : 0 ≤ cost d := by
  unfold cost
  exact prod_nonneg (fun i _ => by positivity)

theorem mass_cost (d Y : ℕ) : mass d.primeFactors Y ≤ cost d := by
  unfold cost
  rw [prod_one_add]
  calc
    _ = ∑ s ∈ family d.primeFactors Y, ∏ p ∈ s, (1:ℝ)/p := by
      apply sum_congr rfl
      intro s _
      simp [M]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
      prod_nonneg fun p _ => by positivity

def coverMass (s : Finset ℕ) : ℝ := ∏ p ∈ s, (3:ℝ)/p

theorem cap_single (d : ℕ) :
    cost d ^ 2 ≤ ∑ s ∈ d.primeFactors.powerset, coverMass s := by
  calc
    _ = ∏ p ∈ d.primeFactors, (1+1/(p:ℝ))^2 := by rw [cost,prod_pow]
    _ ≤ ∏ p ∈ d.primeFactors, (1+3/(p:ℝ)) := by
      refine prod_le_prod (fun _ _ => sq_nonneg _) ?_
      intro p hp
      have ht : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
      have ht' : 0 < (p:ℝ) := by linarith
      field_simp
      linarith
    _ = _ := by rw [prod_one_add];rfl

def occurs (D : ℕ) (s : Finset ℕ) := (Icc 1 D).filter fun d => s ⊆ d.primeFactors

theorem occur_bound (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ((occurs D s).card:ℝ) ≤ (D:ℝ)/M s := by
  have hp : 0 < M s := prod_pos (fun p h => (mem_Icc.mp (hs h)).1)
  have hd (d) (h : d ∈ occurs D s) : M s ∣ d :=
    dvd_trans (prod_dvd_prod_of_subset s d.primeFactors (fun p => p) (mem_filter.mp h).2) (Nat.prod_primeFactors_dvd d)
  let g := fun d => d / M s
  have he (d) (h : d ∈ occurs D s) : g d * M s = d := Nat.div_mul_cancel (hd d h)
  have hi : Set.InjOn g (occurs D s) := by
    intro x hx y hy eq
    rw [←he x hx,←he y hy,eq]
  have inc : (occurs D s).image g ⊆ Icc 1 (D / M s) := by
    apply image_subset_iff.mpr
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ (hd _ h)) hp,Nat.div_le_div_right h₂⟩
  have hcard : (occurs D s).card ≤ D / M s := by
    simpa [card_image_of_injOn hi] using card_le_card inc
  apply (le_div_iff₀ (by exact_mod_cast hp : 0 < (M s:ℝ))).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hp).mp hcard

theorem cost_total (D : ℕ) : ∑ d ∈ Icc 1 D, (cost d)^2 ≤ D * Real.exp 6 := by
  let P := Icc 1 D
  let F := fun s : Finset ℕ => ∏ p ∈ s, (3:ℝ)/(p:ℝ)^2
  have hm (s : Finset ℕ) : coverMass s / M s = F s := by
    unfold coverMass M F
    rw [Nat.cast_prod,←prod_div_distrib]
    apply prod_congr rfl
    intro p _
    simp only [div_eq_mul_inv,sq,mul_inv_rev]; ring
  have hsmall (d) (hd : d ∈ P) :
      (cost d)^2 ≤ ∑ s ∈ P.powerset, if s ⊆ d.primeFactors then coverMass s else 0 := by
    rw [←sum_filter]
    have he : P.powerset.filter (fun s => s ⊆ d.primeFactors) = d.primeFactors.powerset := by
      ext s
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp fun h => fun p hp =>
        mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors (h hp),
          (Nat.le_of_mem_primeFactors (h hp)).trans (mem_Icc.mp hd).2⟩
    rw [he]
    exact cap_single d
  have hfinal : (∑ s ∈ P.powerset, F s) ≤ Real.exp 6 := by
    have he : ∑ s ∈ P.powerset, F s = ∏ p ∈ P, (1+3/(p:ℝ)^2) := by rw [prod_one_add]
    rw [he]
    apply (Real.prod_one_add_le_exp_sum P (f:=fun p => (3:ℝ)/(p:ℝ)^2)
      (fun _ => by positivity)).trans
    apply Real.exp_le_exp.mpr
    calc
      _ = 3 * (∑ p ∈ P, (1:ℝ)/(p:ℝ)^2) := by
        rw [mul_sum]
        exact sum_congr rfl (fun p _ => by ring)
      _ ≤ _ := by unfold P; linarith [invsq_le D]
  calc
    _ ≤ ∑ d ∈ P, ∑ s ∈ P.powerset, if s ⊆ d.primeFactors then coverMass s else 0 :=
        sum_le_sum hsmall
    _ = ∑ s ∈ P.powerset, ((occurs D s).card:ℝ)*coverMass s := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ ∑ s ∈ P.powerset, (D:ℝ)*F s := by
      apply sum_le_sum
      intro s hs
      rw [←hm,←mul_div_assoc,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (occur_bound D s (mem_powerset.mp hs))
        (by unfold coverMass; exact prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hfinal (by positivity)

end
end WeightedGaps

namespace WeightedGaps
open Finset ResidueBounds DoubleClass AffinePairs
noncomputable section

theorem residue {p m u v : ℕ} (hp : p.Prime) (hc : p.Coprime m) (hne : ¬ u ≡ v [MOD p]) :
    ∃ j < p, 0 ≠ j ∧ m*j + u ≡ v [MOD p] := by
  have hu := Nat.mod_lt u hp.pos
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hc (v+p-u%p) 0
  obtain ⟨y,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx'
  have he : m*(y%p) + u ≡ v [MOD p] := by
    have hy : m*(y%p) ≡ m*y [MOD p] := (Nat.mod_modEq _ _).mul_left m
    have hh := (hy.trans hx).add (Nat.mod_modEq u p).symm
    rw [Nat.sub_add_cancel (by omega : u%p ≤ v+p)] at hh
    exact hh.trans (by show (v+p)%p = v%p;rw [Nat.add_mod_right])
  refine ⟨y%p,Nat.mod_lt _ hp.pos,?_,he⟩
  intro hj
  rw [←hj,mul_zero,zero_add] at he
  exact hne he

theorem mass_above {P : Finset ℕ} {Y m d : ℕ} (hy : 1 ≤ Y)
    (h : covers P (m.primeFactors ∪ d.primeFactors) Y) :
    Real.log (Y+1:ℕ) ≤ 2*(mass P Y * (cost m * cost d)) := by
  have hm : primeSet m.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hd : primeSet d.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  apply ((log_add_one_le_harmonic Y).trans (mass_product h)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (mass_ge hy))
  apply (submass (union_prime hm hd) (Subset.refl _) Y).trans
  exact mul_le_mul (mass_cost m Y) (mass_cost d Y)
    (zero_le_one.trans (mass_ge hy)) (cost_nonneg m)

theorem estimate {A U N w t a : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ t) (_hw : 0 ≤ w)
    (hl : t ≤ 2*(a*w)) (hs : a^2 ≤ 2*U) (he : A*U ≤ 3*N) :
    A*t^2 ≤ 24*N*w^2 := by
  calc
    _ ≤ A*(2*(a*w))^2 := by gcongr
    _ = 4*A*a^2*w^2 := by ring
    _ ≤ 4*A*(2*U)*w^2 := by gcongr
    _ = 8*(A*U)*w^2 := by ring
    _ ≤ 8*(3*N)*w^2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem band {A : Finset ℕ} {m d u v N Y : ℕ} (hy : 1 ≤ Y) (hyn : Y^8 ≤ N)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (huv : (u=d ∧ v=0) ∨ (u=0 ∧ v=d))
    (ha : ∀ q ∈ A, q.Prime ∧ Y < q ∧ q ≤ N ∧
      ∃ z : ℕ, z.Prime ∧ Y < z ∧ m*q+u = z+v) :
    (A.card:ℝ) * Real.log (Y+1:ℕ)^2 ≤ 24*N*(cost m * cost d)^2 := by
  classical
  let P := (Icc 2 Y).filter fun p => p.Prime ∧ ¬ p ∣ m ∧ ¬ p ∣ d
  have hp : primeSet P := fun _ h => (mem_filter.mp h).2.1
  have hc : covers P (m.primeFactors ∪ d.primeFactors) Y := by
    intro p h he
    by_cases h₁ : p ∣ m
    · exact mem_union_right _ (mem_union_left _ (h.mem_primeFactors h₁ (by omega)))
    by_cases h₂ : p ∣ d
    · exact mem_union_right _ (mem_union_right _ (h.mem_primeFactors h₂ (by omega)))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,he⟩,h,h₁,h₂⟩)
  have h₁ : ∀ p ∈ P, ∃ j < p, 0 ≠ j ∧ m*j+u ≡ v [MOD p] := by
    intro p h
    obtain ⟨hpp,hpm,hpd⟩ := (mem_filter.mp h).2
    apply residue hpp (hpp.coprime_iff_not_dvd.mpr hpm)
    intro eq
    apply hpd
    rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Nat.modEq_zero_iff_dvd.mp eq
    · exact Nat.modEq_zero_iff_dvd.mp eq.symm
  choose! j hj hj' hres using h₁
  let r := fun p => (0,j p)
  have had : ∀ p ∈ P, admissible r p := fun p h => ⟨(hp p h).pos,hj p h,hj' p h⟩
  have hno : ∀ p ∈ P, ∀ q ∈ A, ¬ omitted r p (q%p) := by
    intro p h q hq
    obtain ⟨hq,hyq,_,z,hz,hyz,he⟩ := ha q hq
    have hpy := (mem_Icc.mp (mem_filter.mp h).1).2
    have h' := avoids (hp p h) hq hz (hpy.trans_lt hyq) (hpy.trans_lt hyz) (hres p h) he
    exact not_or_intro h'.1 h'.2
  have hsub : A ⊆ range (N+1) := fun q h => mem_range.mpr (Nat.lt_succ_of_le (ha _ h).2.2.1)
  have hs := DoubleClass.sieve hp had (by exact pow_pos (show 0 < Y by omega) 2 : 1 ≤ Y^2)
    hsub hno
  have h₃ : ((N+1:ℕ):ℝ)+((↑(Y^2:ℕ):ℝ))^4 ≤ 3*N := by
    have he : ((↑(Y^2:ℕ):ℝ))^4 ≤ N := by
      exact_mod_cast (show (Y^2)^4 ≤ N by rw [←pow_mul];exact hyn)
    rw [Nat.cast_add,Nat.cast_one]
    have hn : 1 ≤ N := lt_of_lt_of_le (pow_pos (show 0 < Y by omega) 8) hyn
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  exact estimate (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega)))
    (mul_nonneg (cost_nonneg _) (cost_nonneg _)) (mass_above hy hc)
    (square_mass hp Y) (hs.trans h₃)

end
end WeightedGaps

namespace WeightedGaps
open Finset AffinePairs WindowCount
noncomputable section

def paired (n Y : ℕ) (r : ℕ × ℕ) :=
  blocks n Y (r.1,r.2,0) ∪ blocks n Y (r.1,0,r.2)

def atlas (n Y M D : ℕ) := (Icc 1 M ×ˢ Icc 1 D).biUnion (paired n Y)

theorem each {n Y m d u v : ℕ} (hy : 1 ≤ Y) (hyn : Y^8 ≤ n)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (huv : (u=d ∧ v=0) ∨ (u=0 ∧ v=d)) :
    ((blocks n Y (m,u,v)).card:ℝ)*Real.log (Y+1:ℕ)^2 ≤
      72*n*((cost m)^2 * (cost d)^2) := by
  classical
  have h : ∀ q ∈ blocks n Y (m,u,v), q.Prime ∧ Y < q ∧ q ≤ 3*n ∧
      ∃ z : ℕ, z.Prime ∧ Y < z ∧ m*q+u = z+v := fun q h =>
    (show form n Y (m,u,v) q from (mem_filter.mp h).2).2.2
  apply (band hy (by omega : Y^8 ≤ 3*n) hm hd huv h).trans
  push_cast
  exact le_of_eq (by ring)

theorem together {n Y : ℕ} (hy : 1 ≤ Y) (hyn : Y^8 ≤ n) (M D : ℕ) :
    ((atlas n Y M D).card:ℝ)*Real.log (Y+1:ℕ)^2 ≤
      144*n*((M:ℝ)*D)*Real.exp 6^2 := by
  let T := Icc 1 M ×ˢ Icc 1 D
  have hpair : ∀ r ∈ T, ((paired n Y r).card:ℝ)*Real.log (Y+1:ℕ)^2 ≤
      144*n*((cost r.1)^2 * (cost r.2)^2) := by
    rintro ⟨m,d⟩ hr
    have hm : 1 ≤ m := (mem_Icc.mp (mem_product.mp hr).1).1
    have hd : 1 ≤ d := (mem_Icc.mp (mem_product.mp hr).2).1
    have h₁ := each hy hyn hm hd (u:=d) (v:=0) (.inl ⟨rfl,rfl⟩)
    have h₂ := each hy hyn hm hd (u:=0) (v:=d) (.inr ⟨rfl,rfl⟩)
    have hcard : ((paired n Y (m,d)).card:ℝ) ≤
        ((blocks n Y (m,d,0)).card:ℝ)+(blocks n Y (m,0,d)).card := by
      exact_mod_cast (card_union_le (blocks n Y (m,d,0)) (blocks n Y (m,0,d)))
    apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log (Y+1:ℕ)))).trans
    linarith
  calc
    _ ≤ (↑(∑ r ∈ T, (paired n Y r).card):ℝ)*Real.log (Y+1:ℕ)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le (s:=T) (t:=paired n Y))
        (sq_nonneg _)
    _ = ∑ r ∈ T, ((paired n Y r).card:ℝ)*Real.log (Y+1:ℕ)^2 := by
      rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ r ∈ T, 144*n*((cost r.1)^2 * (cost r.2)^2) := sum_le_sum hpair
    _ = 144*n*((∑ m ∈ Icc 1 M, (cost m)^2)*(∑ d ∈ Icc 1 D, (cost d)^2)) := by
      rw [←mul_sum]
      simp only [T,sum_product,sum_mul_sum]
    _ ≤ 144*n*(((M:ℝ)*Real.exp 6)*((D:ℝ)*Real.exp 6)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (cost_total M) (cost_total D)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

end
end WeightedGaps

namespace WeightedGaps
open Finset AffinePairs WindowCount
noncomputable section

def fits (n D q : ℕ) : Prop :=
  q.Prime ∧ q ≤ 2*n ∧ ∃ y z : ℕ, z.Prime ∧ n < z ∧ z ≤ 2*n ∧
    y ≠ q ∧ y ≤ q+D ∧ q ≤ y+D ∧ y ≡ z [MOD q]

/- Select the sign of the displacement only after division. This also
handles y below q and does not assume that y occurs in the sequence. -/
theorem affine {n D M q y z : ℕ} (hd : D ≤ n) (hp : q.Prime)
    (hz : n < z) (hz' : z ≤ 2*n) (hne : y ≠ q)
    (ha : y ≤ q+D) (hb : q ≤ y+D) (h : y ≡ z [MOD q]) (hq : n < M*q) :
    ∃ m u v : ℕ, 1 ≤ m ∧ m ≤ 3*M ∧ u ≤ D ∧ v ≤ D ∧ u ≠ v ∧ m*q+u = z+v := by
  let u := y-q
  let v := q-y
  have hxy : y+v = q+u := by unfold u v; omega
  have hu : u ≤ D := by unfold u; omega
  have hv : v ≤ D := by unfold v; omega
  have huv : u ≠ v := by omega
  have hpos : u < z+v := by omega
  have ho : z+v ≡ u [MOD q] := by
    have hm := h.symm.add_right v
    rw [hxy] at hm
    exact hm.trans (by show (q+u)%q = u%q; rw [Nat.add_mod_left])
  have hdv : q ∣ (z+v-u) := by
    have eq : z+v-u + u ≡ 0 + u [MOD q] := by
      rw [Nat.sub_add_cancel hpos.le,zero_add]
      exact ho
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' u eq)
  obtain ⟨m,hm⟩ := hdv
  rw [mul_comm] at hm
  have hmin : 1 ≤ m := by
    by_contra! he
    rw [show m = 0 by omega,zero_mul] at hm
    omega
  have hmul : m ≤ 3*M := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    linarith [show m*q ≤ 3*n by omega]
  exact ⟨m,u,v,hmin,hmul,hu,hv,huv,by omega⟩

theorem account {n D Y M : ℕ} (hd : D ≤ n)
    (hyn : Y^8 ≤ n) (hm : 1 ≤ M) (A : Finset ℕ) (hA : ∀ q ∈ A, fits n D q) :
    let Q := ((Ioc Y (n/M)).filter Nat.Prime)
    A.card ≤ Y + Q.card + (atlas n Y (3*M) D).card := by
  classical
  intro Q
  have inc : A ⊆ (Icc 1 Y ∪ Q) ∪ atlas n Y (3*M) D := by
    intro q hq
    obtain ⟨hp,hsize,y,z,hz,hlo,hhi,hne,ha,hb,h⟩ := hA q hq
    by_cases hs : q ≤ Y
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,hs⟩))
    by_cases hsmall : q ≤ n/M
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega,hsmall⟩,hp⟩))
    have hq' : n < M*q := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    obtain ⟨m,u,v,h₀,h₁,h₂,h₃,h₄,eq⟩ := affine hd hp hlo hhi hne ha hb h hq'
    have hY : Y ≤ n := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hyn
    have hu' : Y < q := by omega
    have hpr : q ∈ range (3*n+1) := mem_range.mpr (by omega)
    have hz' : Y < z := by omega
    have hq₃ : q ≤ 3*n := by omega
    apply mem_union_right _
    rcases lt_or_gt_of_ne h₄ with hlt|hlt
    · refine mem_biUnion.mpr ⟨(m,v-u),mem_product.mpr
        ⟨mem_Icc.mpr ⟨h₀,h₁⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
      exact mem_union_right _ (mem_filter.mpr
        ⟨hpr,h₀,(by omega : 0 ≠ v-u),hp,hu',hq₃,z,hz,hz',
          (by omega : m*q+0 = z+(v-u))⟩)
    · refine mem_biUnion.mpr ⟨(m,u-v),mem_product.mpr
        ⟨mem_Icc.mpr ⟨h₀,h₁⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
      exact mem_union_left _ (mem_filter.mpr
        ⟨hpr,h₀,(by omega : u-v ≠ 0),hp,hu',hq₃,z,hz,hz',
          (by omega : m*q+(u-v) = z+0)⟩)
  have ht := (card_le_card inc).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Nat.card_Icc] at ht
  simpa using ht

set_option maxHeartbeats 1800000 in
theorem negligible (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ b : ℕ, ∀ n ≥ b, ∀ D : ℕ, C*D ≤ Real.log (n+1:ℕ) →
      ∀ A : Finset ℕ, (∀ q ∈ A, fits n D q) → (k:ℝ)*A.card * Real.log (n+1:ℕ) ≤ n := by
  let M := 128*k
  let J := 144*((3*M:ℕ):ℝ)*Real.exp 6^2
  let C := 1 + 128*k*J
  have hC : 1 ≤ C := le_add_of_nonneg_right (by unfold J; positivity)
  obtain ⟨b,hb,ht⟩ := log_start (1280*(k:ℝ))
  refine ⟨C,hC,b,?_⟩
  intro n hn D hD A hA
  have hd : D ≤ n := by
    have hlog : Real.log (n+1:ℕ) ≤ n := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]
    exact_mod_cast (le_trans (le_mul_of_one_le_left (Nat.cast_nonneg D) hC) (hD.trans hlog))
  have hnn : 1 ≤ n := by omega
  have hm : 1 ≤ M := by unfold M;omega
  obtain ⟨Y,hy,hyn,hl,hu⟩ := root_bounds hnn
  let Q := ((Ioc Y (n/M)).filter Nat.Prime)
  let E := atlas n Y (3*M) D
  let r := Real.log (Y+1:ℕ)
  let t := Real.log (n+1:ℕ)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hlt : 1280*(k:ℝ) < t := ht n hn
  have hkt : 1280*(k:ℝ) ≤ t := hlt.le
  have hkr : 16*(k:ℝ)*(J*D) ≤ r := by
    change t ≤ 8*r at hl
    change (1+128*(k:ℝ)*J)*D ≤ t at hD
    linarith [Nat.cast_nonneg (α:=ℝ) D]
  have hr : 0 < r := by change t ≤ 8*r at hl; linarith
  have hv : 128*(k:ℝ)*((n/M:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 128*k*(n/M) ≤ n from Nat.mul_div_le n M)
  have hsub : (A.card:ℝ) ≤ ((Y:ℝ)+Q.card)+E.card := by
    exact_mod_cast (show A.card ≤ Y+Q.card+E.card from account hd hyn hm A hA)
  have hen : (E.card:ℝ)*r^2 ≤ (J*D)*n := by
    apply (together hy hyn (3*M) D).trans
    unfold J
    exact le_of_eq (by ring)
  have hsmall : ((Y:ℝ)+Q.card)*r ≤ 4*((n/M:ℕ):ℝ)+5*(Y:ℝ)^4 := small_part hy
  exact scale_counts hk' (Nat.cast_nonneg n) hr (Nat.cast_nonneg A.card) (Nat.cast_nonneg E.card)
    (by positivity : 0 ≤ (Y:ℝ)^4) hl hkt hkr hu hv hsub hsmall hen

theorem sqrt_log_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℕ, ∀ n ≥ b, ∀ Q : Finset ℕ, (∀ q ∈ Q, fits n (Nat.sqrt (Nat.log 2 n)) q) →
      (k:ℝ)*Q.card*Real.log (2*n+1:ℕ) ≤ n := by
  obtain ⟨C,hC,b,hb⟩ := negligible (2*k) (by omega)
  obtain ⟨b₁,hb₁,hlarge⟩ := log_start (4*C^2)
  refine ⟨b+b₁,?_⟩
  intro n hn Q hq
  let D := Nat.sqrt (Nat.log 2 n)
  let t := Real.log (n+1:ℕ)
  have hlog : Real.log (2*n+1:ℕ) ≤ 2*t := by
    have hsq : 2*n+1 ≤ (n+1)^2 := by nlinarith
    have h := Real.log_le_log (by positivity : (0:ℝ) < ((2*n+1:ℕ):ℝ))
      (by exact_mod_cast hsq : ((2*n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hD : (D:ℝ)^2 ≤ 4*t := by
    have h₁ : (D:ℝ)^2 ≤ (Nat.log 2 n:ℝ) := by
      exact_mod_cast Nat.sqrt_le' (Nat.log 2 n)
    have h₂ := OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.compare_logs (by omega : 1 ≤ n)
    rw [Nat.cast_add,Nat.cast_one] at h₂
    linarith
  have ht : 4*C^2 ≤ t := (hlarge n (by omega)).le
  have h₃ : C*(D:ℝ) ≤ t := by
    have ht' : 0 ≤ t := le_trans (by positivity) ht
    have h₄ : (C*D)^2 ≤ t^2 := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg C), mul_le_mul_of_nonneg_right ht ht']
    nlinarith
  have h := hb n (by omega) D h₃ Q hq
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  change 2*(k:ℝ)*Q.card*t ≤ n at h
  linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ)*Q.card by positivity)]

end
end WeightedGaps

theorem OMA.solution : OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro k hk
  exact WeightedGaps.sqrt_log_bound k hk
