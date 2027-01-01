import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R2

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931, Sudharsan Rajendiran.
-- The interval sieve and residue-class moment are adapted from
-- @al5ar8's earlier proofs in #425812 and #429136.

/-!
A finite charge for all composite sources up to four times a radius.
In the second moment bound use |P| ≤ sqrt(4R) times the sum of 1/p
over the saturated primes. Sparsity absorbs the quadratic terms,
leaving a bound proportional to the occupied part of this shell.
For each least prime factor apply the complementary sieve to the
cofactor and the missing part of the shell. Its applicability here
uses saturation for every factor, including those of the cofactor.
-/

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


def loadP (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ) / p

def saturated (S : Finset ℕ) (N p : ℕ) :=
  ∃ r < p, ∀ m ∈ Icc 2 N, m % p = r → m ∈ S

open scoped Classical
def obstructing (S : Finset ℕ) (N Y : ℕ) :=
  (Icc 2 Y).filter fun p => Nat.Prime p ∧ saturated S N p

theorem obstructing_prime (S : Finset ℕ) (N Y : ℕ) : primeSet (obstructing S N Y) :=
  fun _ h => (mem_filter.mp h).2.1

end
end ResidueBounds

namespace WindowCount
open Finset ResidueBounds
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

theorem load_pos (P : Finset ℕ) : 0 ≤ loadP P := by unfold loadP;positivity

theorem in_window {A : Finset ℕ} {m L N : ℕ} (hm : 0 < m)
    (ha : ∀ x ∈ A, x ∈ Ioc L N) (he : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD m]) :
    (A.card:ℝ) ≤ ((N-L:ℕ):ℝ) / m + 1 := by
  let g := fun x => (x-(L+1))/m
  have hi : Set.InjOn g A := by
    intro x hx y hy h
    have hl := (mem_Ioc.mp (ha x hx)).1
    have hl' := (mem_Ioc.mp (ha y hy)).1
    have h₁ : x-(L+1) ≡ y-(L+1) [MOD m] := by
      apply Nat.ModEq.add_right_cancel' (L+1)
      rw [Nat.sub_add_cancel hl,Nat.sub_add_cancel hl']
      exact he _ hx _ hy
    have := (Nat.modEq_iff_eq_of_div_eq h).mp h₁
    omega
  have hs : A.image g ⊆ range ((N-L)/m+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (mem_Ioc.mp (ha i hi)).2;omega)))
  have hc := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at hc
  have hl : (A.card:ℝ) ≤ (↑((N-L)/m:ℕ):ℝ)+1 := by exact_mod_cast hc
  apply hl.trans
  apply add_le_add _ (le_refl _)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast Nat.div_mul_le_self (N-L) m


theorem window_overlap {V : Finset ℕ} {p q L N : ℕ} (r : ℕ → ℕ) (hp : p.Prime) (hq : q.Prime)
    (hh : ∀ x ∈ V, x ∈ Ioc L N) :
    ∑ x ∈ V, hit r p x * hit r q x ≤
      ((N-L:ℕ):ℝ) * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1 := by
  let D := V.filter fun x => x%p = r p ∧ x%q = r q
  have hs : ∑ x ∈ V, hit r p x * hit r q x = (D.card:ℝ) := by
    calc
      _ = ∑ x ∈ V, if x%p = r p ∧ x%q = r q then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases he : x%p = r p <;> simp [hit,he]
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hb : ∀ x ∈ D, x ∈ Ioc L N := fun _ h => hh _ (mem_filter.mp h).1
  have h₁ : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD p] := fun _ h _ g =>
    (mem_filter.mp h).2.1.trans (mem_filter.mp g).2.1.symm
  have h₂ : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD q] := fun _ h _ g =>
    (mem_filter.mp h).2.2.trans (mem_filter.mp g).2.2.symm
  rw [hs]
  by_cases he : p=q
  · rw [if_pos he,mul_add,←mul_div_assoc,mul_one]
    exact (in_window hp.pos hb h₁).trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  have hco := (Nat.coprime_primes hp hq).mpr he
  have h : ∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD p*q] := fun x hx y hy =>
    (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h₁ x hx y hy,h₂ x hx y hy⟩
  apply (in_window (Nat.mul_pos hp.pos hq.pos) hb h).trans
  rw [if_neg he,zero_add,Nat.cast_mul,div_mul_div_comm,←mul_div_assoc]
  simp

theorem window_square {P V : Finset ℕ} {L N : ℕ} (r : ℕ → ℕ)
    (hp : primeSet P) (hh : ∀ x ∈ V, x ∈ Ioc L N) :
    ∑ x ∈ V, (∑ p ∈ P, hit r p x)^2 ≤
      ((N-L:ℕ):ℝ) * (loadP P + (loadP P)^2) + (P.card:ℝ)^2 := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ V, hit r p x * hit r q x := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        (((N-L:ℕ):ℝ) * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1) :=
      sum_le_sum fun p h => sum_le_sum fun q g => window_overlap r (hp _ h) (hp _ g) hh
    _ = _ := by
      have he (p) (h : p ∈ P) :
          ∑ q ∈ P, (((N-L:ℕ):ℝ) * ((if p=q then (1:ℝ)/p else 0) + (1:ℝ)/p * ((1:ℝ)/q)) + 1) =
            ((N-L:ℕ):ℝ) * (1/(p:ℝ) + 1/(p:ℝ)*loadP P) + P.card := by
        rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_ite_eq_of_mem P p _ h,
          ←mul_sum,sum_const,nsmul_eq_mul,mul_one]
        rfl
      rw [sum_congr rfl he,sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul,
        sum_const,nsmul_eq_mul,sq,sq]
      rfl

theorem window_classes {N L : ℕ} {V P : Finset ℕ} (hp : primeSet P)
    (hn : ∀ x ∈ V, x ∈ Ioc L N)
    (he : ∀ p ∈ P, ∃ u < p, ∀ x ∈ Ioc L N, x%p = u → x ∈ V) :
    (((N-L:ℕ):ℝ) * loadP P)^2 ≤ 2*((P.card:ℝ)^2 +
      V.card * (((N-L:ℕ):ℝ) * (loadP P + (loadP P)^2) + (P.card:ℝ)^2)) := by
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
  have hj : J^2 ≤ V.card * (((N-L:ℕ):ℝ) * (loadP P + (loadP P)^2) + (P.card:ℝ)^2) := by
    apply le_trans (show J^2 ≤ V.card * ∑ x ∈ V, (g x)^2 from sq_sum_le_card_mul_sum_sq)
    exact mul_le_mul_of_nonneg_left (window_square r hp hn) (by positivity)
  have hm : 0 ≤ loadP P := by unfold loadP; positivity
  calc
    _ ≤ (J + (P.card:ℝ))^2 := pow_le_pow_left₀ (by positivity) hmain _
    _ ≤ 2*((P.card:ℝ)^2+J^2) := by nlinarith [sq_nonneg (J-(P.card:ℝ))]
    _ ≤ _ := by gcongr

open scoped Classical in
theorem window_mass {S : Finset ℕ} {N L Y : ℕ} (hl : 1 ≤ L) :
    let V := Ioc L N ∩ S
    let P := obstructing S N Y
    (((N-L:ℕ):ℝ) * loadP P)^2 ≤ 2*((P.card:ℝ)^2 +
      V.card * (((N-L:ℕ):ℝ) * (loadP P + (loadP P)^2) + (P.card:ℝ)^2)) := by
  intro V P
  have hp : primeSet P := obstructing_prime S N Y
  have hn : ∀ x ∈ V, x ∈ Ioc L N := fun _ h => (mem_inter.mp h).1
  have he : ∀ p ∈ P, ∃ u < p, ∀ x ∈ Ioc L N, x%p = u → x ∈ V := by
    intro p h
    obtain ⟨u,hu,hh⟩ := (mem_filter.mp h).2.2
    refine ⟨u,hu,?_⟩
    intro x hx hx'
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp hx
    exact mem_inter.mpr ⟨hx,hh x (mem_Icc.mpr ⟨by omega,hu'⟩) hx'⟩
  exact window_classes hp hn he

end
end WindowCount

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

end
end PrefixMass

namespace Band60
open Finset ResidueBounds PrefixMass WindowCount

theorem class_of_factor {S : Finset ℕ} {r N p : ℕ} (hr : 1 ≤ r)
    (hs : saturated S N p) :
    ∃ u < p, ∀ x ∈ Ioc r N \ S, x % p ≠ u := by
  obtain ⟨u,hu,h⟩ := hs
  refine ⟨u,hu,?_⟩
  intro x hx he
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hm
  exact hn (h x (mem_Icc.mpr ⟨by omega,hh⟩) he)

end Band60

namespace Ladder60
open Finset ResidueBounds PrefixMass WindowCount
noncomputable section

theorem absorb {r m p v : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hs : 32*(v+1) ≤ r)
    (hp : p^2 ≤ 4*r*m^2)
    (hq : (r*m)^2 ≤ 2*(p^2 + v*(r*(m+m^2)+p^2))) :
    r*m ≤ 4*v := by
  by_cases h : m = 0
  · rw [h,mul_zero]; positivity
  have hx : 0 < r*m := mul_pos hr (lt_of_le_of_ne hm (Ne.symm h))
  apply le_of_mul_le_mul_right _ hx
  have ha := mul_le_mul_of_nonneg_left (show 16+20*v ≤ r by linarith)
    (show 0 ≤ r*m^2 by positivity)
  linarith only [hq,hp,mul_le_mul_of_nonneg_left hp hv,ha]

theorem size_weight {P : Finset ℕ} {U : ℕ}
    (hp : primeSet P) (hu : ∀ p ∈ P, p ≤ U) :
    (P.card:ℝ) ≤ (U:ℝ)*loadP P := by
  unfold loadP
  rw [mul_sum]
  calc
    _ = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p h
      rw [←mul_div_assoc,mul_one]
      exact (one_le_div (by exact_mod_cast (hp p h).pos : 0 < (p:ℝ))).mpr
        (by exact_mod_cast hu p h)

theorem load_dyadic {S : Finset ℕ} {R : ℕ} (hr : 1 ≤ R)
    (h : 32*((Ioc R (2*R) ∩ S).card+1) ≤ R) :
    let P := obstructing S (2*R) (4*R).sqrt
    (R:ℝ)*loadP P ≤ 4*((Ioc R (2*R) ∩ S).card:ℝ) := by
  intro P
  classical
  let V := (Ioc R (2*R) ∩ S)
  have he : (2*R-R) = R := by omega
  have hq := WindowCount.window_mass (S:=S) (N:=2*R) (Y:=(4*R).sqrt) hr
  dsimp only at hq
  rw [he] at hq
  have h₁ : (P.card:ℝ) ≤ ((4*R).sqrt:ℝ)*loadP P :=
    size_weight (obstructing_prime _ _ _) (fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2)
  have h₂ : (P.card:ℝ)^2 ≤ 4*R*loadP P^2 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) P.card) h₁ 2
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sqrt_le' (4*R))
      (sq_nonneg _))
  apply absorb (by exact_mod_cast (show 0 < R by omega)) (load_pos P) (by positivity)
    (by exact_mod_cast h) h₂
  exact hq

theorem cofactor_all {S V : Finset ℕ} {r N Y K p : ℕ}
    (hr : 1 ≤ r) (ht : r < N)
    (hy : 1 ≤ Y) (hk : Y^8 ≤ K) (hb : Y^4 ≤ N-r)
    (holes : N-r ≤ 2*(Ioc r N \ S).card)
    (hp : 1 ≤ p) (hpy : p ≤ K.sqrt)
    (hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ p ∣ x ∧
      ∀ q : ℕ, q.Prime → q ∣ x → saturated S N q) :
    (V.card:ℝ)*Real.log (Y+1:ℕ) ≤ 16*(K:ℝ)*(1/(p:ℝ)) := by
  let H := Ioc r N \ S
  let g := fun x : ℕ => x/p
  let A := V.image g
  have hm (x : ℕ) (hx : x ∈ V) : p*g x = x := Nat.mul_div_cancel' (hv x hx).2.2.1
  have hi : Set.InjOn g V := by
    intro x hx y hy h
    exact (hm x hx).symm.trans ((congrArg (fun t => p*t) h).trans (hm y hy))
  have hA : A ⊆ Ioc 0 (K/p) := by
    intro y hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    have h₁ := (hv x hx).1
    have hg : 0 < g x := by
      by_contra! h
      have := hm x hx
      rw [show g x=0 by omega,mul_zero] at this
      omega
    exact mem_Ioc.mpr ⟨hg,Nat.div_le_div_right (hv x hx).2.1⟩
  have hres : ∀ q : ℕ, q.Prime → q ≤ Y →
      (∃ u < q, ∀ x ∈ A, x % q ≠ u) ∨ (∃ u < q, ∀ x ∈ H, x % q ≠ u) := by
    intro q hq _
    by_cases hs : saturated S N q
    · exact Or.inr (Band60.class_of_factor hr hs)
    refine Or.inl ⟨0,hq.pos,?_⟩
    intro u hu he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    apply hs
    apply (hv x hx).2.2.2 q hq
    rw [←hm x hx]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) _
  have h := unequal hy hA (show H ⊆ Ioc r N from sdiff_subset) hres
  rw [Nat.sub_zero,show A.card = V.card from card_image_of_injOn hi] at h
  have hk' : Y^4*p ≤ K := by
    have h₄ : Y^4 ≤ K.sqrt := Nat.le_sqrt'.mpr (by rw [←pow_mul];exact hk)
    exact (Nat.mul_le_mul h₄ hpy).trans (Nat.sqrt_le _)
  have ht₁ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hk₀ : ((K/p:ℕ):ℝ) ≤ K/(p:ℝ) := by
    rw [le_div_iff₀ ht₁]
    exact_mod_cast Nat.div_mul_le_self K p
  have hk₁ : (Y:ℝ)^4 ≤ K/(p:ℝ) := by
    rw [le_div_iff₀ ht₁]
    exact_mod_cast hk'
  have hb₀ : (Y:ℝ)^4 ≤ ((N-r:ℕ):ℝ) := by exact_mod_cast hb
  have hb₁ : ((N-r:ℕ):ℝ) ≤ 2*(H.card:ℝ) := by exact_mod_cast holes
  have hp₀ : 0 < (H.card:ℝ) := by
    change N-r ≤ 2*H.card at holes
    exact_mod_cast (show 0 < H.card by omega)
  apply le_of_mul_le_mul_right _ hp₀
  calc
    _ = (V.card:ℝ) * H.card * Real.log (Y+1:ℕ) := by ring
    _ ≤ _ := h
    _ ≤ 2*((K/(p:ℝ)+K/(p:ℝ))*(2*(H.card:ℝ)+2*H.card)) := by
      have := hb₀.trans hb₁
      gcongr
    _ = _ := by ring

theorem all_factors {S V : Finset ℕ} {r N Y K : ℕ}
    (hr : 1 ≤ r) (ht : r < N)
    (hy : 1 ≤ Y) (hk : Y^8 ≤ K) (hb : Y^4 ≤ N-r)
    (holes : N-r ≤ 2*(Ioc r N \ S).card)
    (hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ K ∧ ¬ x.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ x → saturated S N q) :
    (V.card:ℝ)*Real.log (Y+1:ℕ) ≤ 16*(K:ℝ)*loadP (obstructing S N K.sqrt) := by
  classical
  let P := obstructing S N K.sqrt
  let U := fun p => V.filter (fun x => x.minFac=p)
  have hs : V ⊆ P.biUnion U := by
    intro x hx
    obtain ⟨hx₁,hx₂,hx₃,h⟩ := hv x hx
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    have hsq := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega : 0 < x) hx₃).trans hx₂)
    have hm : x.minFac ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hsq⟩,hp,
      h _ hp (Nat.minFac_dvd _)⟩
    exact mem_biUnion.mpr ⟨_,hm,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hc : V.card ≤ ∑ p ∈ P, (U p).card := (card_le_card hs).trans card_biUnion_le
  have hc' : (V.card:ℝ) ≤ ∑ p ∈ P, ((U p).card:ℝ) := by exact_mod_cast hc
  have hl : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  have ha : (V.card:ℝ)*Real.log (Y+1:ℕ) ≤ 16*(K:ℝ)*loadP P := by
    apply (mul_le_mul_of_nonneg_right hc' hl).trans
    unfold loadP
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    apply cofactor_all hr ht hy hk hb holes (by omega) hp₂
    intro x hxu
    obtain ⟨hx,rfl⟩ := mem_filter.mp hxu
    obtain ⟨h₁,h₂,_,h₃⟩ := hv x hx
    exact ⟨h₁,h₂,Nat.minFac_dvd _,h₃⟩
  exact ha

theorem dyadic_charge {S V : Finset ℕ} {R : ℕ} (hr : 1 ≤ R)
    (hs : 32*((Ioc R (2*R) ∩ S).card+1) ≤ R)
    (hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ 4*R ∧ ¬ x.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ x → saturated S (2*R) q) :
    (V.card:ℝ)*Real.log (R+1:ℕ) ≤ 2048*((Ioc R (2*R) ∩ S).card:ℝ) := by
  obtain ⟨Y,hy,hpow,hl,_⟩ := root_bounds hr
  have he : 2*R-R = R := by omega
  have hm : Y^4 ≤ R := (pow_le_pow_right₀ hy (by decide : 4 ≤ 8)).trans hpow
  have hh : 2*R-R ≤ 2*(Ioc R (2*R) \ S).card := by
    have hx := card_sdiff_add_card_inter (Ioc R (2*R)) S
    rw [Nat.card_Ioc] at hx
    omega
  have h := all_factors (r:=R) hr (by omega) hy (hpow.trans (by omega : R ≤ 4*R)) (by omega) hh hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have hload := load_dyadic hr hs
  dsimp only at hload
  linarith only [h,hload,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) V.card)]

end
end Ladder60

theorem OMA.solution : OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R2.H1 := by
  intro S V R hr hs hv
  exact Ladder60.dyadic_charge hr hs hv
