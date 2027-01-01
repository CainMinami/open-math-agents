import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1

-- Reduction oeis-a360931-c2.R2.H2.R1.H1.R1.H3.R1 of step oeis-a360931-c2.R2.H2.R1.H1.R1.H3
-- Credit: @al5ar8

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H3_R1

/-!
On the first T terms, entries far below the running time and long
incoming jumps into a band about T are two separate observables.
Control of these two errors is sufficient. Neither test refers to the
rank of the prefix among labels at most T.

An arbitrary prefix can have its largest defect much earlier.
Maximizing rank plus eight times the defect keeps the cutoff inside
the band while retaining a supply of sources at a lower rank. A
complementary-residue sieve then controls the near and far holes.

Source: https://oeis.org/A360931. The greedy orbit facts are those
of the parent chain, based on work of @PythonProgrammer77 and @samyycX.
-/
open Finset OMA.S_oeis_a360931_c2

/-- A uniform error at distance G behind the current position.
The same G is allowed throughout each prefix of length T. -/
def H1 : Prop :=
  ∃ C b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let f := fun i => a (i+1)
    ∃ G E : ℕ, (G:ℝ)*Real.log (T+1:ℕ) ≤ C*(T:ℝ) ∧
      (E:ℝ)*Real.log (T+1:ℕ)^2 ≤ C*(T:ℝ) ∧
      ∀ s ≤ T, (Icc 1 (s-G) \ (range s).image f).card ≤ E

/-- For each fixed size constant for the terminal band, count
lag-two transitions into that band from outside a larger window. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ D b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let f := fun i => a (i+1)
    ∀ w : ℕ, (w:ℝ)*Real.log (T+1:ℕ) ≤ C*(T:ℝ) →
      ∃ d : ℕ, (d:ℝ)*Real.log (T+1:ℕ) ≤ D*(T:ℝ) ∧
        let J := (range (T-2)).filter fun i =>
          f (i+2) ∈ Ioc (T-w) T ∧ f i ∉ Ioc (T-d) (T+d)
        (J.card:ℝ)*Real.log (T+1:ℕ)^2 ≤ D*(T:ℝ)

open OMA.R_oeis_a360931_c2_R2_H2_R1 (orbit_facts)

/- The interval sieve uses the complementary-residues argument in
our proofs #429136 and #429151. All weights are local to this lemma. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 9000000 in
theorem unequal {A B : Finset ℕ} {a b c d Y : ℕ} (hy : 1 ≤ Y)
    (ha : A ⊆ Ioc a b) (hb : B ⊆ Ioc c d)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y →
      (∃ r < p, ∀ x ∈ A, x % p ≠ r) ∨ (∃ r < p, ∀ x ∈ B, x % p ≠ r)) :
    (A.card:ℝ) * B.card * Real.log (Y+1:ℕ) ≤
      2 * ((((b-a:ℕ):ℝ) + (Y:ℝ)^4) * (((d-c:ℕ):ℝ) + (Y:ℝ)^4)) := by
  classical
  let M (s : Finset ℕ) := ∏ p ∈ s, p
  let primeSet (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

  have mpos {s} (h : primeSet s) : 0 < M s := prod_pos (fun p hp => (h p hp).pos)

  have crt_sum {p q : ℕ} (co : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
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

  have split_product {s : Finset ℕ} (he : primeSet s) (w : ℕ → ℕ → ℝ) :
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

  let step (r : ℕ → ℕ) (p x : ℕ) : ℝ :=
    if x = r p then 1-(p:ℝ) else 1

  let kernel (r : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
    ∏ p ∈ s, step r p (n%p)

  have mean_step {r : ℕ → ℕ} {p : ℕ} (hr : r p < p) :
      ∑ i ∈ range p, step r p i = 0 := by
    have h : ∀ i, step r p i = 1 - if i = r p then (p:ℝ) else 0 := by
      intro i
      by_cases e : i = r p <;> simp [step,e]
    simp only [h,sum_sub_distrib]
    simp [hr]

  have square_step {r : ℕ → ℕ} {p : ℕ} (hr : r p < p) :
      ∑ i ∈ range p, step r p i * step r p i = p * ((p:ℝ)-1) := by
    have h : ∀ i, step r p i * step r p i =
        1 + if i = r p then (p:ℝ)^2 - 2*p else 0 := by
      intro i
      by_cases e : i = r p <;> simp [step,e]
      ring
    simp only [h,sum_add_distrib]
    simp [hr]
    ring

  have abs_kernel_le (r : ℕ → ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
      |kernel r s n| ≤ (M s:ℝ) := by
    unfold kernel M
    rw [Finset.abs_prod,Nat.cast_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (hs _ hp).one_lt.le
    unfold step
    split <;> rw [abs_le] <;> constructor <;> linarith

  have union_prime {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t) :
      primeSet (s ∪ t) := fun p h => (mem_union.mp h).elim (hs p) (ht p)

  have union_le {s t : Finset ℕ} (hs : primeSet s) :
      M (s ∪ t) ≤ M s * M t := by
    have hp := mpos (s := s ∩ t) (fun p h => hs p (mem_inter.mp h).1)
    exact (Nat.le_mul_of_pos_right (M (s ∪ t)) hp).trans_eq (show M (s ∪ t) * M (s ∩ t) = M s * M t from prod_union_inter)

  have diag {r : ℕ → ℕ} {s : Finset ℕ} (hs : primeSet s) (hr : ∀ p ∈ s, r p < p) :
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

  have pad (r : ℕ → ℕ) {s u : Finset ℕ} (h : s ⊆ u) (n : ℕ) :
      kernel r s n = ∏ p ∈ u, (if p ∈ s then step r p (n%p) else 1) := by
    rw [← prod_filter]
    have he : u.filter (· ∈ s) = s := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp fun hp => h hp)
    rw [he]

  have offdiag {r : ℕ → ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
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

  let weight (r : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
    kernel r s n / (M s:ℝ)

  have norm_weight (r : ℕ → ℕ) {s : Finset ℕ} (hs : primeSet s) (n : ℕ) :
      |weight r s n| ≤ 1 := by
    have hp := mpos hs
    unfold weight
    rw [abs_div, abs_of_pos (by positivity : 0 < (M s:ℝ))]
    exact (div_le_one (by positivity)).mpr (abs_kernel_le r hs n)

  have periodic_weight (r : ℕ → ℕ) {s u : Finset ℕ} (hs : s ⊆ u) (n : ℕ) :
      weight r s (n + M u) = weight r s n := by
    unfold weight kernel
    congr 1
    apply prod_congr rfl
    intro p hp
    exact congrArg (step r p) (Nat.modEq_iff_dvd.mpr (by
      rw [Nat.cast_add, show (n:ℤ) - ((n:ℤ)+M u) = -(M u:ℤ) by ring]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun p => p) (hs hp)))) :
        n + M u ≡ n [MOD p])

  have period_bound {F : ℕ → ℝ} {P : ℕ} (hp : 0 < P)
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

  have covariance {r : ℕ → ℕ} {s t : Finset ℕ} (hs : primeSet s) (ht : primeSet t)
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

  let family (P : Finset ℕ) (Y : ℕ) := P.powerset.filter fun s => M s ≤ Y

  let mass (P : Finset ℕ) (Y : ℕ) := ∑ s ∈ family P Y, (1:ℝ) / M s

  have fam_sub {s P : Finset ℕ} {Y : ℕ} (h : s ∈ family P Y) : s ⊆ P :=
    mem_powerset.mp (mem_filter.mp h).1

  have fam_prime {s P : Finset ℕ} {Y : ℕ} (hp : primeSet P) (h : s ∈ family P Y) :
      primeSet s := fun p he => hp p (fam_sub h he)

  have mass_ge {P : Finset ℕ} {Y : ℕ} (hy : 1 ≤ Y) : 1 ≤ mass P Y := by
    have h : ∅ ∈ family P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [M] using hy⟩
    have he := single_le_sum (f:=fun s => (1:ℝ) / M s) (fun _ _ => by positivity) h
    simpa only [M,prod_empty,Nat.cast_one,div_one,mass] using he

  have fam_bound {P : Finset ℕ} (hp : primeSet P) (Y : ℕ) : (family P Y).card ≤ Y := by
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

  have second_moment {r : ℕ → ℕ} {P : Finset ℕ} (hp : primeSet P)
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

  have sieve {r : ℕ → ℕ} {P A : Finset ℕ} (hp : primeSet P)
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
      simp only [weight,hk]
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

  have square_part (n : ℕ) (hn : 0 < n) :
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

  have invsq_le (Y : ℕ) : ∑ k ∈ Icc 1 Y, (1:ℝ) / (k:ℝ)^2 ≤ 2 := by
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

  let covers (P Q : Finset ℕ) (Y : ℕ) := ∀ p : ℕ, p.Prime → p ≤ Y → p ∈ P ∪ Q

  have combine {P Q : Finset ℕ} {Y : ℕ} (hc : covers P Q Y)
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

  have mass_product {P Q : Finset ℕ} {Y : ℕ} (hc : covers P Q Y) :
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

  have interval_sieve {P A : Finset ℕ} {Y L R : ℕ} (hp : primeSet P) (hy : 1 ≤ Y)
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

/-- Absorb the two exceptional sets into the final count. -/
theorem count_scale {h F G d Y A B X Z : ℕ} (hy : 1 ≤ Y)
    (holes : h ≤ A+B+F+1)
    (near : h ≤ X+F+2) (far : h ≤ Z+2 ∨ B = 0)
    (hs : (X:ℝ)*A*Real.log (Y+1:ℕ) ≤
      2*((2*(d:ℝ)+(Y:ℝ)^4)*(6*(h:ℝ)+(Y:ℝ)^4)))
    (ht : (Z:ℝ)*B*Real.log (Y+1:ℕ) ≤
      2*((6*(h:ℝ)+(Y:ℝ)^4)*((G:ℝ)+(Y:ℝ)^4))) :
    h ≤ 4*(F+Y^4) ∨
      (h:ℝ)*Real.log (Y+1:ℕ) ≤ 168*((G:ℝ)+d+(Y:ℝ)^4) := by
  by_cases hc : h ≤ 4*(F+Y^4)
  · exact Or.inl hc
  right
  let t := Real.log (Y+1:ℕ)
  let w := (G:ℝ)+d+(Y:ℝ)^4
  have hw : 0 ≤ w := by unfold w; positivity
  have ht₀ : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  have h₀ : 1 ≤ Y^4 := one_le_pow₀ hy
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh : (Y:ℝ)^4 ≤ h := by exact_mod_cast (show Y^4 ≤ h by omega)
  have h₁ : (h:ℝ) ≤ 2*((A:ℝ)+B) := by exact_mod_cast (show h ≤ 2*(A+B) by omega)
  have h₂ : (h:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show h ≤ 2*X by omega)
  have h₃ : (h:ℝ)*B ≤ 2*(Z:ℝ)*B := by
    rcases far with h'|rfl
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show h ≤ 2*Z by omega)) (by positivity)
    · simp
  have h₄ : 2*(d:ℝ)+(Y:ℝ)^4 ≤ 2*w := by unfold w; linarith [Nat.cast_nonneg (α:=ℝ) G,sq_nonneg ((Y:ℝ)^2),show 0 ≤ (Y:ℝ)^4 by positivity]
  have h₅ : (G:ℝ)+(Y:ℝ)^4 ≤ w := by unfold w; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have h₆ : 6*(h:ℝ)+(Y:ℝ)^4 ≤ 7*h := by linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (h:ℝ)*(2*((A:ℝ)+B)*t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ ht₀) hp.le
    _ = 2*((h:ℝ)*A*t+h*B*t) := by ring
    _ ≤ 2*(2*(X:ℝ)*A*t+2*(Z:ℝ)*B*t) := by gcongr
    _ = 4*((X:ℝ)*A*t+Z*B*t) := by ring
    _ ≤ 4*(2*((2*(d:ℝ)+(Y:ℝ)^4)*(6*(h:ℝ)+(Y:ℝ)^4))+
      2*((6*(h:ℝ)+(Y:ℝ)^4)*((G:ℝ)+(Y:ℝ)^4))) :=
        mul_le_mul_of_nonneg_left (add_le_add hs ht) (by norm_num)
    _ ≤ 4*(2*(2*w*(7*h))+2*(7*h*w)) := by gcongr
    _ = _ := by unfold w; ring

/- Optimize rank plus eight times the defect. The maximum occurs
close enough to the final rank for the incoming-edge test to apply.
Unlike a maximum of the defect alone, the optimization permits a
controlled loss when passing to an earlier rank. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
theorem terminal {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {N Y G E F d : ℕ} (hy : 1 ≤ Y) (hef : E ≤ F)
    (old : ∀ s ≤ N, (Icc 1 (s-G) \ (range s).image f).card ≤ E)
    (jumps : ((range (N-2)).filter fun i =>
      f (i+2) ∈ Ioc (N-9*(G+E)) N ∧ f i ∉ Ioc (N-d) (N+d)).card ≤ F) :
    let S := (range N).image f
    let r := (S.filter (fun x => x ≤ N)).card
    let m := (Ioc r N ∩ S).card
    m ≤ 4*(F+Y^4) ∨
      (m:ℝ)*Real.log (Y+1:ℕ) ≤ 168*((G:ℝ)+d+(Y:ℝ)^4) := by
  classical
  intro S r m
  let seen (f : ℕ → ℕ) (N t : ℕ) := ((range t).image f).filter (fun x => x ≤ N)

  let holes (W : Finset ℕ) := (Icc 1 W.card \ W).card

  have holes_eq (W : Finset ℕ) : holes W = (W \ Icc 1 W.card).card := by
    unfold holes
    rw [card_sdiff,card_sdiff,inter_comm]
    simp

  have seen_mono (f : ℕ → ℕ) (N : ℕ) {s t : ℕ} (hst : s ≤ t) :
      seen f N s ⊆ seen f N t :=
    filter_subset_filter _ (image_mono f (range_mono hst))

  have seen_bound (f : ℕ → ℕ) (pos : ∀ i, 2 ≤ f i) (N t : ℕ) :
      (seen f N t).card ≤ N := by
    have h : seen f N t ⊆ Icc 1 N := by
      intro x hx
      obtain ⟨hm,hl⟩ := mem_filter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      exact mem_Icc.mpr ⟨Nat.le_of_succ_le (pos i),hl⟩
    simpa using card_le_card h

  have earliest (f : ℕ → ℕ) {N t r : ℕ} (hr : r ≤ (seen f N t).card) :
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

  let senders (f : ℕ → ℕ) (t L R r : ℕ) :=
    (range (t-2)).filter fun i => f i ∈ Ioc L R ∧ r < f (i+2)

  /- Except for the final two entries, every label in the upper band
  which was absent at the earlier prefix has a new successor at lag two.
  Charge a low successor to a newly occupied position below the cutoff. -/
  have count_senders (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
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

  have senders_sieve (inj : Function.Injective f) (_pos : ∀ i, 2 ≤ f i)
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
  have far_count (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
      (N t : ℕ) (hm : ∀ s ≤ t, (seen f N s).card + 8*holes (seen f N s) ≤
        (seen f N t).card + 8*holes (seen f N t)) :
      let W := seen f N t
      let v := W.card - 6*holes W
      0 < v → holes W ≤ (senders f t v W.card v).card + 2 := by
    intro W v hv
    have hw : W.card ≤ N := seen_bound f pos N t
    have hvw : v ≤ W.card := Nat.sub_le _ _
    obtain ⟨s,hs,hs'⟩ := earliest f (N:=N) (t:=t) hvw
    let E := seen f N s
    let I := Ioc v W.card
    have hs' : E.card = v := hs'
    have he : E.card + 8*holes E ≤ W.card + 8*holes W := hm s hs
    have hdist : W.card-v ≤ 6*holes W := by dsimp only [v];omega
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
      unfold holes
      rw [hs']
      exact card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))
    have h₃ : (I \ W).card ≤ holes W := by
      apply card_le_card
      apply sdiff_subset_sdiff _ (Subset.refl _)
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
      exact mem_Icc.mpr ⟨by omega,hu⟩
    have h₄ : (I \ W).card + (W ∩ I).card = 6*holes W := by
      rw [inter_comm W,card_sdiff_add_card_inter]
      unfold I
      rw [Nat.card_Ioc]
      dsimp only [v] at hv ⊢
      omega
    have hc := count_senders inj pos (t:=t) (s:=s) (hvw.trans hw) v W.card
    change (W ∩ I).card ≤ (E ∩ I).card+2+(senders f t v W.card v).card+
      ((Icc 1 v ∩ W) \ E).card at hc
    omega


  let key := fun i => (seen f N i).card + 8*holes (seen f N i)
  obtain ⟨t,ht,hm⟩ := exists_max_image (range (N+1)) key
    ⟨N,mem_range.mpr (by omega)⟩
  have htN : t ≤ N := Nat.le_of_lt_succ (mem_range.mp ht)
  let W := seen f N t
  let q := W.card
  let h := holes W
  let v := q-6*h
  let A := (Icc 2 q \ W) ∩ Ioc v q
  let B := (Icc 2 v \ W) ∩ Ioc (t-G) v
  let U := Icc 1 (t-G) \ (range t).image f
  let J := (range (N-2)).filter fun i =>
      f (i+2) ∈ Ioc (N-9*(G+E)) N ∧ f i ∉ Ioc (N-d) (N+d)
  let X := senders f t (N-d) (N+d) q
  let Z := senders f t v q v
  have hv : v ≤ q := Nat.sub_le _ _
  have hqt : q ≤ t := (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_range _)))
  have hqN : q ≤ N := hqt.trans htN
  have hU : U.card ≤ E := old t htN
  have hJ : J.card ≤ F := jumps
  have hqr : q ≤ r := card_le_card (seen_mono f N htN)
  have hm₁ : r+8*holes (seen f N N) ≤ q+8*h := hm N (mem_range.mpr (by omega))
  have hmr : m ≤ holes (seen f N N) := by
    rw [holes_eq]
    apply card_le_card
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_inter.mp hx).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).2,hu⟩,fun hx =>
      (not_le.mpr hl) (mem_Icc.mp hx).2⟩
  have hmh : m ≤ h := by omega
  have rlow : N ≤ r+G+E := by
    have hi : (Icc 1 (N-G) ∩ S) ⊆ seen f N N := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      have := (mem_Icc.mp h₁).2
      exact mem_filter.mpr ⟨h₂,by omega⟩
    have hc := card_sdiff_add_card_inter (Icc 1 (N-G)) S
    have ho : (Icc 1 (N-G) \ S).card ≤ E := old N le_rfl
    have hc' : (Icc 1 (N-G) ∩ S).card ≤ r := card_le_card hi
    rw [Nat.card_Icc] at hc
    omega
  have hbound : h ≤ G+E := by
    have hs : Icc 1 q \ W ⊆ U ∪ Ioc (t-G) t := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      rcases le_or_gt x (t-G) with hu'|hu'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hl,hu'⟩,fun h' =>
          hn (mem_filter.mpr ⟨h',hu.trans hqN⟩)⟩)
      exact mem_union_right _ (mem_Ioc.mpr ⟨hu',hu.trans hqt⟩)
    have hc : h ≤ U.card+(Ioc (t-G) t).card := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at hc
    omega
  have hband : N-9*(G+E) ≤ q := by omega
  have hp : h ≤ A.card+B.card+F+1 := by
    have hs : Icc 1 q \ W ⊆ insert 1 ((A ∪ B) ∪ U) := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      by_cases he : x = 1
      · exact mem_insert.mpr (Or.inl he)
      apply mem_insert_of_mem
      by_cases hu' : x ≤ t-G
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hl,hu'⟩,fun h' =>
          hn (mem_filter.mpr ⟨h',hu.trans hqN⟩)⟩)
      apply mem_union_left
      rcases le_or_gt x v with hx|hx
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hn⟩,
          mem_Ioc.mpr ⟨by omega,hx⟩⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hn⟩,
        mem_Ioc.mpr ⟨hx,hu⟩⟩)
    have hc : h ≤ ((A ∪ B) ∪ U).card+1 := (card_le_card hs).trans (card_insert_le _ _)
    have := card_union_le (A ∪ B) U
    have := card_union_le A B
    omega
  have hn : h ≤ X.card+F+2 := by
    let g := fun i => f (i+2)
    have hs : W \ Icc 1 q ⊆ insert (f 0) (insert (f 1) ((X ∪ J).image g)) := by
      intro x hx
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
      obtain ⟨he,hx⟩ := mem_filter.mp hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hi := mem_range.mp hi
      by_cases hi₀ : i = 0
      · exact mem_insert.mpr (Or.inl (by rw [hi₀]))
      apply mem_insert_of_mem
      by_cases hi₁ : i = 1
      · exact mem_insert.mpr (Or.inl (by rw [hi₁]))
      apply mem_insert_of_mem
      have hgt : q < f i := lt_of_not_ge (fun he =>
        hn (mem_Icc.mpr ⟨Nat.le_of_succ_le (pos i),he⟩))
      have hi' : i-2+2 = i := by omega
      refine mem_image.mpr ⟨i-2,?_,by dsimp only [g]; rw [hi']⟩
      by_cases hx' : f (i-2) ∈ Ioc (N-d) (N+d)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hx',by rwa [hi']⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by
        rw [hi']; exact mem_Ioc.mpr ⟨hband.trans_lt hgt,hx⟩,hx'⟩)
    have hm' : h = (W \ Icc 1 q).card := holes_eq W
    have hc := (card_le_card hs).trans (card_insert_le _ _)
    have := card_insert_le (f 1) ((X ∪ J).image g)
    have hc' := (card_image_le (s:=X ∪ J) (f:=g)).trans (card_union_le X J)
    omega
  have hf : h ≤ Z.card+2 ∨ B.card = 0 := by
    by_cases hv' : 0 < v
    · left
      apply far_count inj pos N t _ hv'
      exact fun s hs => hm s (mem_range.mpr (by omega))
    right
    simp [B,show v=0 by omega]
  have hl : q-v ≤ 6*h := by dsimp only [v];omega
  have hd : ((N+d-(N-d):ℕ):ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast (show N+d-(N-d) ≤ 2*d by omega)
  have hh : ((q-v:ℕ):ℝ) ≤ 6*(h:ℝ) := by exact_mod_cast hl
  have hg : ((v-(t-G):ℕ):ℝ) ≤ (G:ℝ) := by exact_mod_cast (show v-(t-G) ≤ G by omega)
  have hs := senders_sieve inj pos choose (L:=N-d) (R:=N+d) (t:=t) hy hqN A
    (inter_subset_right : A ⊆ Ioc v q) inter_subset_left
  have hz := senders_sieve inj pos choose (L:=v) (R:=q) (t:=t) hy (hv.trans hqN) B
    (inter_subset_right : B ⊆ Ioc (t-G) v) inter_subset_left
  rcases count_scale (G:=G) (d:=d) hy hp hn hf
      (hs.trans (by gcongr)) (hz.trans (by gcongr)) with ha|ha
  · exact Or.inl (hmh.trans ha)
  right
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmh)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega)))) ha

theorem scale_six {N : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ Real.log (N+1:ℕ)) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Real.log (N+1:ℕ) ≤ 6*Real.log (Y+1:ℕ) ∧
      (Y:ℝ)^4*Real.log (N+1:ℕ)^2 ≤ 36*(N:ℝ) := by
  have he : ∃ j : ℕ, N < j^6 :=
    ⟨N+1,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide : 6 ≠ 0) _)⟩
  have h : N < (Nat.find he)^6 := Nat.find_spec he
  have hj : Nat.find he ≠ 0 := by intro e; simp [e] at h
  obtain ⟨Y,hY⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [hY] at h
  have hy : 1 ≤ Y := by
    by_contra! hu
    simp [show Y = 0 by omega] at h
    omega
  have hle : Y^6 ≤ N := le_of_not_gt (Nat.find_min he (show Y < Nat.find he by omega))
  have hl : Real.log (N+1:ℕ) ≤ 6*Real.log (Y+1:ℕ) := by
    have hh : Real.log (N+1:ℕ) ≤ Real.log (((Y+1:ℕ):ℝ)^6) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  refine ⟨Y,hy,hl,?_⟩
  have hlog : Real.log (Y+1:ℕ) ≤ (Y:ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ)+1 by positivity)]
  have ht' : 0 ≤ Real.log (N+1:ℕ) := zero_le_one.trans ht
  calc
    _ ≤ (Y:ℝ)^4*(6*(Y:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht' (by linarith) 2) (by positivity)
    _ = 36*(Y:ℝ)^6 := by ring
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left 36 hle

set_option maxHeartbeats 1700000 in
theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.H3 := by
  rintro ⟨C,b,h₁⟩ h₂
  obtain ⟨D,b',hd⟩ := h₂ (18*C)
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨1008*(C+D+36),b+b'+k+1,?_⟩
  intro n hn T S r
  let f := fun i => a (i+1)
  let t := Real.log (T+1:ℕ)
  have ht : 1 ≤ t := by
    apply le_of_lt
    rw [show t = Real.log (T+1:ℕ) from rfl, Real.lt_log_iff_exp_lt (by positivity)]
    exact hk.trans_le (by exact_mod_cast (show k ≤ T+1 by unfold T;omega))
  have hp : 0 ≤ t := zero_le_one.trans ht
  have hts : t ≤ t^2 := by nlinarith
  obtain ⟨Y,hy,hty,hy4⟩ := scale_six (show 1 ≤ T by unfold T;omega) ht
  obtain ⟨G,E,hg,he,hold⟩ := h₁ n (by omega)
  change (G:ℝ)*t ≤ C*(T:ℝ) at hg
  change (E:ℝ)*t^2 ≤ C*(T:ℝ) at he
  have hw : ((9*(G+E):ℕ):ℝ)*t ≤ ((18*C:ℕ):ℝ)*T := by
    push_cast
    linarith only [hg,he,mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg (α:=ℝ) E)]
  obtain ⟨d,hdt,hj⟩ := hd n (by omega) _ hw
  let J := (range (T-2)).filter fun i =>
    f (i+2) ∈ Ioc (T-9*(G+E)) T ∧ f i ∉ Ioc (T-d) (T+d)
  change (d:ℝ)*t ≤ D*(T:ℝ) at hdt
  change (J.card:ℝ)*t^2 ≤ D*(T:ℝ) at hj
  change (Y:ℝ)^4*t^2 ≤ 36*(T:ℝ) at hy4
  change t ≤ 6*Real.log (Y+1:ℕ) at hty
  let m := (Ioc r T ∩ S).card
  obtain ⟨inj,pos,choose,_⟩ := orbit_facts
  have hlocal := terminal (f:=f) inj pos choose (N:=T) (d:=d) hy
    (show E ≤ E+J.card by omega) hold (show J.card ≤ E+J.card by omega)
  change (m:ℝ)*t^2 ≤ ((1008*(C+D+36):ℕ):ℝ)*T
  push_cast
  rcases hlocal with hm|hm
  · have hmc : (m:ℝ) ≤ 4*((E:ℝ)+J.card+(Y:ℝ)^4) := by exact_mod_cast hm
    linarith only [he,hj,hy4,mul_le_mul_of_nonneg_right hmc (sq_nonneg t),
      show 0 ≤ (C:ℝ)*T by positivity,show 0 ≤ (D:ℝ)*T by positivity,
      Nat.cast_nonneg (α:=ℝ) T]
  · change (m:ℝ)*Real.log (Y+1:ℕ) ≤ 168*((G:ℝ)+d+(Y:ℝ)^4) at hm
    linarith only [mul_le_mul_of_nonneg_left hty (show 0 ≤ (m:ℝ)*t by positivity),
      mul_le_mul_of_nonneg_right hm hp,hg,hdt,hy4,
      mul_le_mul_of_nonneg_left hts (show 0 ≤ (Y:ℝ)^4 by positivity)]

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H3_R1
