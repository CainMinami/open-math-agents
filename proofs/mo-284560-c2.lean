import OMAStatements.S_mo_284560_c2

open scoped NumberField nonZeroDivisors
open NumberField Finset

namespace OMA.S_mo_284560_c2

variable {K : Type} [Field K] [NumberField K] {d : ℕ} (B : BasisData K d)

lemma gauss_congr {a r s : ℤ} (h : r ≡ s [ZMOD a]) :
    gauss B a r = gauss B a s := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp h
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.span {(a : 𝓞 K), B.ω + r} = Ideal.span {(a : 𝓞 K), B.ω + ↑(r + a*k)}
  rw [Int.cast_add, Int.cast_mul, ← add_assoc, Ideal.span_pair_add_left_mul]

lemma coprime_span {R : Type} [CommRing R] {a b : R} (z : R) (h : IsCoprime a b) :
    Ideal.span {a*b, z} = Ideal.span {a, z} * Ideal.span {b, z} := by
  obtain ⟨u, v, huv⟩ := h
  have ha : a ∈ Ideal.span ({a,z} : Set R) := Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({b,z} : Set R) := Ideal.subset_span (by simp)
  have hz : z ∈ Ideal.span ({a*b,z} : Set R) := Ideal.subset_span (by simp)
  have hza : z ∈ Ideal.span ({a,z} : Set R) := Ideal.subset_span (by simp)
  have hzb : z ∈ Ideal.span ({b,z} : Set R) := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.mul_mem_mul ha hb, ?_⟩
    have he : z = u * (a * z) + v * (z * b) := by linear_combination -z * huv
    have hm := add_mem (Ideal.mul_mem_left _ u (Ideal.mul_mem_mul ha hzb))
      (Ideal.mul_mem_left _ v (Ideal.mul_mem_mul hza hb))
    rwa [← he] at hm
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span (by simp), Ideal.mul_mem_left _ _ hz,
      Ideal.mul_mem_right _ _ hz, Ideal.mul_mem_left _ _ hz⟩

lemma gauss_mul {m n : ℕ} (h : m.Coprime n) (r : ℤ) :
    gauss B ↑(m*n) r = gauss B m r * gauss B n r := by
  unfold gauss
  rw [← map_mul]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.span {((↑(m*n : ℕ) : ℤ) : 𝓞 K), B.ω + r} =
    Ideal.span {((↑m : ℤ) : 𝓞 K), B.ω + r} * Ideal.span {((↑n : ℤ) : 𝓞 K), B.ω + r}
  rw [Nat.cast_mul, Int.cast_mul]
  exact coprime_span _ ((Nat.isCoprime_iff_coprime.mpr h).map (Int.castRingHom (𝓞 K)))

lemma weight_mul (χ : Character K) (C D : ClassGroup (𝓞 K)) :
    weight χ (C * D) = weight χ C * weight χ D := by
  unfold weight
  rw [QuotientGroup.mk_mul, ofMul_mul, AddChar.map_add_eq_mul]

lemma poly_congr {r s a : ℤ} (h : r ≡ s [ZMOD a]) :
    poly B r ≡ poly B s [ZMOD a] :=
  ((h.pow 2).add (h.mul_left B.t)).add_right B.q

lemma mem_roots {m : ℕ} {r : ℤ} :
    r ∈ roots B m ↔ (0 ≤ r ∧ r < m) ∧ (m : ℤ) ∣ poly B r := by
  simp [roots]

lemma root_mod {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : (m : ℤ) ∣ poly B r) :
    r % (m : ℤ) ∈ roots B m := by
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  exact (mem_roots B).mpr ⟨⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩,
    (poly_congr B (Int.mod_modEq r m)).dvd_iff.mpr hr⟩

lemma root_unique {m : ℕ} {r s : ℤ} (hr : r ∈ roots B m) (hs : s ∈ roots B m)
    (h : r ≡ s [ZMOD (m : ℤ)]) : r = s := by
  obtain ⟨⟨h1,h2⟩,_⟩ := (mem_roots B).mp hr
  obtain ⟨⟨h3,h4⟩,_⟩ := (mem_roots B).mp hs
  exact (Int.emod_eq_of_lt h1 h2).symm.trans (Eq.trans h (Int.emod_eq_of_lt h3 h4))

lemma crt {m n : ℕ} (h : m.Coprime n) (r s : ℤ) :
    (r ≡ s [ZMOD (m : ℤ)] ∧ r ≡ s [ZMOD (n : ℤ)]) ↔ r ≡ s [ZMOD ↑(m*n : ℕ)] := by
  rw [Nat.cast_mul]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)

/-- 中国剩余定理同时分解根和理想类。 -/
lemma factor_mul (χ : Character K) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m.Coprime n) :
    factorSum B χ (m*n) = factorSum B χ m * factorSum B χ n := by
  unfold factorSum
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun r _ => (r % (m : ℤ), r % (n : ℤ))) ?_ ?_ ?_ ?_
  · intro r hr
    have hd := (mem_roots B).mp hr |>.2
    rw [Nat.cast_mul] at hd
    exact mem_product.mpr ⟨root_mod B hm (dvd_of_mul_right_dvd hd),
      root_mod B hn (dvd_of_mul_left_dvd hd)⟩
  · intro r hr s hs he
    exact root_unique B hr hs ((crt h r s).mp ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)
  · rintro ⟨r,s⟩ hrs
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    obtain ⟨u,v,huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    let z : ℤ := r + m * (u * (s-r))
    have hz : z ≡ r [ZMOD (m : ℤ)] := Int.modEq_add_fac_self
    have hz' : z ≡ s [ZMOD (n : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨v * (s-r), ?_⟩
      dsimp [z]
      linear_combination (r-s) * huv
    have hd : (↑(m*n : ℕ) : ℤ) ∣ poly B z := by
      rw [← Int.modEq_zero_iff_dvd, ← crt h]
      exact ⟨(poly_congr B hz).trans ((mem_roots B).mp hr).2.modEq_zero_int,
        (poly_congr B hz').trans ((mem_roots B).mp hs).2.modEq_zero_int⟩
    have hw := root_mod B (mul_pos hm hn) hd
    refine ⟨_, hw, Prod.ext ?_ ?_⟩
    · exact Eq.trans ((crt h _ _).mpr (Int.mod_modEq z _)).1
        (Eq.trans hz (Int.emod_eq_of_lt ((mem_roots B).mp hr).1.1 ((mem_roots B).mp hr).1.2))
    · exact Eq.trans ((crt h _ _).mpr (Int.mod_modEq z _)).2
        (Eq.trans hz' (Int.emod_eq_of_lt ((mem_roots B).mp hs).1.1 ((mem_roots B).mp hs).1.2))
  · intro r _
    dsimp only
    rw [gauss_mul B h, weight_mul, gauss_congr B (Int.mod_modEq r m),
      gauss_congr B (Int.mod_modEq r n)]

lemma factor_one (χ : Character K) : factorSum B χ 1 = 1 := by
  have hr : roots B 1 = {0} := by
    ext r
    simp only [mem_roots, Nat.cast_one, one_dvd, and_true, mem_singleton]
    omega
  have he : lattice B 1 0 = 1 := by
    apply Subtype.ext
    change Ideal.span {((1 : ℤ) : 𝓞 K), B.ω + ↑(0 : ℤ)} = (1 : Ideal (𝓞 K))
    rw [Int.cast_one, Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq, Ideal.one_eq_top]
  simp [factorSum, hr, gauss, he, weight]

lemma factor_prod (χ : Character K) {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, factorSum B χ (p ^ n.factorization p)) = factorSum B χ n := by
  suffices ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      (∏ p ∈ s, factorSum B χ (p ^ n.factorization p)) =
        factorSum B χ (∏ p ∈ s, p ^ n.factorization p) by
    rw [this _ (Subset.refl _), ← Nat.prod_primeFactors_pow_factorization hn.ne']
  intro s
  induction s using Finset.induction_on with
  | empty => simp [factor_one]
  | @insert p s hp ih =>
    intro hs
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    have pp := Nat.prime_of_mem_primeFactors hp'
    rw [prod_insert hp, prod_insert hp, ih hs']
    symm
    apply factor_mul B χ (pow_pos pp.pos _)
    · exact prod_pos fun i hi => pow_pos (Nat.prime_of_mem_primeFactors (hs' hi)).pos _
    · exact Nat.coprime_prod_right_iff.mpr fun i hi =>
        Nat.coprime_pow_primes _ _ pp (Nat.prime_of_mem_primeFactors (hs' hi))
          (by rintro rfl; contradiction)

open scoped Classical

lemma projected (C : ClassGroup (𝓞 K)) :
    (∑ χ : Character K, weight χ C) =
      (if ∃ D : ClassGroup (𝓞 K), D ^ 4 = C then (Nat.card (Genus4 K) : ℂ) else 0) := by
  classical
  let := Fintype.ofFinite (Additive (Genus4 K))
  unfold weight
  rw [AddChar.sum_apply_eq_ite]
  have he : Additive.ofMul (QuotientGroup.mk C : Genus4 K) = 0 ↔
      ∃ D : ClassGroup (𝓞 K), D ^ 4 = C := by
    change (QuotientGroup.mk C : Genus4 K) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    rfl
  simp only [he, ← Nat.card_eq_fintype_card]
  rfl

lemma coefficient_ne {n : ℕ} (hn : 0 < n) :
    coefficient B n ≠ 0 ↔ ∃ r : ℤ, (n : ℤ) ∣ poly B r ∧
      ∃ C : ClassGroup (𝓞 K), C ^ 4 = gauss B n r := by
  unfold coefficient
  simp_rw [factor_prod B _ hn, factorSum]
  rw [sum_comm]
  simp_rw [projected]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_ne_zero_iff]
  have hp : (Nat.card (Genus4 K) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Genus4 K)).ne'
  rw [and_iff_left hp, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    exact ⟨r, ((mem_roots B).mp hr).2, hc⟩
  · rintro ⟨r,hr,hc⟩
    refine ⟨_, mem_filter.mpr ⟨root_mod B hn hr, ?_⟩⟩
    rw [gauss_congr B (Int.mod_modEq r n)]
    exact hc

lemma poly_pos (r : ℤ) : 0 < poly B r := by
  have hd : 0 < (d : ℤ) := by exact_mod_cast B.pos
  unfold poly
  nlinarith [B.disc, sq_nonneg (B.t + 2*r)]

lemma gauss_swap {a r c : ℤ} (ha : 0 < a) (hc : 0 < c) (he : a*c = poly B r) :
    gauss B a r = gauss B c (-B.t-r) := by
  let z : 𝓞 K := B.ω + ↑(-B.t-r)
  have e : z * (B.ω + r) = -((a : 𝓞 K) * c) := by
    have h : (a : 𝓞 K) * c = (r : 𝓞 K)^2 + (B.t : 𝓞 K)*r + B.q := by
      unfold poly at he
      exact_mod_cast he
    dsimp [z]
    push_cast
    rw [h]
    linear_combination B.root
  have ha' : (a : 𝓞 K) ≠ 0 := by exact_mod_cast ha.ne'
  have hc' : (c : 𝓞 K) ≠ 0 := by exact_mod_cast hc.ne'
  have hz : z ≠ 0 := left_ne_zero_of_mul (show z * (B.ω + r) ≠ 0 by
    rw [e]; exact neg_ne_zero.mpr (mul_ne_zero ha' hc'))
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨z, a, hz, ha', ?_⟩
  change Ideal.span {z} * Ideal.span {(a : 𝓞 K), B.ω + r} =
    Ideal.span {(a : 𝓞 K)} * Ideal.span {(c : 𝓞 K), z}
  rw [Ideal.span_insert (a : 𝓞 K) {B.ω + r}, Ideal.span_insert (c : 𝓞 K) {z},
    Ideal.mul_sup, Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton, e, Ideal.span_singleton_neg, mul_comm z (a : 𝓞 K), sup_comm]

/-- 约化二次型的每个正表示值都至少为首项系数。 -/
lemma reduced_le {a b c x y : ℤ} (ha : 0 < a) (hb : -a ≤ b ∧ b ≤ a) (hc : a ≤ c)
    (hp : 0 < a*x^2 + b*x*y + c*y^2) : a ≤ a*x^2 + b*x*y + c*y^2 := by
  have hs : 0 < x^2 + y^2 := by
    by_contra! h
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx,hy] at hp
  have hcy := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
  rcases le_total 0 (x*y) with h|h
  · have hh : 1 ≤ x^2 - x*y + y^2 := by
      have : 0 < x^2 - x*y + y^2 := by nlinarith [sq_nonneg (x-y)]
      omega
    nlinarith [mul_le_mul_of_nonneg_left hh ha.le, mul_le_mul_of_nonneg_right hb.1 h]
  · have hh : 1 ≤ x^2 + x*y + y^2 := by
      have : 0 < x^2 + x*y + y^2 := by nlinarith [sq_nonneg (x+y)]
      omega
    nlinarith [mul_le_mul_of_nonneg_left hh ha.le, mul_le_mul_of_nonpos_right hb.2 h]

lemma center {a : ℤ} (ha : 0 < a) (r : ℤ) :
    ∃ k : ℤ, -a ≤ B.t + 2*(r + a*k) ∧ B.t + 2*(r + a*k) ≤ a := by
  let b := B.t + 2*r + a
  have hp : 0 < 2*a := by omega
  refine ⟨-(b / (2*a)), ?_⟩
  have h1 := Int.emod_nonneg b hp.ne'
  have h2 := Int.emod_lt_of_pos b hp
  have he : B.t + 2*(r + a*(-(b / (2*a)))) = b % (2*a) - a := by
    rw [Int.emod_def]
    dsimp [b]
    ring
  omega

/-- 先平移再交换坐标，以严格递减的首项系数作归纳。 -/
lemma realize {n : ℕ} {a r c : ℤ} (ha : 0 < a) (he : a*c = poly B r)
    (hm : minimumAt a (B.t + 2*r) c n) :
    ∃ s : ℤ, (n : ℤ) ∣ poly B s ∧ gauss B a r = gauss B n s := by
  generalize hk : a.toNat = k
  induction k using Nat.strong_induction_on generalizing a r c with
  | h k ih =>
    obtain ⟨u,hu⟩ := center B ha r
    let s := r + a*u
    let v := a*u^2 + (B.t+2*r)*u + c
    have hv : a*v = poly B s := by
      dsimp [s,v,poly]
      unfold poly at he
      linear_combination he
    have hvp : 0 < v := pos_of_mul_pos_right (hv.symm ▸ poly_pos B s : 0 < a*v) ha.le
    have hg : gauss B a r = gauss B a s := gauss_congr B Int.modEq_add_fac_self.symm
    have hf (x y : ℤ) : form a (B.t + 2*s) v x y = form a (B.t + 2*r) c (x+u*y) y := by
      unfold form
      dsimp [s,v]
      ring
    obtain ⟨hn,⟨x,y,hxy⟩,hmin⟩ := hm
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    have ha' : (n : ℤ) ≤ a := by
      simpa [form] using hmin 1 0 (by simpa [form] using ha)
    have hxy' : form a (B.t + 2*s) v (x-u*y) y = n := by rw [hf, sub_add_cancel, hxy]
    rcases le_or_gt a v with hl|hl
    · have hh : a ≤ (n : ℤ) := by
        rw [← hxy']
        exact reduced_le ha hu hl (show 0 < form a (B.t + 2*s) v (x-u*y) y by rwa [hxy'])
      have heq := le_antisymm hh ha'
      exact ⟨s, ⟨v, by rw [← heq,hv]⟩, by rw [← heq,hg]⟩
    · have he' : v*a = poly B (-B.t-s) := by
        rw [mul_comm,hv]
        unfold poly
        ring
      have hswap (i j : ℤ) : form v (B.t + 2*(-B.t-s)) a i j = form a (B.t + 2*s) v (-j) i := by
        unfold form
        ring
      have hm' : minimumAt v (B.t + 2*(-B.t-s)) a n := by
        refine ⟨hn, ⟨y,-(x-u*y), ?_⟩, ?_⟩
        · rw [hswap, neg_neg, hxy']
        · intro i j
          rw [hswap, hf]
          exact hmin _ _
      obtain ⟨w,hw,hw'⟩ := ih v.toNat (by omega) hvp he' hm' rfl
      exact ⟨w, hw, hg.trans ((gauss_swap B ha hvp hv).trans hw')⟩

/-- 截止范围内，配方恒等式排除了更小的正表示值。 -/
lemma small_minimum {n : ℕ} (hn : 0 < n) (hd : n ^ 4 ≤ d) {r c : ℤ}
    (he : (n : ℤ)*c = poly B r) : minimumAt n (B.t + 2*r) c n := by
  refine ⟨hn, ⟨1, 0, by simp [form]⟩, ?_⟩
  intro x y hp
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  by_cases ho : n = 1
  · omega
  by_cases hy : y = 0
  · subst y
    simp only [form, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hp ⊢
    have hx : x ≠ 0 := by rintro rfl; simp at hp
    have hx' : 1 ≤ x^2 := by
      have := sq_pos_of_ne_zero hx
      omega
    simpa using mul_le_mul_of_nonneg_left hx' hn'.le
  have hsq : 4 ≤ (n : ℤ)^2 := by
    have h : (2 : ℤ) ≤ n := by omega
    nlinarith
  have hd' : (n : ℤ)^4 ≤ d := by exact_mod_cast hd
  have hb : 4*(n : ℤ)^2 ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (n : ℤ))]
  have hy' : 1 ≤ y^2 := by
    have := sq_pos_of_ne_zero hy
    omega
  have hform : 4*(n : ℤ)*form n (B.t + 2*r) c x y =
      (2*(n : ℤ)*x + (B.t+2*r)*y)^2 + (d : ℤ)*y^2 := by
    unfold form
    unfold poly at he
    linear_combination 4*y^2 * he - y^2 * B.disc
  apply le_of_mul_le_mul_left _ (show 0 < 4*(n : ℤ) by omega)
  rw [hform]
  nlinarith [mul_le_mul_of_nonneg_left hy' (Int.natCast_nonneg d),
    sq_nonneg (2*(n : ℤ)*x + (B.t+2*r)*y)]

lemma middle_coeff {a b c : ℤ} (he : b^2 - 4*a*c = -(d : ℤ)) :
    ∃ r : ℤ, b = B.t + 2*r ∧ a*c = poly B r := by
  have h2 : (2 : ℤ) ∣ (b-B.t)^2 := by
    refine ⟨2*(a*c-B.q) + B.t^2 - b*B.t, ?_⟩
    linear_combination he - B.disc
  obtain ⟨r,hr⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow h2
  have hb : b = B.t + 2*r := by omega
  refine ⟨r,hb,?_⟩
  rw [hb] at he
  unfold poly
  nlinarith [B.disc]

lemma mem_minima (n : ℕ) :
    n ∈ minima B ↔ n ∈ Icc 1 d.sqrt.sqrt ∧ coefficient B n ≠ 0 := by
  rw [mem_Icc, Nat.le_sqrt, Nat.le_sqrt, show n*n*(n*n) = n^4 by ring]
  constructor
  · rintro ⟨hd, a, b, c, ha, he, ⟨C,hC⟩, hm⟩
    obtain ⟨r,rfl,hr⟩ := middle_coeff B he
    rw [show (B.t+2*r-B.t)/2 = r by omega] at hC
    obtain ⟨s,hs,hg⟩ := realize B ha hr hm
    exact ⟨⟨hm.1, hd⟩, (coefficient_ne B hm.1).mpr ⟨s,hs,C,hC.trans hg⟩⟩
  · rintro ⟨⟨hn,hd⟩,h⟩
    obtain ⟨r, ⟨c,hc⟩, hC⟩ := (coefficient_ne B hn).mp h
    refine ⟨hd,n,B.t+2*r,c,by exact_mod_cast (show 0 < n from hn),?_,?_,
      small_minimum B hn hd hc.symm⟩
    · unfold poly at hc
      nlinarith [B.disc]
    · rwa [show (B.t+2*r-B.t)/2 = r by omega]

/-- 从任意整基 x,y 构造 ω = x·ȳ。两嵌入下 ω 之差的平方即域判别式。 -/
lemma basis_exists (hd : 0 < d) (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(d : ℤ)) : Nonempty (BasisData K d) := by
  let e : Fin 2 ≃ (K →ₐ[ℚ] ℂ) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card ℚ K ℂ).trans hK)).symm
  let f : 𝓞 K →+* ℂ := (e 0).toRingHom.comp (algebraMap (𝓞 K) K)
  let g : 𝓞 K →+* ℂ := (e 1).toRingHom.comp (algebraMap (𝓞 K) K)
  have tr (x : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) x : ℂ) = f x + g x := by
    calc
      _ = algebraMap ℚ ℂ (Algebra.trace ℚ K (x : K)) := by
        rw [← Algebra.coe_trace_int]; simp
      _ = ∑ σ : K →ₐ[ℚ] ℂ, σ (x : K) := trace_eq_sum_embeddings ℂ
      _ = _ := by
        rw [← Equiv.sum_comp e, Fin.sum_univ_two]
        rfl
  have nm (x : 𝓞 K) : (Algebra.norm ℤ x : ℂ) = f x * g x := by
    calc
      _ = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := by
        rw [← Algebra.coe_norm_int]; simp
      _ = ∏ σ : K →ₐ[ℚ] ℂ, σ (x : K) := Algebra.norm_eq_prod_embeddings ℚ ℂ _
      _ = _ := by
        rw [← Equiv.prod_comp e, Fin.prod_univ_two]
        rfl
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K)
    (show Module.finrank ℤ (𝓞 K) = 2 by rw [RingOfIntegers.rank, hK])
  let w := b 0 * (↑(Algebra.trace ℤ (𝓞 K) (b 1)) - b 1)
  refine ⟨⟨Algebra.trace ℤ (𝓞 K) w, Algebra.norm ℤ w, w, hd, ?_, ?_⟩⟩
  · rw [← hD, ← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    apply Int.cast_injective (α := ℂ)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, tr, nm, map_mul, Int.cast_ofNat]
    simp only [w, map_mul, map_sub, map_intCast, tr]
    ring
  · have hinj : Function.Injective f :=
      (e 0).injective.comp (RingOfIntegers.coe_injective (K := K))
    apply hinj
    simp only [map_add, map_sub, map_pow, map_mul, map_intCast, tr, nm, map_zero]
    ring

end OMA.S_mo_284560_c2

open OMA.S_mo_284560_c2

theorem OMA.solution : type_of% @OMA.S_mo_284560_c2.main := by
  classical
  intro K _ _ d hd hK hD
  refine ⟨basis_exists hd hK hD, ?_⟩
  intro B
  have h : minima B =
      ↑((Icc 1 d.sqrt.sqrt).filter fun n => coefficient B n ≠ 0) := by
    ext n
    rw [mem_minima, Finset.mem_coe, mem_filter]
  rw [h, Set.ncard_coe_finset, countFormula]
  simpa only [ne_eq, ite_not, Nat.cast_id] using
    (sum_boole (R := ℕ) (fun n => coefficient B n ≠ 0) (Icc 1 d.sqrt.sqrt)).symm
