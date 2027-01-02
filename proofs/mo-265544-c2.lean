import OMAStatements.S_mo_265544_c2

namespace OMA.S_mo_265544_c2
open Polynomial Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/- Hanson–Petridis 插值法。取节点 -a，使同一个矩恒等式既能计算
最高次项的系数，又能计算在 b 处的 Taylor 展开。 -/
private def weight (s : Finset (ZMod p)) (a : ZMod p) : ZMod p :=
  (∏ b ∈ s.erase a, (-a - -b))⁻¹

private lemma moment (s : Finset (ZMod p)) {n : ℕ} (hs : s.card = n + 1)
    (z : ZMod p) {i : ℕ} (hi : i ≤ n) :
    ∑ a ∈ s, weight s a * (z + -a) ^ i = if i = n then 1 else 0 := by
  have inj : Set.InjOn (fun a : ZMod p => -a) (s : Set (ZMod p)) :=
    fun _ _ _ _ h => neg_injective h
  have hd : ((X + C z) ^ i).degree < (s.card : WithBot ℕ) := by
    rw [degree_pow, degree_X_add_C, hs]
    simpa using (show (i : WithBot ℕ) < ↑(n + 1) by exact_mod_cast Nat.lt_succ_of_le hi)
  have h := Lagrange.coeff_eq_sum inj hd
  rw [hs, Nat.add_sub_cancel, coeff_X_add_C_pow] at h
  calc
    _ = (z ^ (i - n) * (i.choose n : ZMod p)) := by
      rw [h]
      apply sum_congr rfl
      intro a _
      simp only [weight, eval_pow, eval_add, eval_X, eval_C, div_eq_mul_inv]
      rw [add_comm z, mul_comm]
    _ = _ := by
      rcases hi.eq_or_lt with rfl | hlt
      · simp
      · simp [hlt.ne, Nat.choose_eq_zero_of_lt hlt]

private def auxPoly (s : Finset (ZMod p)) (l : ℕ) (u : ZMod p) : (ZMod p)[X] :=
  (∑ a ∈ s, C (weight s a) * (X + C (-a)) ^ l) - C u

private lemma auxCoeff (s : Finset (ZMod p)) (l j : ℕ) (u z : ZMod p) :
    (taylor z (auxPoly s l u)).coeff j =
      (∑ a ∈ s, weight s a * (z + -a) ^ (l - j)) * (l.choose j : ZMod p) -
      (if j = 0 then u else 0) := by
  simp only [auxPoly, map_sub, map_sum, taylor_C, taylor_mul, taylor_pow, map_add (taylor z),
    taylor_X, add_assoc, ← map_add (C : ZMod p →+* (ZMod p)[X]), coeff_sub,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_C, sum_mul, mul_assoc]

private lemma choose_nonzero {l d : ℕ} (hd : d ≤ l) (hl : l < p) :
    (l.choose d : ZMod p) ≠ 0 := by
  intro h
  have hv := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hfac : p ∣ l.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _
  exact hl.not_ge ((Fact.out : p.Prime).dvd_factorial.mp hfac)

private lemma polyDegree (s : Finset (ZMod p)) {n d : ℕ} (hs : s.card = n + 1)
    (hd : 0 < d) (hl : d + n < p) (u : ZMod p) :
    auxPoly s (d+n) u ≠ 0 ∧ (auxPoly s (d+n) u).natDegree ≤ d := by
  have coef (j : ℕ) (hj : d ≤ j) :
      (auxPoly s (d+n) u).coeff j =
        (if d+n-j = n then 1 else 0) * ((d+n).choose j : ZMod p) := by
    have h := auxCoeff s (d+n) j u 0
    rwa [taylor_zero, moment s hs 0 (by omega : d+n-j ≤ n),
      if_neg (by omega : j ≠ 0), sub_zero] at h
  constructor
  · intro h
    have ht := coef d le_rfl
    rw [h, coeff_zero, if_pos (by omega), one_mul] at ht
    exact choose_nonzero (by omega) hl ht.symm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hn : n = 0
    · rw [coef j hj.le, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [coef j hj.le, if_neg (by omega), zero_mul]

private lemma multipleRoot (s : Finset (ZMod p)) {n d : ℕ} (hs : s.card = n + 1)
    (u b : ZMod p) (hb : ∀ a ∈ s, b ≠ a → (b - a) ^ d = u) :
    (X - C b) ^ n ∣ auxPoly s (d+n) u := by
  have ht : X ^ n ∣ taylor b (auxPoly s (d+n) u) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [auxCoeff]
    have lower : ∑ a ∈ s, weight s a * (b + -a) ^ (d+n-j) =
        u * (∑ a ∈ s, weight s a * (b + -a) ^ (n-j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [show d+n-j = d+(n-j) by omega, pow_add, ← sub_eq_add_neg]
      by_cases he : b = a
      · rw [he, sub_self, zero_pow (by omega : n-j ≠ 0), mul_zero, mul_zero, mul_zero]
      · rw [hb a ha he]
        ring
    rw [lower, moment s hs b (Nat.sub_le n j)]
    by_cases hz : j = 0
    · subst j
      simp
    · simp [hz, show n-j ≠ n by omega]
  obtain ⟨q, hq⟩ := ht
  have hh := congrArg (taylor (-b)) hq
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow,
    map_neg, ← sub_eq_add_neg] at hh
  exact ⟨_, hh⟩

private lemma colourBound (s : Finset (ZMod p)) {n d : ℕ} (hs : s.card = n + 1)
    (hd : 0 < d) (hl : d + n < p) (u : ZMod p)
    (h : ∀ b ∈ s, ∀ a ∈ s, b ≠ a → (b - a) ^ d = u) :
    (n + 1) * n ≤ d := by
  let P := auxPoly s (d+n) u
  obtain ⟨hp, hdeg⟩ := polyDegree s hs hd hl u
  calc
    _ = ∑ _a ∈ s, n := by simp [hs]
    _ ≤ ∑ a ∈ s, P.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots, le_rootMultiplicity_iff hp]
      exact multipleRoot s hs u a (h a ha)
    _ ≤ ∑ a : ZMod p, P.roots.count a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
    _ ≤ P.natDegree := card_roots' _
    _ ≤ d := hdeg

private lemma freeOfColour {d m : ℕ} (hd : 0 < d) (hp : 2 * d < p)
    (G : SimpleGraph (ZMod p)) (u : ZMod p)
    (h : ∀ b a, G.Adj b a → (b - a) ^ d = u) (hm : d < m * (m-1)) :
    G.CliqueFree m := by
  let n := min (m-1) d
  have hm' : 1 < m := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle, mul_zero] at hm
    omega
  have hn : d < (n+1)*n := by
    unfold n
    rcases le_total (m-1) d with hl | hl
    · rwa [min_eq_left hl, Nat.sub_add_cancel (by omega)]
    · rw [min_eq_right hl]
      nlinarith
  apply SimpleGraph.CliqueFree.mono (show n+1 ≤ m by unfold n; omega)
  intro s hs
  apply hn.not_ge
  exact colourBound s hs.card_eq hd (by unfold n; omega) u
    fun b hb a ha hne => h b a (hs.isClique hb ha hne)

/- 对所有仿射映射计算中心化指示函数的二阶矩。
两个不同输入的像在有限域平面上均匀分布。 -/
private def centred (A : Finset (ZMod p)) (x : ZMod p) : ℤ :=
  (if x ∈ A then (p : ℤ) else 0) - A.card

private lemma meanZero (A : Finset (ZMod p)) :
    ∑ x, centred A x = 0 := by
  simp only [centred, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  ring

private lemma normBound (A : Finset (ZMod p)) :
    ∑ x, (centred A x) ^ 2 ≤ (p : ℤ)^2 * A.card := by
  calc
    _ ≤ ∑ x : ZMod p, ((if x ∈ A then (p : ℤ)^2 else 0) -
          2 * (A.card : ℤ) * centred A x) := by
      apply sum_le_sum
      intro x _
      unfold centred
      split <;> nlinarith [sq_nonneg (A.card : ℤ)]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, meanZero, sum_ite_mem, univ_inter, sum_const,
        nsmul_eq_mul]
      ring

private def lineVal (z : ZMod p × ZMod p) (t : ZMod p) := z.1 * t + z.2

private lemma crossZero (A : Finset (ZMod p)) {t u : ZMod p} (h : t ≠ u) :
    ∑ z : ZMod p × ZMod p, centred A (lineVal z t) * centred A (lineVal z u) = 0 := by
  let g := fun z : ZMod p × ZMod p => (lineVal z t, lineVal z u)
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    obtain ⟨ht, hu⟩ := Prod.mk.inj he
    change a*t+b = c*t+d at ht
    change a*u+b = c*u+d at hu
    have hac : a = c := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      linear_combination ht - hu
    subst c
    rw [add_left_cancel ht]
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  rw [Fintype.sum_equiv e (fun z => centred A (lineVal z t) * centred A (lineVal z u))
      (fun z => centred A z.1 * centred A z.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [← mul_sum, meanZero, mul_zero, sum_const_zero]

private lemma diagBound (A : Finset (ZMod p)) (t : ZMod p) :
    (∑ z : ZMod p × ZMod p, centred A (lineVal z t) * centred A (lineVal z t)) ≤
    (p : ℤ)^3 * A.card := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _a : ZMod p, (p : ℤ)^2 * A.card := by
      apply sum_le_sum
      intro a _
      rw [Fintype.sum_equiv (Equiv.addLeft (a*t)) _ (fun x => centred A x ^ 2)
        (fun b => by simp [lineVal, sq])]
      exact normBound A
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

private def discrepancy (A T : Finset (ZMod p)) (z : ZMod p × ZMod p) : ℤ :=
  ∑ t ∈ T, centred A (lineVal z t)

private lemma secondMoment (A T : Finset (ZMod p)) :
    ∑ z, (discrepancy A T z)^2 ≤ (T.card : ℤ) * (p^3 * (A.card : ℤ)) := by
  unfold discrepancy
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ T, (p : ℤ)^3 * A.card := by
      apply sum_le_sum
      intro t ht
      rw [sum_comm, sum_eq_single_of_mem t ht]
      · exact diagBound A t
      · intro u _ hu
        exact crossZero A hu
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma avoidBound (A T : Finset (ZMod p))
    (h : ∀ a ∈ T, ∀ b ∈ A, ∀ t ∈ T, a*t+b ∉ A) :
    (T.card * A.card)^2 ≤ p^3 := by
  have lower : ((T.card : ℤ) * A.card) * ((T.card : ℤ) * A.card)^2 ≤
      ∑ z, (discrepancy A T z)^2 := by
    calc
      _ = ∑ _z ∈ T ×ˢ A, ((T.card : ℤ) * A.card)^2 := by
        rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
      _ = ∑ z ∈ T ×ˢ A, (discrepancy A T z)^2 := by
        apply sum_congr rfl
        rintro ⟨a,b⟩ hz
        obtain ⟨ha,hb⟩ := mem_product.mp hz
        have hv : discrepancy A T (a,b) = ∑ _t ∈ T, -(A.card : ℤ) := by
          apply sum_congr rfl
          intro t ht
          change (if a*t+b ∈ A then (p : ℤ) else 0) - A.card = _
          rw [if_neg (h a ha b hb t ht), zero_sub]
        rw [hv, sum_const, nsmul_eq_mul, mul_neg, neg_sq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hh : (T.card * A.card) * (T.card * A.card)^2 ≤
      (T.card * A.card) * p^3 := by
    have hi := lower.trans (secondMoment A T)
    rw [mul_comm ((p : ℤ)^3), ← mul_assoc] at hi
    exact_mod_cast hi
  rcases Nat.eq_zero_or_pos (T.card * A.card) with hz | hpos
  · simp [hz]
  exact Nat.le_of_mul_le_mul_left hh hpos

/- 证明原题的模距离规则等价于差属于 d 次单位根子群。 -/
private lemma generator {c d : ℕ} (he : p - 1 = c*d) :
    ∃ g : ZMod p, IsPrimitiveRoot (g ^ c) d := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at hg
  have hprim : IsPrimitiveRoot (g : ZMod p) (p-1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hg]
    exact IsPrimitiveRoot.orderOf g
  exact ⟨g, IsPrimitiveRoot.pow (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hprim he⟩

private lemma adj_iff {c d : ℕ} (he : p - 1 = c*d) (hd : 0 < d) (hev : Even d)
    (i j : ZMod p) (hij : i ≠ j) :
    (residueGraph p c).Adj i j ↔ (i-j)^d = 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have crit (x : ZMod p) (hx : x ≠ 0) : (∃ y : ZMod p, y^c = x) ↔ x^d = 1 := by
    constructor
    · rintro ⟨y,rfl⟩
      have hy : y ≠ 0 := fun h => hx (by
        have hc : c ≠ 0 := by
          intro hz
          have := (Fact.out : p.Prime).one_lt
          rw [hz, zero_mul] at he
          omega
        rw [h, zero_pow hc])
      rw [← pow_mul, ← he, ZMod.pow_card_sub_one_eq_one hy]
    · intro hx'
      obtain ⟨g,hg⟩ := generator he
      obtain ⟨l,_,hl⟩ := hg.eq_pow_of_pow_eq_one hx'
      exact ⟨g^l, by rw [← pow_mul, mul_comm, pow_mul, hl]⟩
  change (i ≠ j ∧ ∃ x : ZMod p, x^c = (↑(min (i-j).val (j-i).val) : ZMod p)) ↔ _
  rw [and_iff_right hij]
  rcases le_total (i-j).val (j-i).val with h | h
  · rw [min_eq_left h, ZMod.natCast_zmod_val, crit _ (sub_ne_zero.mpr hij)]
  · rw [min_eq_right h, ZMod.natCast_zmod_val, crit _ (sub_ne_zero.mpr hij.symm),
      ← neg_sub i j, hev.neg_pow]

private lemma freeComplement {c d k : ℕ} (he : p - 1 = c*d) (hd : 0 < d) (hev : Even d)
    (hk : p^3 < (d*k)^2) : (residueGraph p c)ᶜ.CliqueFree k := by
  intro A hA
  let T := nthRootsFinset d (1 : ZMod p)
  obtain ⟨g,hg⟩ := generator he
  have hc : T.card = d := hg.card_nthRootsFinset
  apply hk.not_ge
  rw [← hc, ← hA.card_eq]
  apply avoidBound
  intro a ha b hb t ht hmem
  have hat : (a*t)^d = 1 := by
    rw [mul_pow, (mem_nthRootsFinset hd 1).mp ha, (mem_nthRootsFinset hd 1).mp ht, one_mul]
  have hne : a*t+b ≠ b := by
    intro eq
    have hz := add_right_cancel (eq.trans (zero_add b).symm)
    rw [hz, zero_pow hd.ne'] at hat
    exact zero_ne_one hat
  have hn := ((SimpleGraph.compl_adj _ _ _).mp (hA.isClique hmem hb hne)).2
  exact hn ((adj_iff he hd hev _ _ hne).mpr (by rwa [add_sub_cancel_right]))

private lemma family (p c d m k : ℕ) (hp : p.Prime) (hc : 2 ≤ c)
    (he : p - 1 = c*d) (hev : Even d) (hm : d < m*(m-1))
    (hk : (c = 2 ∧ d < k*(k-1)) ∨ p^3 < (d*k)^2) :
    witnesses p c m k := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 := hp.one_lt
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, mul_zero] at he
    omega
  have h2 : 2*d < p := by
    have := Nat.mul_le_mul_right d hc
    omega
  let G := residueGraph p c
  have red : G.CliqueFree m := by
    apply freeOfColour hd h2 G 1 _ hm
    intro b a h
    exact (adj_iff he hd hev b a h.ne).mp h
  have blue : Gᶜ.CliqueFree k := by
    rcases hk with ⟨rfl, hk⟩ | hk
    · apply freeOfColour hd h2 Gᶜ (-1) _ hk
      intro b a h
      obtain ⟨hne,hn⟩ := (SimpleGraph.compl_adj G b a).mp h
      have hpow : ((b-a)^d)^2 = 1 := by
        rw [← pow_mul, mul_comm d, ← he, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hne)]
      exact (sq_eq_one_iff.mp hpow).resolve_left (fun hy => hn ((adj_iff he hd hev b a hne).mpr hy))
    · exact freeComplement he hd hev hk
  refine ⟨red, blue, ?_⟩
  intro r hr
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (ZMod p) := by
    rwa [Fintype.card_fin, ZMod.card]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e := SimpleGraph.Embedding.comap f G
  exact ⟨G.comap f, red.comap e.isContained,
    blue.comap (SimpleGraph.Embedding.complEquiv e).isContained⟩

end
end OMA.S_mo_265544_c2

open OMA.S_mo_265544_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_265544_c2.main := by
  refine ⟨family, family 17 2 8 4 4 (by decide) (by decide) (by decide)
    (by exact ⟨4, rfl⟩) (by decide) (.inl ⟨rfl, by decide⟩), ?_⟩
  intro B
  obtain ⟨p, hp, hB, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (B+100) (by decide)
  change p % 4 = 1 at hmod
  let d := p / 2
  have he : p - 1 = 2 * d := by unfold d; omega
  have hev : Even d := ⟨p / 4, by unfold d; omega⟩
  let m := d.sqrt + 2
  have hm : d < m * (m-1) := by
    have h := Nat.lt_succ_sqrt d
    change d < (d.sqrt+1)*(d.sqrt+1) at h
    unfold m
    rw [show d.sqrt+2-1 = d.sqrt+1 by omega]
    exact h.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hsq : m^2 ≤ p := by
    have hl : 6 ≤ d.sqrt := Nat.le_sqrt.mpr (by omega)
    have h1 : 2*d+1 = p := by omega
    unfold m
    nlinarith [Nat.sqrt_le' d, Nat.mul_le_mul_right d.sqrt hl]
  exact ⟨p, m, by omega, hp, hmod, hsq, family p 2 d m m hp le_rfl he hev hm (.inl ⟨rfl, hm⟩)⟩
