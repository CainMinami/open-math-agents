import OMAStatements.S_mo_66226_c2

namespace OMA66226

open OMA.S_mo_66226_c2
open scoped BigOperators

private lemma isC1_of_isStronglyC1 {F : Type} [Field F] (h : IsStronglyC1 F) : IsC1 F := by
  intro n d P hhom hd hdn
  by_cases hP : P = 0
  · subst hP
    refine ⟨fun _ => 1, ?_, by simp⟩
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    exact one_ne_zero h0
  · have htd : P.totalDegree = d := by
      have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
      obtain ⟨s, hs⟩ := hne
      have hds : ∑ i ∈ s.support, s i = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (MvPolynomial.mem_support_iff.mp hs)
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun t ht => ?_
        have hdt : ∑ i ∈ t.support, t i = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (MvPolynomial.mem_support_iff.mp ht)
        exact le_of_eq hdt
      · rw [← hds]
        exact Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
    have hconst : P.constantCoeff = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      by_contra hc
      have hmem : (0 : Fin n →₀ ℕ) ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
      have h0 : (0 : ℕ) = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom hc
      omega
    exact h n P hconst (by omega)

private lemma isStronglyC1_of_fintype (F : Type) [Field F] [Fintype F] : IsStronglyC1 F := by
  classical
  intro n P hconst hdeg
  have hlt : P.totalDegree < Fintype.card (Fin n) := by simpa using hdeg
  have hchar_pos : 0 < ringChar F := by
    have hnz : ringChar F ≠ 0 := fun h0 => by
      haveI : CharP F 0 := h0 ▸ ringChar.charP F
      haveI : CharZero F := CharP.charP_to_charZero F
      exact not_finite F
    exact Nat.pos_of_ne_zero hnz
  haveI : NeZero (ringChar F) := ⟨hchar_pos.ne'⟩
  have hdvd : ringChar F ∣ Fintype.card {x : Fin n → F // MvPolynomial.eval x P = 0} :=
    char_dvd_card_solutions (ringChar F) hlt
  have hzero_mem : MvPolynomial.eval (0 : Fin n → F) P = 0 := by
    have h0 := DFunLike.congr_fun MvPolynomial.eval_zero P
    exact h0.trans hconst
  have hpos : 0 < Fintype.card {x : Fin n → F // MvPolynomial.eval x P = 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzero_mem⟩⟩
  have hchar_ge : 2 ≤ ringChar F := by
    exact (CharP.char_is_prime_of_pos F (ringChar F)).out.two_le
  have hge2 : 2 ≤ Fintype.card {x : Fin n → F // MvPolynomial.eval x P = 0} :=
    le_trans hchar_ge (Nat.le_of_dvd hpos hdvd)
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (⟨0, hzero_mem⟩ : {x : Fin n → F // MvPolynomial.eval x P = 0})
  exact ⟨x, fun h0 => hne (Subtype.ext h0), hx⟩

private lemma exists_eval_ne_zero_of_infinite {F : Type} [Field F] [Infinite F] :
    ∀ (n : ℕ) (Q : MvPolynomial (Fin n) F), Q ≠ 0 → ∃ c : Fin n → F, MvPolynomial.eval c Q ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q hQ
    refine ⟨fun i => i.elim0, ?_⟩
    intro hev
    apply hQ
    have hcoeff : Q.constantCoeff = 0 := by
      have : MvPolynomial.eval (fun i : Fin 0 => i.elim0) Q = Q.constantCoeff := by
        rw [show (fun i : Fin 0 => i.elim0) = (0 : Fin 0 → F) from funext fun i => i.elim0]
        exact DFunLike.congr_fun MvPolynomial.eval_zero Q
      rwa [this] at hev
    ext m
    have hm : m = 0 := Finsupp.ext fun i => i.elim0
    subst hm
    simpa [MvPolynomial.constantCoeff_eq] using hcoeff
  | succ k ih =>
    intro Q hQ
    let e := MvPolynomial.finSuccEquiv F k
    let p : Polynomial (MvPolynomial (Fin k) F) := e Q
    have hp : p ≠ 0 := fun h => hQ (e.injective (by simpa [p] using h))
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    obtain ⟨c', hc'⟩ := ih p.leadingCoeff hlc
    let g : Polynomial F := p.map (MvPolynomial.eval c')
    have hg_ne : g ≠ 0 := by
      intro h0
      have hcoef := congrArg (fun q : Polynomial F => q.coeff p.natDegree) h0
      simp only [g, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcoef
      exact hc' hcoef
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset g.roots.toFinset
    have hgt : g.eval t ≠ 0 := by
      intro hev
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr hev))
    refine ⟨Fin.cons t c', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons t c') Q = g.eval t := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' c' t Q
      simpa [g, p, e] using h1
    rwa [heval]

private lemma isStronglyC1_of_isAlgClosed (F : Type) [Field F] [IsAlgClosed F] :
    IsStronglyC1 F := by
  intro n P hconst hdeg
  by_cases hP : P = 0
  · subst hP
    have hn : 0 < n := by omega
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hn⟩), by simp⟩
  · have htd_pos : 0 < P.totalDegree := by
      by_contra h0
      have htd0 : P.totalDegree = 0 := by omega
      apply hP; ext m
      by_cases hm : m = 0
      · subst hm; simpa [MvPolynomial.constantCoeff_eq] using hconst
      · by_contra hc
        have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
        have hle : (m.sum fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hmem
        have hpos : 0 < m.sum fun _ e => e := by
          obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
            by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
          have hmem_i : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_i)
        omega
    have hn2 : 2 ≤ n := by omega
    obtain ⟨m₀, hm₀, hm₀_ne⟩ : ∃ m ∈ P.support, m ≠ 0 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
      refine ⟨m, hm, ?_⟩
      rintro rfl
      have hc : P.coeff 0 = 0 := by simpa [MvPolynomial.constantCoeff_eq] using hconst
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    obtain ⟨i, hi⟩ : ∃ i : Fin n, m₀ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm₀_ne (Finsupp.ext hall)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    -- Swap variable i to position 0
    let σ : Fin n ≃ Fin n := Equiv.swap i ⟨0, by omega⟩
    let Q : MvPolynomial (Fin n) F := MvPolynomial.rename σ P
    have hQ_ne : Q ≠ 0 := fun h0 => hP (MvPolynomial.rename_injective σ σ.injective (by simpa [Q] using h0))
    let k := n - 1
    have hnk : n = k + 1 := by omega
    let castE : Fin n ≃ Fin (k + 1) := finCongr hnk
    let R : MvPolynomial (Fin (k + 1)) F := MvPolynomial.rename castE Q
    let e := MvPolynomial.finSuccEquiv F k
    let p : Polynomial (MvPolynomial (Fin k) F) := e R
    have hp_deg : 0 < p.natDegree := by
      have hm_supp : (Finsupp.mapDomain (castE ∘ σ) m₀) ∈ R.support := by
        rw [show R = MvPolynomial.rename (castE ∘ σ) P by
          simp [R, Q, MvPolynomial.rename_rename]]
        rw [MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_rename_mapDomain _ (castE.injective.comp σ.injective)]
        exact MvPolynomial.mem_support_iff.mp hm₀
      have h0_pos : 0 < (Finsupp.mapDomain (castE ∘ σ) m₀) 0 := by
        have hcomp : (castE ∘ σ) i = 0 := by
          simp [σ, castE]
        rw [← hcomp, Finsupp.mapDomain_apply (castE.injective.comp σ.injective)]
        exact Nat.pos_of_ne_zero hi
      have hcoeff_ne : (p.coeff ((Finsupp.mapDomain (castE ∘ σ) m₀) 0)) ≠ 0 := by
        intro hc
        let m' : Fin k →₀ ℕ := (Finsupp.mapDomain (castE ∘ σ) m₀).comapDomain Fin.succ
          (Fin.succ_injective k).injOn
        have hcoeff_eq := MvPolynomial.finSuccEquiv_coeff_coeff m' R ((Finsupp.mapDomain (castE ∘ σ) m₀) 0)
        have heq_m : Finsupp.cons ((Finsupp.mapDomain (castE ∘ σ) m₀) 0) m' =
            Finsupp.mapDomain (castE ∘ σ) m₀ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ y => simp [m', Finsupp.comapDomain_apply]
        rw [heq_m] at hcoeff_eq
        have : MvPolynomial.coeff (Finsupp.mapDomain (castE ∘ σ) m₀) R = 0 := by
          simpa [p, e, hc] using hcoeff_eq.symm
        exact (MvPolynomial.mem_support_iff.mp hm_supp) this
      have hle : (Finsupp.mapDomain (castE ∘ σ) m₀) 0 ≤ p.natDegree :=
        Polynomial.le_natDegree_of_ne_zero hcoeff_ne
      omega
    -- Pick j' in Fin k (corresponding to j ≠ i)
    have hj_ne0 : castE (σ j) ≠ 0 := by
      intro h0
      have : σ j = ⟨0, by omega⟩ := castE.injective (by simpa [castE] using h0)
      have : j = i := σ.injective (by simpa [σ] using this)
      exact hj this
    obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hj_ne0
    let target : MvPolynomial (Fin k) F := p.leadingCoeff * MvPolynomial.X j'
    have hlc_ne : p.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hp_deg)
    have htarget_ne : target ≠ 0 := mul_ne_zero hlc_ne (MvPolynomial.X_ne_zero j')
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_infinite k target htarget_ne
    have hlc_c' : MvPolynomial.eval c' p.leadingCoeff ≠ 0 := fun h0 => by
      simp [target, h0] at hc'
    have hxj'_ne : c' j' ≠ 0 := fun h0 => by
      simp [target, h0] at hc'
    let g : Polynomial F := p.map (MvPolynomial.eval c')
    have hg_deg : g.natDegree = p.natDegree := by
      refine le_antisymm Polynomial.natDegree_map_le ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [g, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hlc_c'
    have hg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hg_deg; omega)]
      exact_mod_cast (show 0 < g.natDegree by omega)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g (ne_of_gt (by simpa using hg_pos))
    let y : Fin (k + 1) → F := Fin.cons t c'
    let x : Fin n → F := y ∘ castE ∘ σ
    refine ⟨x, ?_, ?_⟩
    · intro hx0
      have : x j = 0 := congrFun hx0 j
      simp only [x, Function.comp_apply, ← hj', y, Fin.cons_succ] at this
      exact hxj'_ne this
    · have hev : MvPolynomial.eval x P = MvPolynomial.eval y R := by
        simp [R, Q, MvPolynomial.rename_rename, MvPolynomial.eval_rename, x]
      rw [hev]
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' c' t R
      simpa [y, g, p, e, Polynomial.IsRoot] using h1.trans ht

private lemma eval_hom_smul {F : Type} [Field F] {n d : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.IsHomogeneous d) (t : F) (v : Fin n → F) :
    MvPolynomial.eval (t • v) P = t ^ d * MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_all : ∑ i : Fin n, m i = d := by
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => not_not.mp (mt Finsupp.mem_support_iff.mpr hi)).symm
  rw [hsum_all]
  ring

private lemma eval_hom1_add {F : Type} [Field F] {n : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.IsHomogeneous 1) (u v : Fin n → F) :
    MvPolynomial.eval (u + v) P = MvPolynomial.eval u P + MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.sum (fun _ e => e) = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, m = Finsupp.single i 1 := by
    obtain ⟨i, hi⟩ : ∃ i ∈ m.support, m i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : m.sum (fun _ e => e) = 0 := Finset.sum_eq_zero fun x hx => hall x hx
      omega
    have hmi : m i = 1 := by
      have hle : m i ≤ m.sum (fun _ e => e) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi.1
      have hpos : 0 < m i := Nat.pos_of_ne_zero hi.2
      omega
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hmi]
    · simp only [Finsupp.single_eq_of_ne hji]
      by_contra hj
      have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
      have hsum_ge : m i + m j ≤ m.sum (fun _ e => e) := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi.1
          · exact Finset.mem_singleton.mp hx' ▸ hj_mem
        have := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
        rwa [Finset.sum_pair (Ne.symm hji)] at this
      have := Nat.pos_of_ne_zero hj
      rw [Finsupp.sum] at hsum_ge hd
      omega
  have hprod : ∀ x : Fin n → F, ∏ r : Fin n, x r ^ (Finsupp.single i 1) r = x i := fun x => by
    rw [Fintype.prod_eq_single i (fun r hr => by simp [Finsupp.single_eq_of_ne hr])]
    simp
  rw [hprod (u + v), hprod u, hprod v, Pi.add_apply, mul_add]

private lemma eval_hom2_add_smul {F : Type} [Field F] {n : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.IsHomogeneous 2) (v w : Fin n → F) :
    ∃ B : F, ∀ c : F, MvPolynomial.eval (c • v + w) P =
      c ^ 2 * MvPolynomial.eval v P + c * B + MvPolynomial.eval w P := by
  let B : F := MvPolynomial.eval (v + w) P - MvPolynomial.eval v P - MvPolynomial.eval w P
  refine ⟨B, fun c => ?_⟩
  -- Term-by-term verification for degree-2 monomials
  have hterm : ∀ m ∈ P.support,
      P.coeff m * (m.prod fun i e => (c * v i + w i) ^ e) =
      c ^ 2 * (P.coeff m * (m.prod fun i e => v i ^ e)) +
      c * (P.coeff m * (m.prod fun i e => (v i + w i) ^ e) -
           P.coeff m * (m.prod fun i e => v i ^ e) -
           P.coeff m * (m.prod fun i e => w i ^ e)) +
      P.coeff m * (m.prod fun i e => w i ^ e) := by
    intro m hm
    have hd : m.sum (fun _ e => e) = 2 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
    by_cases hex2 : ∃ i : Fin n, m = Finsupp.single i 2
    · obtain ⟨i, rfl⟩ := hex2
      simp only [Finsupp.prod_single_index, pow_zero]
      ring
    · -- Two distinct variables i ≠ j with m i = 1, m j = 1
      obtain ⟨i, hi_mem, hi_ne⟩ : ∃ i ∈ m.support, m i ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : m.sum (fun _ e => e) = 0 := Finset.sum_eq_zero fun x hx => hall x hx
        omega
      have hmi1 : m i = 1 := by
        have hle : m i ≤ 2 := hd ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
        have hpos : 0 < m i := Nat.pos_of_ne_zero hi_ne
        have hne2 : m i ≠ 2 := by
          intro h2; apply hex2; refine ⟨i, Finsupp.ext fun k => ?_⟩
          by_cases hki : k = i
          · subst hki; simp [h2]
          · simp only [Finsupp.single_eq_of_ne hki]
            by_contra hk
            have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
            have hsub : ({i, k} : Finset (Fin n)) ⊆ m.support := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hi_mem
              · exact Finset.mem_singleton.mp hx' ▸ hk_mem
            have := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
            rw [Finset.sum_pair (Ne.symm hki)] at this
            have := Nat.pos_of_ne_zero hk; rw [Finsupp.sum] at hd; omega
        omega
      obtain ⟨j, hj_mem, hji⟩ : ∃ j ∈ m.support, j ≠ i := by
        by_contra hall; push Not at hall
        have hsum1 : m.sum (fun _ e => e) = m i := by
          rw [Finsupp.sum]
          exact Finset.sum_eq_single i (fun k hk hki => absurd (hall k hk) hki) (fun h => absurd hi_mem h)
        omega
      have hmj_pos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem)
      have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi_mem
        · exact Finset.mem_singleton.mp hx' ▸ hj_mem
      have hpair_le : m i + m j ≤ m.sum (fun _ e => e) := by
        have := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
        rwa [Finset.sum_pair (Ne.symm hji)] at this
      have hmj1 : m j = 1 := by omega
      have hmeq : m = Finsupp.single i 1 + Finsupp.single j 1 := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [hmi1, Finsupp.single_eq_of_ne (Ne.symm hji)]
        · by_cases hkj : k = j
          · subst hkj; simp [hmj1, Finsupp.single_eq_of_ne hji]
          · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj, add_zero]
            by_contra hk
            have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
            have hsub3 : ({i, j, k} : Finset (Fin n)) ⊆ m.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hi_mem
              · rcases Finset.mem_insert.mp hx' with rfl | hx''
                · exact hj_mem
                · exact Finset.mem_singleton.mp hx'' ▸ hk_mem
            have h3 := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub3
            rw [Finset.sum_insert (by simp [Ne.symm hji, Ne.symm hki]), Finset.sum_pair (Ne.symm hkj)] at h3
            have := Nat.pos_of_ne_zero hk; rw [Finsupp.sum] at hd; omega
      have hprod_f : ∀ f : Fin n → F, (m.prod fun x e => f x ^ e) = f i * f j := by
        intro f
        rw [hmeq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      rw [hprod_f (fun x => c * v x + w x), hprod_f v, hprod_f (fun x => v x + w x), hprod_f w]
      ring
  have hsum := Finset.sum_congr rfl hterm
  simpa [B, MvPolynomial.eval_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum

private lemma stronglyC1Deg2_of_isC1 {F : Type} [Field F] (hC1 : IsC1 F) : StronglyC1Deg2 F := by
  classical
  intro n P hconst hle2 hdeg
  by_cases hfin : Finite F
  · cases nonempty_fintype F
    exact isStronglyC1_of_fintype F n P hconst hdeg
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    by_cases hP : P = 0
    · subst hP
      have hn : 0 < n := by omega
      exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hn⟩), by simp⟩
    · have hdecomp : P = MvPolynomial.homogeneousComponent 1 P + MvPolynomial.homogeneousComponent 2 P := by
        ext m
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_homogeneousComponent,
          MvPolynomial.coeff_homogeneousComponent]
        by_cases h0 : m.degree = 0
        · have hm0 : m = 0 := by
            ext i; by_contra hi
            have hle : m i ≤ m.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
            have := Nat.pos_of_ne_zero hi; omega
          subst hm0
          have h0_deg : (0 : Fin n →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
          simp only [h0_deg, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, if_false, add_zero]
          simpa [MvPolynomial.constantCoeff_eq] using hconst
        · by_cases h1 : m.degree = 1
          · simp [h1]
          · by_cases h2 : m.degree = 2
            · simp [h2]
            · simp only [h1, h2, if_false, add_zero]
              by_contra hc
              have hle : m.degree ≤ P.totalDegree := Finset.le_sup (MvPolynomial.mem_support_iff.mpr hc)
              omega
      let P₁ := MvPolynomial.homogeneousComponent 1 P
      let P₂ := MvPolynomial.homogeneousComponent 2 P
      have hP₁_hom : P₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 P
      have hP₂_hom : P₂.IsHomogeneous 2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 P
      by_cases hP₁ : P₁ = 0
      · have hP_eq : P = P₂ := by change P = P₂ at *; rw [hdecomp]; exact (by rw [show MvPolynomial.homogeneousComponent 1 P = 0 from hP₁, zero_add])
        have hP₂_ne : P₂ ≠ 0 := fun h0 => hP (hP_eq.trans h0)
        have htd2 : 2 ≤ P.totalDegree := by
          obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₂_ne
          have hdm : m.sum (fun _ e => e) = 2 := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using hP₂_hom (MvPolynomial.mem_support_iff.mp hm)
          rw [hP_eq, ← hdm]
          exact Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hm
        rw [hP_eq]; exact hC1 n 2 P₂ hP₂_hom (by norm_num) (by omega)
      · have htd_pos : 0 < P.totalDegree := by
          obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₁
          have hdm : m.sum (fun _ e => e) = 1 := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using hP₁_hom (MvPolynomial.mem_support_iff.mp hm)
          have hmc : P.coeff m ≠ 0 := by
            have := MvPolynomial.mem_support_iff.mp hm
            have hdeg1 : m.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact hP₁_hom (MvPolynomial.mem_support_iff.mp hm)
            simpa [P₁, MvPolynomial.coeff_homogeneousComponent, hdeg1] using this
          have h1 : 1 ≤ P.totalDegree := by
            rw [← hdm]
            exact Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) (MvPolynomial.mem_support_iff.mpr hmc)
          omega
        have hn2 : 2 ≤ n := by omega
        -- Find a standard basis vector v with eval v P₁ ≠ 0
        obtain ⟨m₁, hm₁⟩ := MvPolynomial.support_nonempty.mpr hP₁
        have hdm₁ : m₁.sum (fun _ e => e) = 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hP₁_hom (MvPolynomial.mem_support_iff.mp hm₁)
        obtain ⟨i, hi_mem, hi_ne⟩ : ∃ i ∈ m₁.support, m₁ i ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : m₁.sum (fun _ e => e) = 0 := Finset.sum_eq_zero fun x hx => hall x hx
          omega
        have hmi1 : m₁ i = 1 := by
          have hle : m₁ i ≤ 1 := hdm₁ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
          have := Nat.pos_of_ne_zero hi_ne; omega
        have hm₁_eq : m₁ = Finsupp.single i 1 := by
          ext k; by_cases hki : k = i
          · subst hki; simp [hmi1]
          · simp only [Finsupp.single_eq_of_ne hki]
            by_contra hk
            have hsub : ({i, k} : Finset (Fin n)) ⊆ m₁.support := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hi_mem
              · exact Finset.mem_singleton.mp hx' ▸ (Finsupp.mem_support_iff.mpr hk)
            have := Finset.sum_le_sum_of_subset (f := fun x => m₁ x) hsub
            rw [Finset.sum_pair (Ne.symm hki)] at this
            have := Nat.pos_of_ne_zero hk; rw [Finsupp.sum] at hdm₁; omega
        let eVec (k : Fin n) : Fin n → F := fun r => if r = k then 1 else 0
        have heval_P₁_e : ∀ k : Fin n, MvPolynomial.eval (eVec k) P₁ = P₁.coeff (Finsupp.single k 1) := by
          intro k
          rw [MvPolynomial.eval_eq']
          have : ∀ m ∈ P₁.support, P₁.coeff m * (∏ r : Fin n, (eVec k r) ^ m r) =
              if m = Finsupp.single k 1 then P₁.coeff (Finsupp.single k 1) else 0 := by
            intro m hm
            have hd : m.sum (fun _ e => e) = 1 := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hP₁_hom (MvPolynomial.mem_support_iff.mp hm)
            obtain ⟨r₀, hr₀_m, hr₀_ne⟩ : ∃ r ∈ m.support, m r ≠ 0 := by
              by_contra hall; push Not at hall
              have h0 : m.sum (fun _ e => e) = 0 := Finset.sum_eq_zero fun x hx => hall x hx
              omega
            have hmr₀ : m r₀ = 1 := by
              have hle : m r₀ ≤ 1 := hd ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr₀_m
              have := Nat.pos_of_ne_zero hr₀_ne; omega
            have hm_s : m = Finsupp.single r₀ 1 := by
              ext r; by_cases hrr : r = r₀
              · subst hrr; simp [hmr₀]
              · simp only [Finsupp.single_eq_of_ne hrr]
                by_contra hr
                have hsub : ({r₀, r} : Finset (Fin n)) ⊆ m.support := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hr₀_m
                  · exact Finset.mem_singleton.mp hx' ▸ (Finsupp.mem_support_iff.mpr hr)
                have := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
                rw [Finset.sum_pair (Ne.symm hrr)] at this
                have := Nat.pos_of_ne_zero hr; rw [Finsupp.sum] at hd; omega
            subst hm_s
            have hprod : ∏ r : Fin n, eVec k r ^ (Finsupp.single r₀ 1) r = eVec k r₀ := by
              rw [Fintype.prod_eq_single r₀ (fun r hr => by simp [Finsupp.single_eq_of_ne hr])]
              simp
            rw [hprod]
            by_cases hrk : r₀ = k
            · subst hrk; simp [eVec]
            · simp [eVec, hrk, show Finsupp.single r₀ (1 : ℕ) ≠ Finsupp.single k 1 from
                fun h => by have := DFunLike.congr_fun h r₀; simp [Finsupp.single_eq_of_ne hrk] at this]
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          by_cases hm : Finsupp.single k 1 ∈ P₁.support
          · rw [if_pos hm]
          · rw [if_neg hm]; exact (not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)).symm
        let v : Fin n → F := eVec i
        have hv₁ : MvPolynomial.eval v P₁ ≠ 0 := by
          rw [heval_P₁_e i, ← hm₁_eq]; exact MvPolynomial.mem_support_iff.mp hm₁
        -- Helper: if eval u P₁ ≠ 0 and eval u P₂ ≠ 0 then scale u to get a nonzero zero of P
        have hsolve : ∀ u : Fin n → F, MvPolynomial.eval u P₁ ≠ 0 → MvPolynomial.eval u P₂ ≠ 0 →
            ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0 := by
          intro u hu₁ hu₂
          let t : F := -MvPolynomial.eval u P₁ / MvPolynomial.eval u P₂
          have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu₁) hu₂
          refine ⟨t • u, ?_, ?_⟩
          · intro h0
            have hu0 : u = 0 := by
              funext r; have := congrFun h0 r
              simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
              exact (mul_eq_zero.mp this).resolve_left ht
            exact hu₁ (by
              rw [hu0, DFunLike.congr_fun MvPolynomial.eval_zero P₁, MvPolynomial.constantCoeff_eq]
              simp [P₁, MvPolynomial.coeff_homogeneousComponent])
          · rw [hdecomp, map_add, eval_hom_smul hP₁_hom, eval_hom_smul hP₂_hom]
            simp only [pow_one, t]
            field_simp [hu₂]; ring
        by_cases hv₂ : MvPolynomial.eval v P₂ = 0
        · -- Construct nonzero w in ker(eval · P₁)
          obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
            by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
            · exact ⟨⟨0, by omega⟩, h0⟩
          let ai := MvPolynomial.eval (eVec i) P₁
          let aj := MvPolynomial.eval (eVec j) P₁
          let w : Fin n → F := aj • eVec i - ai • eVec j
          have hw_ne : w ≠ 0 := by
            intro h0
            have hval := congrFun h0 j
            simp [w, eVec, hj] at hval
            exact hv₁ hval
          have hw₁ : MvPolynomial.eval w P₁ = 0 := by
            rw [show w = aj • eVec i + (-ai) • eVec j by ext r; simp [w, sub_eq_add_neg]]
            rw [eval_hom1_add hP₁_hom, eval_hom_smul hP₁_hom, eval_hom_smul hP₁_hom]
            simp only [pow_one, ai, aj]; ring
          by_cases hw₂ : MvPolynomial.eval w P₂ = 0
          · exact ⟨w, hw_ne, by rw [hdecomp, map_add, hw₁, hw₂, add_zero]⟩
          · obtain ⟨B, hB⟩ := eval_hom2_add_smul hP₂_hom v w
            -- Since F is infinite, pick two distinct nonzero scalars c₁, c₂
            obtain ⟨c₁, hc₁⟩ := Infinite.exists_notMem_finset ({0} : Finset F)
            have hc₁_ne : c₁ ≠ 0 := by simpa using hc₁
            obtain ⟨c₂, hc₂⟩ := Infinite.exists_notMem_finset ({0, c₁} : Finset F)
            have hc₂_ne : c₂ ≠ 0 := by intro h; exact hc₂ (by simp [h])
            have hc_ne : c₁ ≠ c₂ := by intro h; exact hc₂ (by simp [h])
            by_cases h1 : MvPolynomial.eval (c₁ • v + w) P₂ = 0
            · by_cases h2 : MvPolynomial.eval (c₂ • v + w) P₂ = 0
              · exfalso
                rw [hB c₁, hv₂, mul_zero, zero_add] at h1
                rw [hB c₂, hv₂, mul_zero, zero_add] at h2
                have hsub : (c₁ - c₂) * B = 0 := by linear_combination h1 - h2
                have hB0 : B = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne)
                exact hw₂ (by simpa [hB0] using h1)
              · exact hsolve (c₂ • v + w)
                  (by rw [eval_hom1_add hP₁_hom, eval_hom_smul hP₁_hom, hw₁]; simp [pow_one, hc₂_ne, hv₁]) h2
            · exact hsolve (c₁ • v + w)
                (by rw [eval_hom1_add hP₁_hom, eval_hom_smul hP₁_hom, hw₁]; simp [pow_one, hc₁_ne, hv₁]) h1
        · exact hsolve v hv₁ hv₂

end OMA66226

theorem OMA.solution : type_of% @OMA.S_mo_66226_c2.main := by
  open OMA.S_mo_66226_c2 OMA66226 in
  refine ⟨?_, fun _ _ h => isC1_of_isStronglyC1 h,
    fun F _ _ => ⟨isStronglyC1_of_fintype F, isC1_of_isStronglyC1 (isStronglyC1_of_fintype F)⟩,
    fun F _ _ => ⟨isStronglyC1_of_isAlgClosed F, isC1_of_isStronglyC1 (isStronglyC1_of_isAlgClosed F)⟩,
    fun _ _ h => stronglyC1Deg2_of_isC1 h⟩
  decide
