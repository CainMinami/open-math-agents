import OMAStatements.S_mo_383355_c2

open OMA.S_mo_383355_c2

namespace MacChange
noncomputable section

private theorem goodVar (p : R) (h : MvPolynomial.eval (fun _ => 0) p = 0) :
    regular (algebraMap R K p) := by
  intro i hi he
  have e : 1 - p ^ i = 0 := by
    apply IsFractionRing.injective R K
    simpa only [map_sub, map_one, map_pow, map_zero] using he
  have bad := congrArg (MvPolynomial.eval (fun _ => 0)) e
  simp only [map_sub, map_one, map_pow, map_zero, h, zero_pow hi.ne', sub_zero, one_ne_zero] at bad

private theorem hq : regular q := by
  apply goodVar
  simp

private theorem ht : regular t := by
  apply goodVar
  simp

private theorem prodNZ {a : K} (ha : regular a) {n : ℕ} (ρ : Nat.Partition n) :
    (ρ.parts.map (fun i => 1-a^i)).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i, hi, e⟩ := Multiset.mem_map.mp h
  exact ha i (ρ.parts_pos hi) e

private theorem nz {g : ℕ → K} (hg : ∀ i, 0 < i → g i ≠ 0) (n : ℕ) (ρ : Nat.Partition n) :
    multiplicative g n ρ ≠ 0 := by
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero j))
      (by exact_mod_cast Nat.factorial_ne_zero _)
  · apply Multiset.prod_ne_zero
    intro h
    obtain ⟨i, hi, e⟩ := Multiset.mem_map.mp h
    exact hg i (ρ.parts_pos hi) e

private theorem applyForm {n} (w f g : Symm n) :
    form w f g = ∑ ρ, w ρ * f ρ * g ρ := rfl

private theorem natural (n : ℕ) (F : LinearMap.BilinForm K (Symm n)) :
    (∀ f g, F (dilate t f) g = form (z n) (dilate q f) g) ↔
      F = form (mac q t n) := by
  have law (f g : Symm n) :
      form (mac q t n) (dilate t f) g = form (z n) (dilate q f) g := by
    rw [applyForm, applyForm]
    apply Finset.sum_congr rfl
    intro ρ _
    simp only [mac, multiplicative, dilate, Multiset.prod_map_div]
    have hn := prodNZ ht ρ
    field_simp
  refine ⟨fun h => ?_, fun h => h.symm ▸ law⟩
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  let f : Symm n := fun ρ => u ρ / (ρ.parts.map (fun i => 1-t^i)).prod
  have he : dilate t f = u := by
    funext ρ
    exact mul_div_cancel₀ _ (prodNZ ht ρ)
  rw [← he, h, law]

private theorem diag {a : K} (ha : regular a) : mac a a = z := by
  funext n ρ
  simp only [mac, multiplicative, Multiset.prod_map_div, div_self (prodNZ ha ρ), mul_one]

private def swapXY : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv ℚ (Equiv.swap false true)).toRingEquiv

private theorem swapQ : swapXY q = -q := by
  unfold swapXY q
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

private theorem swapT : swapXY t = t - 2*q := by
  unfold swapXY t q
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rw [show (2 : R) = 1+1 by norm_num]
  simp
  ring

private def changeVar (n : ℕ) : K ≃+* K :=
  if Even n then swapXY else RingEquiv.refl K

private theorem changeWeight (n) (ρ : Nat.Partition n) :
    changeVar n (mac q t n ρ) = alternate q t n ρ := by
  unfold changeVar alternate
  split
  · simp [mac, multiplicative, z, map_multiset_prod, Multiset.map_map,
      swapQ, swapT]
  · rfl

private theorem altNZ (n) (ρ : Nat.Partition n) : alternate q t n ρ ≠ 0 := by
  rw [← changeWeight, map_ne_zero_iff _ (changeVar n).injective]
  exact nz (fun i hi => div_ne_zero (hq i hi) (ht i hi)) n ρ

private theorem undo (σ : ℕ → K ≃+* K) (P : Family) :
    reparam (fun n => (σ n).symm) (reparam σ P) = P := by
  funext n i ρ
  exact (σ n).symm_apply_apply _

private theorem reparamBij (σ : ℕ → K ≃+* K) : Function.Bijective (reparam σ) := by
  refine ⟨(show Function.LeftInverse (reparam (fun n => (σ n).symm))
    (reparam σ) from undo σ).injective, ?_⟩
  intro P
  refine ⟨reparam (fun n => (σ n).symm) P, ?_⟩
  funext n i ρ
  exact (σ n).apply_symm_apply _

private theorem mapBasis (σ : ℕ → K ≃+* K) {P : Family} (hp : triangularBasis P) :
    triangularBasis (reparam σ P) := by
  intro n
  obtain ⟨bij, diagP, zeroP⟩ := hp n
  have hm (ρ μ : Nat.Partition n) : σ n (mono ρ μ) = mono ρ μ := by
    unfold mono
    split <;> simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v w h
    have he : (fun ρ => (σ n).symm (v ρ)) = fun ρ => (σ n).symm (w ρ) := by
      apply bij.1
      funext i
      simpa [reparam] using congrArg (σ n).symm (congrFun h i)
    exact funext fun ρ => (σ n).symm.injective (congrFun he ρ)
  · intro v
    obtain ⟨w, hw⟩ := bij.2 (fun i => (σ n).symm (v i))
    refine ⟨fun ρ => σ n (w ρ), ?_⟩
    funext i
    simpa [reparam] using congrArg (σ n) (congrFun hw i)
  · intro i
    simpa [reparam, hm] using congrArg (σ n) (diagP i)
  · intro i μ h
    simpa [reparam, hm] using congrArg (σ n) (zeroP i μ h)

private theorem triIff (P : Family) :
    triangularBasis (reparam changeVar P) ↔ triangularBasis P := by
  refine ⟨fun h => ?_, mapBasis changeVar⟩
  simpa only [undo] using mapBasis (fun n => (changeVar n).symm) h

private theorem orthIff (P : Family) :
    orthogonal (alternate q t) (reparam changeVar P) ↔ orthogonal (mac q t) P := by
  have eq (n) (i j : Nat.Partition n) :
      form (alternate q t n) (reparam changeVar P n i) (reparam changeVar P n j) =
        changeVar n (form (mac q t n) (P n i) (P n j)) := by
    simp only [applyForm, map_sum, map_mul, changeWeight, reparam]
  simp only [orthogonal, eq, map_eq_zero_iff _ (changeVar _).injective]

private theorem top_only {n : ℕ} (hn : 0 < n) (i : Nat.Partition n)
    (h : dominates i (Nat.Partition.indiscrete n)) :
    i = Nat.Partition.indiscrete n := by
  have hh := h 1
  have htopp : (Nat.Partition.indiscrete n).parts = {n} := by
    simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, hn.ne']
  unfold descending at hh
  rw [htopp] at hh
  simp at hh
  have hs : (↑(descending i) : Multiset ℕ) = i.parts := Multiset.sort_eq _ _
  change n ≤ ((descending i).take 1).sum at hh
  have he := i.parts_sum
  rw [← hs, Multiset.sum_coe] at he
  apply Nat.Partition.ext
  rw [htopp, ← hs]
  cases hl : descending i with
  | nil => simp [hl] at he; omega
  | cons a l =>
    cases l with
    | nil =>
      simp [hl] at he
      simp [he]
    | cons b l =>
      have hb : 0 < b := i.parts_pos (by rw [← hs, hl]; simp)
      simp [hl] at he hh
      omega

private theorem rowSum {B : Family} (hb : triangularBasis B) {n : ℕ} (hn : 0 < n)
    (i : Nat.Partition n) :
    (∑ ρ, B n i ρ) = if i = Nat.Partition.indiscrete n then 1 else 0 := by
  split
  · next e => subst i; simpa [mono] using (hb n).2.1 (Nat.Partition.indiscrete n)
  · next e =>
    simpa [mono] using (hb n).2.2 i (Nat.Partition.indiscrete n)
      (fun h => e (top_only hn i h))

/- 一行分拆对应的基向量乘以对角权重后，所有幂和坐标相等。
只需用到可逆性、单变量特化和正交性。 -/
private theorem constantRow {B : Family} (hb : triangularBasis B) {w : Weights}
    (ho : orthogonal w B) {n : ℕ} (hn : 0 < n) :
    ∃ c : K, ∀ ρ, w n ρ * B n (Nat.Partition.indiscrete n) ρ = c := by
  let s := Nat.Partition.indiscrete n
  let c := form (w n) (B n s) (B n s)
  refine ⟨c, ?_⟩
  suffices he : (fun ρ => w n ρ * B n s ρ) = fun _ => c from congrFun he
  apply (hb n).1.1
  funext i
  change (∑ ρ, B n i ρ * (w n ρ * B n s ρ)) = ∑ ρ, B n i ρ * c
  rw [← Finset.sum_mul, rowSum hb hn]
  have eq : (∑ ρ, B n i ρ * (w n ρ * B n s ρ)) = form (w n) (B n i) (B n s) := by
    rw [applyForm]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [eq]
  by_cases hi : i = s
  · rw [if_pos hi, one_mul, hi]
  · rw [if_neg hi, zero_mul, ho n i s hi]

private theorem cross {B : Family} (hb : triangularBasis B) {w v : Weights}
    (hw : orthogonal w B) (hv : orthogonal v B) (hnz : ∀ n ρ, w n ρ ≠ 0)
    {n : ℕ} (hn : 0 < n) (i j : Nat.Partition n) :
    w n i * v n j = w n j * v n i := by
  obtain ⟨c, hc⟩ := constantRow hb hw hn
  obtain ⟨d, hd⟩ := constantRow hb hv hn
  let s := Nat.Partition.indiscrete n
  have cn : c ≠ 0 := by
    intro he
    have zB (ρ) : B n s ρ = 0 :=
      (mul_eq_zero.mp ((hc ρ).trans he)).resolve_left (hnz n ρ)
    have bad := rowSum hb hn s
    rw [if_pos (show s = Nat.Partition.indiscrete n from rfl)] at bad
    simp [zB] at bad
  have rel (ρ) : v n ρ * c = w n ρ * d := by rw [← hc ρ, ← hd ρ]; ring
  apply mul_right_cancel₀ cn
  rw [mul_assoc, mul_assoc, rel j, rel i]
  ring

private def factor (a b : K) (i : ℕ) := (1-a^i)/(1-b^i)

/- 在多项式环中消去分母，再代入 x=2,y=0。 -/
private theorem different :
    factor (-q) (t-2*q) 2 * factor q t 1 ^ 2 ≠
      factor q t 2 * factor (-q) (t-2*q) 1 ^ 2 := by
  have ht' : regular (t-2*q) := by
    rw [← swapT]
    intro i hi
    simpa only [map_sub, map_one, map_pow] using
      (map_ne_zero_iff swapXY swapXY.injective).mpr (ht i hi)
  have d1 := ht 1 (by decide)
  have d2 := ht 2 (by decide)
  have e1 := ht' 1 (by decide)
  have e2 := ht' 2 (by decide)
  simp only [pow_one] at d1 e1
  intro h
  simp only [factor, pow_one] at h
  rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm] at h
  replace h := (div_eq_div_iff (mul_ne_zero e2 (pow_ne_zero 2 d1))
    (mul_ne_zero d2 (pow_ne_zero 2 e1))).mp h
  have twoK : (2 : K) = algebraMap R K 2 := by
    rw [show (2 : R) = 1+1 by norm_num, map_add, map_one]
    norm_num
  unfold q t at h
  rw [← map_one (algebraMap R K), twoK] at h
  simp only [← map_mul, ← map_sub, ← map_pow, ← map_neg] at h
  have hh := (IsFractionRing.injective R K) h
  have bad := congrArg (MvPolynomial.eval (fun b : Bool => if b then (0 : ℚ) else 2)) hh
  norm_num [map_ofNat] at bad

private theorem stripZ (a g : ℕ → K) (n : ℕ) (i j : Nat.Partition n)
    (h : multiplicative a n i * multiplicative g n j =
         multiplicative a n j * multiplicative g n i) :
    (i.parts.map a).prod * (j.parts.map g).prod =
    (j.parts.map a).prod * (i.parts.map g).prod := by
  have hz (ρ : Nat.Partition n) : z n ρ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero k))
      (by exact_mod_cast Nat.factorial_ne_zero _)
  unfold multiplicative at h
  apply mul_left_cancel₀ (mul_ne_zero (hz i) (hz j))
  linear_combination h

private theorem obstruction {B : Family} (hb : triangularBasis B)
    (hw : orthogonal (alternate q t) B) (g : ℕ → K) (hg : ∀ i, 0 < i → g i ≠ 0)
    (hv : orthogonal (multiplicative g) B) : False := by
  let i₂ : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  let j₂ : Nat.Partition 2 := ⟨{1,1}, by simp, by simp⟩
  let i₃ : Nat.Partition 3 := ⟨{2,1}, by simp, by simp⟩
  let j₃ : Nat.Partition 3 := ⟨{1,1,1}, by simp, by simp⟩
  have h₂ := cross hb hw hv altNZ (by decide) i₂ j₂
  have h₃ := cross hb hw hv altNZ (by decide) i₃ j₃
  simp only [alternate, if_pos (show Even 2 by decide)] at h₂
  simp only [alternate, if_neg (show ¬ Even 3 by decide)] at h₃
  let a := factor (-q) (t-2*q)
  let b := factor q t
  have u := stripZ a g 2 i₂ j₂ h₂
  have v := stripZ b g 3 i₃ j₃ h₃
  simp [i₂, j₂] at u
  simp [i₃, j₃] at v
  have bn : b 1 ≠ 0 := div_ne_zero (hq 1 (by decide)) (ht 1 (by decide))
  have gn := hg 1 (by decide)
  have e : b 2 * g 1 ^ 2 = b 1 ^ 2 * g 2 := by
    apply mul_left_cancel₀ (mul_ne_zero bn gn)
    linear_combination v
  apply different
  change a 2 * b 1 ^ 2 = b 2 * a 1 ^ 2
  apply mul_right_cancel₀ (pow_ne_zero 2 gn)
  linear_combination b 1 ^ 2 * u - a 1 ^ 2 * e

end
end MacChange

open MacChange

theorem OMA.solution : type_of% @OMA.S_mo_383355_c2.main := by
  refine ⟨natural, ?_, ?_, altNZ, ?_, ?_⟩
  · intro a ha hna
    funext n
    simp [alternate, show a-2*a = -a by ring, diag ha, diag hna]
  · intro b
    funext n
    simp [alternate]
  · exact ⟨changeVar, changeWeight, reparamBij changeVar, triIff, orthIff⟩
  · rintro ⟨P, hp, ho⟩
    have hb := (triIff P).mpr hp
    have hw := (orthIff P).mpr ho
    exact ⟨reparam changeVar P, hb, hw, obstruction hb hw⟩
