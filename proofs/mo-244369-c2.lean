import OMAStatements.S_mo_244369_c2
open Filter Finset Module OMA.S_mo_244369_c2
open scoped Topology

namespace OrbitBound
variable {F : Type} [Field F] {n : ℕ}

private lemma varying (C : Code F n) (s : Finset (Fin n))
    (h : s.card + 1 < finrank F C) :
    ∃ w ∈ C, (∀ i ∈ s, w i = 0) ∧ ∃ i ∉ s, ∃ j ∉ s, w i ≠ w j := by
  classical
  have hn := C.finrank_le
  rw [finrank_pi, Fintype.card_fin] at hn
  obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
    by_contra! hh
    have e : s = univ := eq_univ_of_forall hh
    rw [e, card_univ, Fintype.card_fin] at h
    omega
  let t := insert a s
  let r : C →ₗ[F] (↥t → F) :=
    { toFun := fun w i => w.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : ¬Function.Injective r := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi, Fintype.card_coe, show t.card = s.card + 1 from card_insert_of_notMem ha] at hh
    omega
  unfold Function.Injective at hr
  push Not at hr
  obtain ⟨u,v,e,ne⟩ := hr
  have z (i) (hi : i ∈ t) : u.val i - v.val i = 0 :=
    sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
  have ex : ∃ j, u.val j ≠ v.val j := by
    by_contra! hh
    exact ne (Subtype.ext (funext hh))
  obtain ⟨j,hj⟩ := ex
  refine ⟨u.val - v.val, C.sub_mem u.property v.property,
    fun i hi => z i (mem_insert_of_mem hi), j, ?_, a, ha, ?_⟩
  · exact fun hj' => hj (sub_eq_zero.mp (z j (mem_insert_of_mem hj')))
  · simp only [Pi.sub_apply, z a (mem_insert_self a s)]
    exact sub_ne_zero.mpr hj

private lemma checks (C : Code F n) (s : Finset (Fin n))
    (h : s.card + 1 + finrank F C < n) :
    ∃ f : Word F n, (∀ w ∈ C, f ⬝ᵥ w = 0) ∧ (∀ i ∈ s, f i = 0) ∧
      ∃ i ∉ s, ∃ j ∉ s, f i ≠ f j := by
  let r : Word F n →ₗ[F] (C →ₗ[F] F) :=
    { toFun := fun f =>
        { toFun := fun w => f ⬝ᵥ w.val
          map_add' := by intros; exact dotProduct_add _ _ _
          map_smul' := by intros; exact dotProduct_smul _ _ _ }
      map_add' := by intro f g; apply LinearMap.ext; intro w; exact add_dotProduct f g w.val
      map_smul' := by intro a f; apply LinearMap.ext; intro w; exact smul_dotProduct a f w.val }
  have hr := r.range.finrank_le
  rw [finrank_linearMap, finrank_self, mul_one] at hr
  have he := r.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at he
  obtain ⟨f,hf,hz,hw⟩ := varying r.ker s (by omega)
  exact ⟨f, fun w hw => DFunLike.congr_fun (LinearMap.mem_ker.mp hf) ⟨w,hw⟩, hz, hw⟩


omit [Field F] in
private lemma joint (w f : Word F n) (s : Finset (Fin n))
    (hw : ∃ i ∉ s, ∃ j ∉ s, w i ≠ w j)
    (hf : ∃ i ∉ s, ∃ j ∉ s, f i ≠ f j) :
    ∃ i ∉ s, ∃ j ∉ s, w i ≠ w j ∧ f i ≠ f j := by
  obtain ⟨i,hi,j,hj,hij⟩ := hw
  obtain ⟨a,ha,b,hb,hab⟩ := hf
  by_contra! h
  have e (x) (hx : x ∉ s) : f i = f x := by
    by_cases he : w i = w x
    · exact (h i hi j hj hij).trans (h j hj x hx (by grind))
    exact h i hi x hx he
  exact hab ((e a ha).symm.trans (e b hb))

private def agrees (C : Code F n) (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :=
  ∃ σ : Equiv.Perm (Fin n), (∀ w : Word F n, w ∈ C ↔ w ∘ σ ∈ C) ∧
    ∀ i ∉ s, p i = σ i

private lemma separate (C : Code F n) (s : Finset (Fin n))
    (hk : s.card + 1 < finrank F C) (hd : s.card + 1 + finrank F C < n) :
    ∃ i ∉ s, ∃ j ∉ s, ∀ p q, agrees C s p → agrees C s q →
      p ≠ q * Equiv.swap i j := by
  obtain ⟨w,hw,_,ew⟩ := varying C s hk
  obtain ⟨f,hf,hz,ef⟩ := checks C s hd
  obtain ⟨i,hi,j,hj,wij,fij⟩ := joint w f s ew ef
  have ij : i ≠ j := by intro e; exact wij (congrArg w e)
  refine ⟨i,hi,j,hj,?_⟩
  rintro p q ⟨σ,hσ,hp⟩ ⟨τ,hτ,hq⟩ he
  let v := (w ∘ τ.symm) ∘ σ
  have hv : v ∈ C := (hσ _).mp ((hτ _).mpr (by simpa [Function.comp_def] using hw))
  have ev (x) (hx : x ∉ s) : v x = w (Equiv.swap i j x) := by
    have hy : Equiv.swap i j x ∉ s := by
      by_cases xi : x = i
      · simpa [xi] using hj
      by_cases xj : x = j
      · simpa [xj] using hi
      rwa [Equiv.swap_apply_of_ne_of_ne xi xj]
    change w (τ.symm (σ x)) = _
    rw [← hp x hx, he, Equiv.Perm.mul_apply, hq _ hy, Equiv.symm_apply_apply]
  have eq : f ⬝ᵥ (v - w) = f ⬝ᵥ (Pi.single i (w j - w i) + Pi.single j (w i - w j)) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ s
    · simp [hz x hx]
    simp only [Pi.sub_apply, ev x hx, Pi.add_apply, Pi.single_apply]
    by_cases xi : x = i
    · simp [xi,ij]
    by_cases xj : x = j
    · simp [xj,ij.symm]
    simp [Equiv.swap_apply_of_ne_of_ne xi xj,xi,xj]
  rw [dotProduct_sub, hf _ hv, hf _ hw, dotProduct_add, dotProduct_single, dotProduct_single] at eq
  exact (mul_ne_zero (sub_ne_zero.mpr fij) (sub_ne_zero.mpr wij)) (by linear_combination eq)


/-- Each new disjoint transposition doubles the number of distinct permutations. -/
private lemma pack (C : Code F n) (m : ℕ)
    (hk : 2*m ≤ finrank F C) (hd : 2*m + finrank F C ≤ n) :
    ∃ (s : Finset (Fin n)) (P : Finset (Equiv.Perm (Fin n))),
      s.card ≤ 2*m ∧ P.card = 2^m * symmetries C ∧ ∀ p ∈ P, agrees C s p := by
  classical
  induction m with
  | zero =>
    let A := {σ : Equiv.Perm (Fin n) | ∀ w : Word F n, w ∈ C ↔ w ∘ σ ∈ C}
    refine ⟨∅, A.toFinset, by simp, ?_, ?_⟩
    · simp [symmetries, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, A]
    · intro p hp
      exact ⟨p, Set.mem_toFinset.mp hp, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨s,P,hs,hP,hA⟩ := ih (by omega) (by omega)
    obtain ⟨i,hi,j,hj,hsep⟩ := separate C s (by omega) (by omega)
    let a := Equiv.swap i j
    let Q := P.image (fun p => p * a)
    have hQ : Q.card = P.card := card_image_of_injective _ (mul_left_injective a)
    have dis : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨q,hq',e⟩ := mem_image.mp hq
      exact hsep p q (hA p hp) (hA q hq') e.symm
    refine ⟨insert i (insert j s), P ∪ Q, ?_, ?_, ?_⟩
    · have := card_insert_le i (insert j s)
      have := card_insert_le j s
      omega
    · rw [card_union_of_disjoint dis, hQ, hP, pow_succ]
      ring
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨σ,hσ,hp'⟩ := hA p hp
        exact ⟨σ,hσ,fun x hx => hp' x (by simp at hx; tauto)⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨σ,hσ,hq'⟩ := hA q hq
      refine ⟨σ,hσ,fun x hx => ?_⟩
      simp only [mem_insert, not_or] at hx
      rw [Equiv.Perm.mul_apply, show a x = x from Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1]
      exact hq' x hx.2.2

private lemma bound (C : Code F n) (m : ℕ)
    (hk : 2*m ≤ finrank F C) (hd : 2*m + finrank F C ≤ n) :
    2^m * symmetries C ≤ n.factorial := by
  obtain ⟨_,P,_,hp,_⟩ := pack C m hk hd
  rw [← hp]
  simpa only [Fintype.card_perm, Fintype.card_fin] using P.card_le_univ


private lemma growth {β c L : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ⌈(n : ℝ)^β⌉₊ <
      (2 : ℝ)^⌊c * n⌋₊ * L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr hb')).bound
    (show 0 < c * Real.log 2 / 4 by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hlog, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop ((Real.log 2 - Real.log L) / (c * Real.log 2 / 2)))]
    with n hn hn1 hn2
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := Real.log_nonneg hn1
  simp only [Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_pos (Real.rpow_pos_of_pos hn0 (1-β))] at hn
  have hceil : (⌈(n : ℝ)^β⌉₊ : ℝ) ≤ 2 * (n : ℝ)^β := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hn0 β).le,
      Real.one_le_rpow hn1 hb.le]
  have he : (⌈(n : ℝ)^β⌉₊ : ℝ) * Real.log n ≤ (n : ℝ) * (c * Real.log 2 / 2) := by
    calc
      _ ≤ (2 * (n : ℝ)^β) * (c * Real.log 2 / 4 * (n : ℝ)^(1-β)) :=
        mul_le_mul hceil hn hl (by positivity)
      _ = 2 * (c * Real.log 2 / 4) * ((n : ℝ)^β * (n : ℝ)^(1-β)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0, show β + (1-β) = 1 by ring, Real.rpow_one]; ring
  have htt := (div_lt_iff₀ (by positivity : 0 < c * Real.log 2 / 2)).mp hn2
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hL.ne', Real.log_pow, Real.log_pow]
  linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (c * n)) h2]


private lemma fac (n k : ℕ) (hn : 1 ≤ n) :
    n.factorial ≤ n^k * (n-k).factorial := by
  rw [mul_comm, ← Nat.factorial_mul_descFactorial (min_le_left n k)]
  rw [show n - min n k = n - k by omega]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_right hn (min_le_right n k)))

private theorem impossible {α β : ℝ} (hb : 0 < β) (hb' : β < 1)
    {len : ℕ → ℕ} {C : ∀ t, Code F (len t)} {d : ℕ → ℕ}
    (h : admissible len C d α β) : False := by
  obtain ⟨ht,R,U,V,L,hR,hR',_,_,hL,H⟩ := h
  let c := min R (1-R) / 2
  have hc : 0 < c := by unfold c; exact half_pos (lt_min hR (sub_pos.mpr hR'))
  obtain ⟨t, hcode, hg, hn⟩ := (H.and ((ht.eventually (growth hb hb' hc hL)).and
    (ht.eventually (eventually_ge_atTop 1)))).exists
  obtain ⟨hr,_,_,_,haut⟩ := hcode
  let m := ⌊c * len t⌋₊
  let k := ⌈(len t : ℝ)^β⌉₊
  have hm : (m : ℝ) ≤ c * len t := Nat.floor_le (by positivity)
  have h1 : 2*m ≤ finrank F (C t) := by
    have hcr : 2*c ≤ R := by unfold c; linarith [min_le_left R (1-R)]
    have e := mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg (α := ℝ) (len t))
    exact_mod_cast (show 2*(m : ℝ) ≤ (finrank F (C t) : ℝ) by linarith)
  have h2 : 2*m + finrank F (C t) ≤ len t := by
    have hcr : 2*c ≤ 1-R := by unfold c; linarith [min_le_right R (1-R)]
    have e := mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg (α := ℝ) (len t))
    exact_mod_cast (show 2*(m : ℝ) + (finrank F (C t) : ℝ) ≤ (len t : ℝ) by linarith)
  have hbound := (bound (C t) m h1 h2).trans (fac (len t) k hn)
  have hreal : (2 : ℝ)^m * symmetries (C t) ≤
      (len t : ℝ)^k * ((len t - k).factorial : ℝ) := by exact_mod_cast hbound
  have hp : (0 : ℝ) < (len t - k).factorial := by exact_mod_cast Nat.factorial_pos _
  exact (not_lt_of_ge hreal) (calc
    _ < (2 : ℝ)^m * L * ((len t - k).factorial : ℝ) := mul_lt_mul_of_pos_right hg hp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left haut (by positivity))

end OrbitBound

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244369_c2.main) := by
  intro h
  obtain ⟨F,inst,fin,len,C,d,ha⟩ := h (3/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  exact OrbitBound.impossible (by norm_num) (by norm_num) ha

