import OMAStatements.S_oeis_a349296_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a349296_c2

abbrev E := Sym2 (Fin 4)
def O (f : E → ℕ) : Set (E → ℕ) := {g | ∃ σ : Equiv.Perm (Fin 4), ∀ e, g (e.map σ) = f e}

lemma map_inv1 (σ : Equiv.Perm (Fin 4)) (e : E) : (e.map ⇑σ⁻¹).map ⇑σ = e := by
  induction e using Sym2.ind with
  | _ x y => simp

lemma O_eq_range (f : E → ℕ) :
    O f = Set.range (fun σ : Equiv.Perm (Fin 4) => fun e : E => f (e.map σ)) := by
  ext g
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ⁻¹, ?_⟩
    funext e
    show f (e.map _) = g e
    rw [← h, map_inv1]
  · rintro ⟨σ, rfl⟩
    refine ⟨σ⁻¹, fun e => ?_⟩
    show f _ = f e
    rw [map_inv1]

lemma O_self (f : E → ℕ) : f ∈ O f := ⟨1, fun e => by
  induction e using Sym2.ind with
  | _ x y => simp⟩

lemma O_symm {f g : E → ℕ} (h : g ∈ O f) : f ∈ O g := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ⁻¹, fun e => ?_⟩
  rw [← h, map_inv1]

lemma O_trans {f g k : E → ℕ} (h : g ∈ O f) (h' : k ∈ O g) : k ∈ O f := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  refine ⟨τ * σ, fun e => ?_⟩
  rw [← h, ← h', Sym2.map_map]
  rfl

lemma O_eq_iff {f g : E → ℕ} : O g = O f ↔ g ∈ O f := by
  constructor
  · intro h
    rw [← h]
    exact O_self g
  · intro h
    ext k
    exact ⟨fun hk => O_trans h hk, fun hk => O_trans (O_symm h) hk⟩

lemma Tn_inv {n : ℕ} {f g : E → ℕ} (hf : f ∈ Tn n) (h : g ∈ O f) : g ∈ Tn n := by
  rw [O_eq_range] at h
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨h1, h2, ⟨e, he, hen⟩, h3, h4⟩ := hf
  have hd : ∀ e : E, (e.map ⇑σ).IsDiag ↔ e.IsDiag := fun e => Sym2.isDiag_map σ.injective
  refine ⟨fun e he => h1 _ ((hd e).2 he), fun e he => h2 _ (fun h => he ((hd e).1 h)),
    ⟨e.map ⇑σ⁻¹, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    exact he ((Sym2.isDiag_map (σ⁻¹).injective).1 h)
  · show f _ = n
    rw [map_inv1, hen]
  · intro i j k hij hjk hik
    exact h3 (σ i) (σ j) (σ k) (fun h => hij (σ.injective h)) (fun h => hjk (σ.injective h))
      (fun h => hik (σ.injective h))
  · have : cm (fun e : E => f (e.map σ)) =
        (cm f).submatrix (Equiv.optionCongr σ) (Equiv.optionCongr σ) := by
      ext i j
      rcases i with _ | i <;> rcases j with _ | j <;> simp [cm]
    rw [this, Matrix.det_submatrix_equiv_self]
    exact h4

lemma Tn_finite (n : ℕ) : (Tn n).Finite := by
  apply (Set.finite_Iic (fun _ : E => n)).subset
  intro f hf e
  by_cases he : e.IsDiag
  · rw [hf.1 e he]; exact Nat.zero_le _
  · exact (hf.2.1 e he).2

lemma O_card_le (f : E → ℕ) : (O f).ncard ≤ 24 := by
  rw [O_eq_range, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

lemma perm_ext : ∀ σ τ : Equiv.Perm (Fin 4),
    (∀ i j : Fin 4, i ≠ j → s(σ i, σ j) = s(τ i, τ j)) → σ = τ := by
  intro σ τ h
  have key : ∀ i : Fin 4, ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  ext1 i
  obtain ⟨j, k, h1, h2, h3⟩ := key i
  have a1 := h i j h1
  have a2 := h i k h2
  have b1 : τ j ≠ τ k := fun h => h3 (τ.injective h)
  rw [Sym2.eq_iff] at a1 a2
  rcases a1 with a1 | a1
  · exact a1.1
  · rcases a2 with a2 | a2
    · exact a2.1
    · exact absurd (a1.1.symm.trans a2.1) b1

/-- two different edges share a value -/
def Bad (f : E → ℕ) : Prop := ∃ e1 e2 : E, ¬ e1.IsDiag ∧ ¬ e2.IsDiag ∧ e1 ≠ e2 ∧ f e1 = f e2

lemma O_card_eq (f : E → ℕ) (h : ¬ Bad f) : (O f).ncard = 24 := by
  rw [O_eq_range, ← Set.image_univ, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  · intro σ τ hst
    apply perm_ext
    intro i j hij
    by_contra hne
    apply h
    refine ⟨s(σ i, σ j), s(τ i, τ j), ?_, ?_, hne, congrFun hst s(i, j)⟩
    · simpa using hij
    · simpa using hij

lemma count (n : ℕ) : a n ≤ 24 * b n ∧ 24 * b n ≤ a n + 24 * {f ∈ Tn n | Bad f}.ncard := by
  classical
  set S : Finset (E → ℕ) := (Tn_finite n).toFinset with hS
  have ha : a n = S.card := Set.ncard_eq_toFinset_card _ (Tn_finite n)
  have hb : b n = (S.image O).card := by
    have : b n = (O '' Tn n).ncard := rfl
    rw [this, ← Set.ncard_coe_finset]
    congr 1
    simp [hS]
  have hD : {f ∈ Tn n | Bad f}.ncard = (S.filter Bad).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [hS]
  have hsum : S.card = ∑ o ∈ S.image O, o.ncard := by
    rw [Finset.card_eq_sum_card_image O S]
    apply Finset.sum_congr rfl
    intro o ho
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ho
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    have hf' : f ∈ Tn n := by simpa [hS] using hf
    simp only [Finset.coe_filter, Set.mem_setOf_eq, O_eq_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by simpa [hS] using Tn_inv hf' h, h⟩
  rw [ha, hb, hD]
  constructor
  · rw [hsum, mul_comm]
    apply Finset.sum_le_card_nsmul
    intro o ho
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ho
    exact O_card_le f
  · have h1 : 24 * (S.image O).card ≤ ∑ o ∈ S.image O, (o.ncard + if o ∈ (S.filter Bad).image O then 24 else 0) := by
      rw [mul_comm, ← smul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro o ho
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ho
      by_cases hB : Bad f
      · rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, hB⟩))]
        omega
      · rw [O_card_eq f hB]; omega
    rw [Finset.sum_add_distrib, ← hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h1
    have h2 : ((S.image O).filter (· ∈ (S.filter Bad).image O)).card ≤ (S.filter Bad).card :=
      (Finset.card_le_card (fun o ho => (Finset.mem_filter.1 ho).2)).trans Finset.card_image_le
    omega

lemma bad_bound (n : ℕ) : {f ∈ Tn n | Bad f}.ncard ≤ 1000 * (n + 1) ^ 4 := by
  classical
  let D : E × E × E → Set (E → ℕ) := fun t =>
    {f ∈ Tn n | ¬ t.1.IsDiag ∧ ¬ t.2.1.IsDiag ∧ ¬ t.2.2.IsDiag ∧ t.2.1 ≠ t.1 ∧ t.2.1 ≠ t.2.2 ∧
      f t.1 = f t.2.1 ∧ f t.2.2 = n}
  have hsub : {f ∈ Tn n | Bad f} ⊆ ⋃ t ∈ (Finset.univ : Finset (E × E × E)), D t := by
    rintro f ⟨hf, e1, e2, h1, h2, hne, heq⟩
    obtain ⟨e3, h3, h3n⟩ := hf.2.2.1
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    by_cases h : e2 = e3
    · exact ⟨(e2, e1, e3), hf, h2, h1, h3, hne, fun h' => hne (h'.trans h.symm), heq.symm, h3n⟩
    · exact ⟨(e1, e2, e3), hf, h1, h2, h3, hne.symm, h, heq, h3n⟩
  have hDfin : ∀ t, (D t).Finite := fun t => (Tn_finite n).subset (fun f hf => hf.1)
  have hD : ∀ t, (D t).ncard ≤ (n + 1) ^ 4 := by
    rintro ⟨e1, e2, e3⟩
    by_cases hc : ¬ e1.IsDiag ∧ ¬ e2.IsDiag ∧ ¬ e3.IsDiag ∧ e2 ≠ e1 ∧ e2 ≠ e3
    swap
    · have : D (e1, e2, e3) = ∅ := by
        ext f
        simp only [D, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        tauto
      rw [this]; simp
    obtain ⟨h1, h2, h3, h21, h23⟩ := hc
    let T := {e : E // ¬ e.IsDiag ∧ e ≠ e2 ∧ e ≠ e3}
    have hT : Fintype.card T = 4 := by
      have : ∀ e2 e3 : E, ¬ e2.IsDiag → ¬ e3.IsDiag → e2 ≠ e3 →
        Fintype.card {e : E // ¬ e.IsDiag ∧ e ≠ e2 ∧ e ≠ e3} = 4 := by decide
      exact this e2 e3 h2 h3 h23
    have hle : (D (e1, e2, e3)).ncard ≤ (Set.univ : Set (T → Fin (n + 1))).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun f t => Fin.ofNat (n + 1) (f t.1)) (fun _ _ => Set.mem_univ _)
      · intro f hf g hg hfg
        have hv : ∀ e, ¬ e.IsDiag → e ≠ e2 → e ≠ e3 → f e = g e := by
          intro e a1 a2 a3
          have := congrArg Fin.val (congrFun hfg ⟨e, a1, a2, a3⟩)
          simp only [Fin.ofNat] at this
          rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hf.1.2.1 e a1).2),
            Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hg.1.2.1 e a1).2)] at this
        have hv3 : f e3 = g e3 := hf.2.2.2.2.2.2.2.trans hg.2.2.2.2.2.2.2.symm
        have hv1 : f e1 = g e1 := by
          by_cases h : e1 = e3
          · rw [h, hv3]
          · exact hv e1 h1 h21.symm h
        have hv2 : f e2 = g e2 :=
          (hf.2.2.2.2.2.2.1.symm.trans hv1).trans hg.2.2.2.2.2.2.1
        funext e
        by_cases hd : e.IsDiag
        · rw [hf.1.1 e hd, hg.1.1 e hd]
        by_cases he2 : e = e2
        · rw [he2, hv2]
        by_cases he3 : e = e3
        · rw [he3, hv3]
        exact hv e hd he2 he3
    refine hle.trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, hT, Fintype.card_fin]
  have hcard : Fintype.card (E × E × E) = 1000 := by
    have : Fintype.card E = 10 := by decide
    simp [Fintype.card_prod, this]
  calc _ ≤ (⋃ t ∈ (Finset.univ : Finset (E × E × E)), D t).ncard :=
        Set.ncard_le_ncard hsub (Set.Finite.biUnion (Finset.finite_toSet _) (fun t _ => hDfin t))
    _ ≤ ∑ t ∈ (Finset.univ : Finset (E × E × E)), (D t).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ t ∈ (Finset.univ : Finset (E × E × E)), (n + 1) ^ 4 := Finset.sum_le_sum (fun t _ => hD t)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]

lemma det_formula (f : E → ℕ) (hd : ∀ e : E, e.IsDiag → f e = 0) (a b c d e g : ℤ)
    (ha : a = (f s(0,1) : ℤ)^2) (hb : b = (f s(0,2) : ℤ)^2) (hc : c = (f s(0,3) : ℤ)^2)
    (hdd : d = (f s(1,2) : ℤ)^2) (he : e = (f s(1,3) : ℤ)^2) (hg : g = (f s(2,3) : ℤ)^2) :
    (cm f).det = 2 * (a*g*(b+c+d+e-a-g) + b*e*(a+g+c+d-b-e) + c*d*(a+g+b+e-c-d)
      - a*b*d - a*c*e - b*c*g - d*e*g) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv 4) (cm f)]
  have : (cm f).submatrix (finSuccEquiv 4) (finSuccEquiv 4) =
      !![0,1,1,1,1; 1,0,a,b,c; 1,a,0,d,e; 1,b,d,0,g; 1,c,e,g,0] := by
    have h0 : ∀ i : Fin 4, f s(i,i) = 0 := fun i => hd _ (by simp)
    have s1 : (s(1,0) : E) = s(0,1) := Sym2.eq_swap
    have s2 : (s(2,0) : E) = s(0,2) := Sym2.eq_swap
    have s3 : (s(3,0) : E) = s(0,3) := Sym2.eq_swap
    have s4 : (s(2,1) : E) = s(1,2) := Sym2.eq_swap
    have s5 : (s(3,1) : E) = s(1,3) := Sym2.eq_swap
    have s6 : (s(3,2) : E) = s(2,3) := Sym2.eq_swap
    have f0 : finSuccEquiv 4 0 = none := rfl
    have f1 : finSuccEquiv 4 1 = some 0 := rfl
    have f2 : finSuccEquiv 4 2 = some 1 := rfl
    have f3 : finSuccEquiv 4 3 = some 2 := rfl
    have f4 : finSuccEquiv 4 4 = some 3 := rfl
    subst ha hb hc hdd he hg
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cm, f0, f1, f2, f3, f4, h0, s1, s2, s3, s4, s5, s6]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma near_regular (n : ℕ) (hn : 0 < n) (f : E → ℕ) (hd : ∀ e : E, e.IsDiag → f e = 0)
    (h : ∀ e : E, ¬ e.IsDiag → 49 * n ≤ 50 * f e ∧ f e ≤ n) : IsTetra f := by
  constructor
  · intro i j k hij hjk hik
    have h1 := h s(i,j) (by simpa using hij)
    have h2 := h s(j,k) (by simpa using hjk)
    have h3 := h s(i,k) (by simpa using hik)
    omega
  · rw [det_formula f hd _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
    have hN : (0:ℤ) < (n:ℤ)^2 := by positivity
    have hb : ∀ e : E, ¬ e.IsDiag → 24 * (n:ℤ)^2 ≤ 25 * (f e : ℤ)^2 ∧ (f e : ℤ)^2 ≤ (n:ℤ)^2 := by
      intro e he
      obtain ⟨h1, h2⟩ := h e he
      have h1' : 49 * (n:ℤ) ≤ 50 * f e := by exact_mod_cast h1
      have h2' : (f e : ℤ) ≤ n := by exact_mod_cast h2
      have h0 : (0:ℤ) ≤ f e := by positivity
      have hn0 : (0:ℤ) ≤ n := by positivity
      constructor <;> nlinarith
    have lo : ∀ x y z : ℤ, 24 * (n:ℤ)^2 ≤ 25 * x → 24 * (n:ℤ)^2 ≤ 25 * y → 24 * (n:ℤ)^2 ≤ 25 * z →
        13824 * ((n:ℤ)^2)^3 ≤ 15625 * (x * y * z) := by
      intro x y z hx hy hz
      have := mul_le_mul (mul_le_mul hx hy (by positivity) (by linarith)) hz (by positivity)
        (mul_nonneg (by linarith) (by linarith))
      nlinarith [this]
    have hi : ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ (n:ℤ)^2 → y ≤ (n:ℤ)^2 → z ≤ (n:ℤ)^2 →
        x * y * z ≤ ((n:ℤ)^2)^3 := by
      intro x y z hx hy hz hx' hy' hz'
      have := mul_le_mul (mul_le_mul hx' hy' hy (by linarith)) hz' hz (by positivity)
      nlinarith [this]
    have ba := hb s(0,1) (by decide)
    have bb := hb s(0,2) (by decide)
    have bc := hb s(0,3) (by decide)
    have bd := hb s(1,2) (by decide)
    have be := hb s(1,3) (by decide)
    have bg := hb s(2,3) (by decide)
    have pa := sq_nonneg (f s(0,1) : ℤ)
    have pb := sq_nonneg (f s(0,2) : ℤ)
    have pc := sq_nonneg (f s(0,3) : ℤ)
    have pd := sq_nonneg (f s(1,2) : ℤ)
    have pe := sq_nonneg (f s(1,3) : ℤ)
    have pg := sq_nonneg (f s(2,3) : ℤ)
    generalize (f s(0,1) : ℤ)^2 = a at *
    generalize (f s(0,2) : ℤ)^2 = b at *
    generalize (f s(0,3) : ℤ)^2 = c at *
    generalize (f s(1,2) : ℤ)^2 = d at *
    generalize (f s(1,3) : ℤ)^2 = e at *
    generalize (f s(2,3) : ℤ)^2 = g at *
    have hN3 : (0:ℤ) < ((n:ℤ)^2)^3 := by positivity
    have l1 := lo a g b ba.1 bg.1 bb.1
    have l2 := lo a g c ba.1 bg.1 bc.1
    have l3 := lo a g d ba.1 bg.1 bd.1
    have l4 := lo a g e ba.1 bg.1 be.1
    have l5 := lo b e a bb.1 be.1 ba.1
    have l6 := lo b e g bb.1 be.1 bg.1
    have l7 := lo b e c bb.1 be.1 bc.1
    have l8 := lo b e d bb.1 be.1 bd.1
    have l9 := lo c d a bc.1 bd.1 ba.1
    have l10 := lo c d g bc.1 bd.1 bg.1
    have l11 := lo c d b bc.1 bd.1 bb.1
    have l12 := lo c d e bc.1 bd.1 be.1
    have u1 := hi a g a pa pg pa ba.2 bg.2 ba.2
    have u2 := hi a g g pa pg pg ba.2 bg.2 bg.2
    have u3 := hi b e b pb pe pb bb.2 be.2 bb.2
    have u4 := hi b e e pb pe pe bb.2 be.2 be.2
    have u5 := hi c d c pc pd pc bc.2 bd.2 bc.2
    have u6 := hi c d d pc pd pd bc.2 bd.2 bd.2
    have u7 := hi a b d pa pb pd ba.2 bb.2 bd.2
    have u8 := hi a c e pa pc pe ba.2 bc.2 be.2
    have u9 := hi b c g pb pc pg bb.2 bc.2 bg.2
    have u10 := hi d e g pd pe pg bd.2 be.2 bg.2
    generalize ((n:ℤ)^2)^3 = M at *
    linarith

lemma lower (n : ℕ) (hn : 0 < n) : (n / 50) ^ 5 ≤ a n := by
  classical
  let T := {e : E // ¬ e.IsDiag ∧ e ≠ s(0,1)}
  have hT : Fintype.card T = 5 := by decide
  let F : (T → Fin (n / 50)) → (E → ℕ) := fun p e =>
    if h : ¬ e.IsDiag ∧ e ≠ s(0,1) then n - (p ⟨e, h⟩ : ℕ) else if e.IsDiag then 0 else n
  have hF1 : ∀ p (t : T), F p t.1 = n - (p t : ℕ) := fun p t => by
    simp only [F]
    rw [dif_pos t.2]
  have hFd : ∀ p (e : E), e.IsDiag → F p e = 0 := fun p e he => by
    simp only [F]
    rw [dif_neg (fun h => h.1 he), if_pos he]
  have hF0 : ∀ p, F p s(0,1) = n := fun p => by
    simp only [F]
    rw [dif_neg (fun h => h.2 rfl), if_neg (by decide)]
  have hbd : ∀ p (e : E), ¬ e.IsDiag → 49 * n ≤ 50 * F p e ∧ F p e ≤ n := by
    intro p e he
    by_cases h : e = s(0,1)
    · rw [h, hF0]; omega
    · have h1 := hF1 p ⟨e, he, h⟩
      have h2 := (p ⟨e, he, h⟩).2
      simp only at h1
      rw [h1]
      omega
  have hle : (Set.univ : Set (T → Fin (n / 50))).ncard ≤ (Tn n).ncard := by
    apply Set.ncard_le_ncard_of_injOn F _ _ (Tn_finite n)
    · intro p _
      refine ⟨hFd p, fun e he => ?_, ⟨s(0,1), by decide, hF0 p⟩, near_regular n hn _ (hFd p) (hbd p)⟩
      have := hbd p e he
      omega
    · intro p _ q _ hpq
      funext t
      have h1 := hF1 p t
      have h2 := hF1 q t
      have h3 := (p t).2
      have h4 := (q t).2
      rw [hpq] at h1
      apply Fin.ext
      omega
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, hT, Fintype.card_fin] at hle
  exact hle

lemma final : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 24) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (576000 * 16 * 100 ^ 5 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => dist_nonneg) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 50] with n hn
  obtain ⟨h1, h2⟩ := count n
  have h3 := bad_bound n
  have h4 := lower n (by omega)
  have h5 : n ≤ 100 * (n / 50) := by omega
  have h6 : n ^ 5 ≤ 100 ^ 5 * a n := by
    calc n ^ 5 ≤ (100 * (n / 50)) ^ 5 := Nat.pow_le_pow_left h5 5
      _ = 100 ^ 5 * (n / 50) ^ 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4
  have h7 : (n + 1) ^ 4 ≤ 16 * n ^ 4 := by
    calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = _ := by ring
  have h8 : 24 * b n ≤ a n + 24 * 1000 * 16 * n ^ 4 := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1' : (a n : ℝ) ≤ 24 * b n := by exact_mod_cast h1
  have h6' : (n : ℝ) ^ 5 ≤ 100 ^ 5 * a n := by exact_mod_cast h6
  have h8' : 24 * (b n : ℝ) ≤ a n + 24 * 1000 * 16 * (n : ℝ) ^ 4 := by exact_mod_cast h8
  have hn5 : (0:ℝ) < (n : ℝ) ^ 5 := by positivity
  have hbpos : (0:ℝ) < b n := by nlinarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg, div_le_iff₀ hbpos]; exact h1')]
  have e1 : 24 - (a n : ℝ) / b n = (24 * b n - a n) / b n := by field_simp
  rw [e1, div_le_div_iff₀ hbpos hnpos]
  calc (24 * (b n : ℝ) - a n) * n ≤ (24 * 1000 * 16 * (n : ℝ) ^ 4) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    _ = 24 * 1000 * 16 * (n : ℝ) ^ 5 := by ring
    _ ≤ _ := by linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a349296_c2.main := by
  exact OMA_Helpers.final
