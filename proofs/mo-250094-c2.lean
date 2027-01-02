import OMAStatements.S_mo_250094_c2

open NumberField Filter Topology BigOperators
open scoped Pointwise
open OMA.S_mo_250094_c2

namespace OMA.Proof_mo_250094_c2

open Classical

/-! ### Section 1: Pure Group Theory of `DihedralGroup p` for Odd Prime `p` -/

private lemma dihedral_r_inv {p : ℕ} (i : ZMod p) :
    (DihedralGroup.r i)⁻¹ = DihedralGroup.r (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [DihedralGroup.r_mul_r, add_neg_cancel, DihedralGroup.one_def])

private lemma dihedral_sr_inv {p : ℕ} (i : ZMod p) :
    (DihedralGroup.sr i)⁻¹ = DihedralGroup.sr i :=
  inv_eq_of_mul_eq_one_right (by rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def])

private lemma dihedral_sr_ne_r {p : ℕ} (i j : ZMod p) :
    DihedralGroup.sr i ≠ DihedralGroup.r j := by
  intro h; cases h

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h
  have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.two_le
  exact hp2 (le_antisymm hle hge)

private lemma card_dihedral (p : ℕ) [NeZero p] : Nat.card (DihedralGroup p) = 2 * p := by
  rw [Nat.card_eq_fintype_card, DihedralGroup.card]

private lemma orderOf_sr {p : ℕ} (i : ZMod p) : orderOf (DihedralGroup.sr i) = 2 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨?_, ?_⟩
  · rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
  · intro m hm1 hm2
    have hm : m = 1 := by omega
    subst hm
    rw [pow_one, DihedralGroup.one_def]
    exact dihedral_sr_ne_r i 0

private lemma orderOf_r1 {p : ℕ} [Fact p.Prime] : orderOf (DihedralGroup.r (1 : ZMod p)) = p := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [orderOf_eq_iff hp.pos]
  refine ⟨?_, ?_⟩
  · rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_self, DihedralGroup.one_def]
  · intro m hm1 hm2 h
    rw [DihedralGroup.r_pow, one_mul, DihedralGroup.one_def] at h
    have hm0 : (m : ZMod p) = 0 := DihedralGroup.r.inj h
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm0
    have hle : p ≤ m := Nat.le_of_dvd hm2 hdvd
    omega

private lemma dihedral_not_comm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ ∀ x y : DihedralGroup p, x * y = y * x := by
  intro hcomm
  have h := hcomm (DihedralGroup.r 1) (DihedralGroup.sr 0)
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
  have heq : (0 : ZMod p) - 1 = 0 + 1 := DihedralGroup.sr.inj h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -heq
  exact zmod_two_ne_zero hp2 h2

private lemma dihedral_zpowers_sr_not_normal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p))).Normal := by
  intro hN
  have hmem : DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ ∈
      Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p)) :=
    hN.conj_mem _ (Subgroup.mem_zpowers _) _
  have hconj : DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ =
      DihedralGroup.sr (-2 : ZMod p) := by
    rw [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1; ring
  rw [hconj, Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  have h2 : (DihedralGroup.sr (0 : ZMod p)) ^ (2 : ℤ) = 1 := by
    change (DihedralGroup.sr (0 : ZMod p)) ^ (2 : ℕ) = 1
    rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
  have hk_cases : DihedralGroup.sr (0 : ZMod p) ^ k = 1 ∨
      DihedralGroup.sr (0 : ZMod p) ^ k = DihedralGroup.sr 0 := by
    have hmod : k = 2 * (k / 2) + k % 2 := by omega
    rw [hmod, zpow_add, zpow_mul, h2, one_zpow, one_mul]
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  rcases hk_cases with h1 | h2'
  · rw [h1, DihedralGroup.one_def] at hk
    exact dihedral_sr_ne_r _ _ hk.symm
  · rw [h2'] at hk
    have h0 : (0 : ZMod p) = -2 := DihedralGroup.sr.inj hk
    exact zmod_two_ne_zero hp2 (by linear_combination h0)

private lemma dihedral_order_two_is_sr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : DihedralGroup p} (hg1 : g ≠ 1) (hg2 : g * g = 1) :
    ∃ i : ZMod p, g = DihedralGroup.sr i := by
  cases g with
  | r i =>
    exfalso
    rw [DihedralGroup.r_mul_r, DihedralGroup.one_def] at hg2
    have hi2 : i + i = 0 := DihedralGroup.r.inj hg2
    have h2i : (2 : ZMod p) * i = 0 := by linear_combination hi2
    have hi0 : i = 0 := (mul_eq_zero.mp h2i).resolve_left (zmod_two_ne_zero hp2)
    apply hg1
    rw [hi0, DihedralGroup.one_def]
  | sr i => exact ⟨i, rfl⟩

open Classical in
private lemma dihedral_no_normal_order_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (N : Subgroup (DihedralGroup p)) [hN : N.Normal] :
    Nat.card N ≠ 2 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro hcard
  have hne : ∃ g : DihedralGroup p, g ∈ N ∧ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : N = ⊥ := by
      ext g; simp only [Subgroup.mem_bot]
      exact ⟨fun hg => hall g hg, fun h => by rw [h]; exact N.one_mem⟩
    rw [hsub, Nat.card_eq_fintype_card, Fintype.card_unique] at hcard
    omega
  obtain ⟨g, hgN, hg1⟩ := hne
  have hord : orderOf (⟨g, hgN⟩ : N) ∣ 2 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hord_ne1 : orderOf (⟨g, hgN⟩ : N) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    exact hg1 (congrArg Subtype.val h1)
  have hord2 : orderOf (⟨g, hgN⟩ : N) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h2
    · exact absurd h1 hord_ne1
    · exact h2
  have hg2 : g * g = 1 := by
    have hp2' : (⟨g, hgN⟩ : N) ^ 2 = 1 := by rw [← hord2]; exact pow_orderOf_eq_one _
    have := congrArg Subtype.val hp2'
    simpa [sq] using this
  obtain ⟨i, rfl⟩ := dihedral_order_two_is_sr hp2 hg1 hg2
  have hconj : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ ∈ N :=
    hN.conj_mem _ hgN _
  have hconj_eq : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ =
      DihedralGroup.sr (i - 2) := by
    rw [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1; ring
  rw [hconj_eq] at hconj
  have hne2 : DihedralGroup.sr (i - 2) ≠ DihedralGroup.sr i := by
    intro h
    have := DihedralGroup.sr.inj h
    exact zmod_two_ne_zero hp2 (by linear_combination -this)
  have hne1 : DihedralGroup.sr (i - 2) ≠ (1 : DihedralGroup p) := by
    rw [DihedralGroup.one_def]; exact dihedral_sr_ne_r _ _
  -- Three distinct elements in N contradict Nat.card N = 2
  have h3 : ({(1 : N), ⟨DihedralGroup.sr i, hgN⟩, ⟨DihedralGroup.sr (i - 2), hconj⟩} : Finset N).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hne2 (congrArg Subtype.val h).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hg1 (congrArg Subtype.val h).symm, fun h => hne1 (congrArg Subtype.val h).symm⟩
  have hle : ({(1 : N), ⟨DihedralGroup.sr i, hgN⟩, ⟨DihedralGroup.sr (i - 2), hconj⟩} : Finset N).card ≤
      Nat.card N := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  omega

open Classical in
private lemma dihedral_unique_fixed_point {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {X : Type*} [MulAction (DihedralGroup p) X] [MulAction.IsPretransitive (DihedralGroup p) X]
    (x0 : X) (hcard : Nat.card (MulAction.stabilizer (DihedralGroup p) x0) = 2) :
    ∃! x : X, DihedralGroup.sr (0 : ZMod p) • x = x := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set S0 := MulAction.stabilizer (DihedralGroup p) x0
  have hne : ∃ g : DihedralGroup p, g ∈ S0 ∧ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : S0 = ⊥ := by
      ext g; simp only [Subgroup.mem_bot]
      exact ⟨fun hg => hall g hg, fun h => by rw [h]; exact S0.one_mem⟩
    rw [hsub, Nat.card_eq_fintype_card, Fintype.card_unique] at hcard
    omega
  obtain ⟨g, hgS0, hg1⟩ := hne
  have hord : orderOf (⟨g, hgS0⟩ : S0) ∣ 2 := by
    rw [← hcard, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  have hord_ne1 : orderOf (⟨g, hgS0⟩ : S0) ≠ 1 := by
    intro h1; rw [orderOf_eq_one_iff] at h1; exact hg1 (congrArg Subtype.val h1)
  have hord2 : orderOf (⟨g, hgS0⟩ : S0) = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hord).resolve_left hord_ne1
  have hg2 : g * g = 1 := by
    have := congrArg Subtype.val (show (⟨g, hgS0⟩ : S0) ^ 2 = 1 by rw [← hord2]; exact pow_orderOf_eq_one _)
    simpa [sq] using this
  obtain ⟨i, rfl⟩ := dihedral_order_two_is_sr hp2 hg1 hg2
  -- Choose j = i / 2 so r j * sr i * (r j)⁻¹ = sr (i - 2 * j) = sr 0!
  let j : ZMod p := (2 : ZMod p)⁻¹ * i
  have hj2 : (2 : ZMod p) * j = i := by
    dsimp only [j]
    rw [← mul_assoc, mul_inv_cancel₀ (zmod_two_ne_zero hp2), one_mul]
  let x : X := DihedralGroup.r j • x0
  have hx_fix : DihedralGroup.sr (0 : ZMod p) • x = x := by
    have hconj : DihedralGroup.sr (0 : ZMod p) * DihedralGroup.r j =
        DihedralGroup.r j * DihedralGroup.sr i := by
      rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
      congr 1; linear_combination hj2
    calc DihedralGroup.sr (0 : ZMod p) • x
        = (DihedralGroup.sr (0 : ZMod p) * DihedralGroup.r j) • x0 := (mul_smul _ _ _).symm
      _ = (DihedralGroup.r j * DihedralGroup.sr i) • x0 := by rw [hconj]
      _ = DihedralGroup.r j • (DihedralGroup.sr i • x0) := mul_smul _ _ _
      _ = DihedralGroup.r j • x0 := by rw [hgS0]
  refine ⟨x, hx_fix, ?_⟩
  -- Uniqueness: stabilizer of x has order 2 and contains 1, sr 0, hence equals {1, sr 0}
  have hSx_card : Nat.card (MulAction.stabilizer (DihedralGroup p) x) = 2 := by
    have heq : MulAction.stabilizer (DihedralGroup p) x =
        Subgroup.map (MulAut.conj (DihedralGroup.r j)).toMonoidHom S0 := by
      ext h
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      constructor
      · intro hh
        refine ⟨(DihedralGroup.r j)⁻¹ * h * DihedralGroup.r j, ?_, by group⟩
        change ((DihedralGroup.r j)⁻¹ * h * DihedralGroup.r j) • x0 = x0
        rw [mul_smul, mul_smul]
        change (DihedralGroup.r j)⁻¹ • (h • x) = x0
        rw [hh, inv_smul_smul]
      · rintro ⟨h0, hh0, rfl⟩
        change (DihedralGroup.r j * h0 * (DihedralGroup.r j)⁻¹) • (DihedralGroup.r j • x0) =
          DihedralGroup.r j • x0
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
        rw [show h0 • x0 = x0 from hh0]
    rw [heq]
    have hbij : S0 ≃ ↥(Subgroup.map (MulAut.conj (DihedralGroup.r j)).toMonoidHom S0) :=
      (Subgroup.equivMapOfInjective S0 _ (MulAut.conj (DihedralGroup.r j)).injective).toEquiv
    rw [← Nat.card_congr hbij]
    exact hcard
  have hSx_mem : ∀ h ∈ MulAction.stabilizer (DihedralGroup p) x,
      h = 1 ∨ h = DihedralGroup.sr 0 := by
    intro h hh
    by_contra hneither
    push Not at hneither
    have h1_ne : DihedralGroup.sr (0 : ZMod p) ≠ 1 := by
      rw [DihedralGroup.one_def]; exact dihedral_sr_ne_r _ _
    let Sx := MulAction.stabilizer (DihedralGroup p) x
    have hSx2 : Nat.card Sx = 2 := hSx_card
    have h3 : ({(1 : Sx), ⟨DihedralGroup.sr 0, hx_fix⟩, ⟨h, hh⟩} : Finset Sx).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro heq; exact hneither.2 (congrArg Subtype.val heq).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq => h1_ne (congrArg Subtype.val heq).symm,
               fun heq => hneither.1 (congrArg Subtype.val heq).symm⟩
    have hle : ({(1 : Sx), ⟨DihedralGroup.sr 0, hx_fix⟩, ⟨h, hh⟩} : Finset Sx).card ≤
        Nat.card Sx := by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    omega
  intro y hy
  obtain ⟨g', rfl⟩ := MulAction.exists_smul_eq (DihedralGroup p) x y
  have hconj_mem : g'⁻¹ * DihedralGroup.sr 0 * g' ∈ MulAction.stabilizer (DihedralGroup p) x := by
    change (g'⁻¹ * DihedralGroup.sr 0 * g') • x = x
    rw [mul_smul, mul_smul, hy, inv_smul_smul]
  rcases hSx_mem _ hconj_mem with h1 | hsr
  · exfalso
    have h0 : DihedralGroup.sr (0 : ZMod p) = 1 := by
      calc DihedralGroup.sr (0 : ZMod p) = g' * (g'⁻¹ * DihedralGroup.sr 0 * g') * g'⁻¹ := by group
        _ = g' * 1 * g'⁻¹ := by rw [h1]
        _ = 1 := by group
    rw [DihedralGroup.one_def] at h0
    exact dihedral_sr_ne_r _ _ h0
  · cases g' with
    | r a =>
      rw [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hsr
      have ha : (0 : ZMod p) - -a + a = 0 := DihedralGroup.sr.inj hsr
      have h2a : (2 : ZMod p) * a = 0 := by linear_combination ha
      have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left (zmod_two_ne_zero hp2)
      rw [ha0, ← DihedralGroup.one_def, one_smul]
    | sr a =>
      rw [dihedral_sr_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr] at hsr
      have ha : a - (0 - a) = 0 := DihedralGroup.sr.inj hsr
      have h2a : (2 : ZMod p) * a = 0 := by linear_combination ha
      have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left (zmod_two_ne_zero hp2)
      rw [ha0, hx_fix]

/-! ### Section 2: Finite Field Automorphism Group is Commutative -/

open Classical in
private lemma finiteField_algEquiv_comm (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Fintype F] [Fintype E] :
    ∀ σ τ : E ≃ₐ[F] E, σ * τ = τ * σ := by
  let q : ℕ := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  let r := ringChar F
  haveI : CharP F r := ringChar.charP F
  have hr : r.Prime := CharP.char_is_prime F r
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card F r
  have hq_eq : q = r ^ (k : ℕ) := by simpa [q] using hk
  haveI hcharE : CharP E r := charP_of_injective_algebraMap (algebraMap F E).injective r
  haveI : ExpChar E r := ExpChar.prime hr
  -- Construct the q-Frobenius automorphism of E over F
  have hfrob_exists : ∀ m : ℕ, ∃ f : E →+* E, ∀ x : E, f x = x ^ (r ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨RingHom.id E, fun x => by simp⟩
    | succ m ih =>
      rcases ih with ⟨f, hf⟩
      refine ⟨(frobenius E r).comp f, fun x => ?_⟩
      simp [hf, frobenius_def, ← pow_mul, pow_succ]
  obtain ⟨frobRing, hfrob_apply'⟩ := hfrob_exists (k : ℕ)
  have hfrob_apply : ∀ x : E, frobRing x = x ^ q := fun x => by
    rw [hfrob_apply', hq_eq]
  have hfrob_comm : ∀ a : F, frobRing (algebraMap F E a) = algebraMap F E a := by
    intro a
    rw [hfrob_apply, ← map_pow, FiniteField.pow_card]
  let frobAlg : E →ₐ[F] E := { frobRing with commutes' := hfrob_comm }
  have hfrob_bij : Function.Bijective frobAlg :=
    (Finite.injective_iff_bijective).mp frobAlg.toRingHom.injective
  let frob : E ≃ₐ[F] E := AlgEquiv.ofBijective frobAlg hfrob_bij
  have hfrob_pow : ∀ (d : ℕ) (x : E), (frob ^ d) x = x ^ (q ^ d) := by
    intro d
    induction d with
    | zero => intro x; simp
    | succ d ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change frob (x ^ q ^ d) = x ^ q ^ (d + 1)
      rw [show frob (x ^ q ^ d) = (x ^ q ^ d) ^ q from hfrob_apply _, ← pow_mul, pow_succ]
  -- Show Module.finrank F E ≤ orderOf frob
  have hord_ge : Module.finrank F E ≤ orderOf frob := by
    have hpos : 0 < orderOf frob := orderOf_pos frob
    let d := orderOf frob
    have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ hq_gt1 (Nat.ne_of_gt hpos)
    let P : Polynomial E := Polynomial.X ^ (q ^ d) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f => Polynomial.coeff f (q ^ d)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, if_true] at hcoeff
      have h1 : (if 1 = q ^ d then (1 : E) else 0) = 0 := if_neg (by omega)
      rw [h1, sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hroots : ∀ x : E, x ∈ P.roots := by
      intro x
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hx : (frob ^ d) x = x := by
        have h1 : frob ^ d = 1 := pow_orderOf_eq_one frob
        rw [h1]; rfl
      rw [hfrob_pow d x] at hx
      exact sub_eq_zero.mpr hx
    have hcard_le : Fintype.card E ≤ q ^ d := by
      calc Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card (fun x _ => Multiset.mem_toFinset.mpr (hroots x))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ d := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
            · rw [Polynomial.natDegree_X_pow]
            · rw [Polynomial.natDegree_X]; omega
    have hcardE : Fintype.card E = q ^ Module.finrank F E := by
      haveI : FiniteDimensional F E := Module.Finite.of_fg_top ⟨Finset.univ, by ext x; simp⟩
      simpa [q] using Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hcardE] at hcard_le
    exact (Nat.pow_le_pow_iff_right hq_gt1).mp hcard_le
  -- Finite field extension E/F is Galois, so Nat.card (E ≃ₐ[F] E) = Module.finrank F E!
  haveI : FiniteDimensional F E := Module.Finite.of_fg_top ⟨Finset.univ, by ext x; simp⟩
  haveI : Algebra.IsSeparable F E := inferInstance
  haveI : Normal F E := by
    rw [normal_iff]
    intro x
    refine ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    have hroot : Polynomial.aeval x (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial F) = 0 := by
      simp [FiniteField.pow_card]
    have hdvd : minpoly F x ∣ (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial F) :=
      minpoly.dvd F x hroot
    have hgt1E : 1 < Fintype.card E := Fintype.one_lt_card
    have hQ_eq : (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E) =
        ∏ a : E, (Polynomial.X - Polynomial.C a) := by
      let Q : Polynomial E := Polynomial.X ^ Fintype.card E - Polynomial.X
      let P : Polynomial E := ∏ a : E, (Polynomial.X - Polynomial.C a)
      have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
      have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hgt1E)
      have hPdvdQ : P ∣ Q := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a _ b _ hab
          refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
          have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
          calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
                -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
              = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by rw [map_sub]; ring
            _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := Polynomial.C_mul.symm
            _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
        · intro a _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          simp [Q, FiniteField.pow_card]
      have hP_deg : P.natDegree = Fintype.card E := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
        simp
      have hQ_deg : Q.natDegree ≤ Fintype.card E := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_X]; omega
      rcases hPdvdQ with ⟨R, hR⟩
      have hR_ne : R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hR; exact hQ_monic.ne_zero hR
      have hR_deg : R.natDegree = 0 := by
        have h := Polynomial.natDegree_mul hP_monic.ne_zero hR_ne
        rw [← hR, hP_deg] at h; omega
      have hR_lc : R.leadingCoeff = 1 := by
        have h := Polynomial.leadingCoeff_mul P R
        rw [← hR, hQ_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at h
        exact h.symm
      have hR_one : R = 1 := by
        have h0 : R.coeff 0 = 1 := by rw [← hR_lc, Polynomial.leadingCoeff, hR_deg]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, h0, map_one]
      exact hR.trans (by rw [hR_one, mul_one])
    have hsplits_big : ((Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial F).map (algebraMap F E)).Splits := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hQ_eq]
      exact Polynomial.Splits.prod (fun a _ => Polynomial.Splits.X_sub_C a)
    exact Polynomial.Splits.of_dvd hsplits_big (by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
      intro h0
      have hcoeff := congrArg (fun f => Polynomial.coeff f (Fintype.card E)) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, if_true] at hcoeff
      have h1 : (if 1 = Fintype.card E then (1 : E) else 0) = 0 := if_neg (by omega)
      rw [h1, sub_zero] at hcoeff
      exact one_ne_zero hcoeff) (Polynomial.map_dvd (algebraMap F E) hdvd)
  haveI : IsGalois F E := ⟨⟩
  have hcard_aut_eq : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  -- Therefore Subgroup.zpowers frob = ⊤!
  have htop : Subgroup.zpowers frob = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hle : Nat.card (Subgroup.zpowers frob) ≤ Nat.card (E ≃ₐ[F] E) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_zpowers] at hle ⊢
    omega
  intro σ τ
  have hσ : σ ∈ Subgroup.zpowers frob := by rw [htop]; trivial
  have hτ : τ ∈ Subgroup.zpowers frob := by rw [htop]; trivial
  rcases Subgroup.mem_zpowers_iff.mp hσ with ⟨a, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨b, rfl⟩
  rw [← zpow_add, add_comm, zpow_add]

private lemma finiteField_ringEquiv_comm (E : Type*) [Field E] [Fintype E] :
    ∀ σ τ : E ≃+* E, σ * τ = τ * σ := by
  let r := ringChar E
  haveI : CharP E r := ringChar.charP E
  have hr : r.Prime := CharP.char_is_prime E r
  haveI : Fact r.Prime := ⟨hr⟩
  letI : Algebra (ZMod r) E := ZMod.algebra E r
  intro σ τ
  let σA : E ≃ₐ[ZMod r] E :=
    { σ with
      commutes' := fun a => by
        rw [← ZMod.natCast_zmod_val a, map_natCast]
        change σ (a.val : E) = (a.val : E)
        exact map_natCast σ a.val }
  let τA : E ≃ₐ[ZMod r] E :=
    { τ with
      commutes' := fun a => by
        rw [← ZMod.natCast_zmod_val a, map_natCast]
        change τ (a.val : E) = (a.val : E)
        exact map_natCast τ a.val }
  have h := finiteField_algEquiv_comm (ZMod r) E σA τA
  ext x
  exact congrFun (congrArg DFunLike.coe h) x

/-! ### Section 3: Ideal-Count Arithmetic Function, Multiplicativity, and Convergence -/

private noncomputable def idealCountNat (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = n }

private noncomputable def idealCount (F : Type*) [Field F] [NumberField F] : ArithmeticFunction ℂ where
  toFun n := (idealCountNat F n : ℂ)
  map_zero' := by simp [idealCountNat]

private lemma dedekindZeta_eq_LSeries_idealCount (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    dedekindZeta F s = LSeries (fun n => idealCount F n) s := by
  unfold dedekindZeta
  apply LSeries_congr
  intro n hn
  simp [idealCount, idealCountNat, hn]

private lemma idealCountNat_one (F : Type*) [Field F] [NumberField F] :
    idealCountNat F 1 = 1 := by
  simp only [idealCountNat, one_ne_zero, ↓reduceIte]
  haveI : Unique { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = 1 } :=
    { default := ⟨⊤, by simp⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  exact Nat.card_unique

private lemma idealCountNat_mul_coprime (F : Type*) [Field F] [NumberField F]
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    idealCountNat F (m * n) = idealCountNat F m * idealCountNat F n := by
  by_cases hm : m = 0
  · subst hm; simp [idealCountNat]
  by_cases hn : n = 0
  · subst hn; simp [idealCountNat]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [idealCountNat, hm, hn, hmn, ↓reduceIte]
  -- Coprimality of span {m} and span {n} in RingOfIntegers F
  have hspan_cop : Ideal.span {(m : RingOfIntegers F)} ⊔ Ideal.span {(n : RingOfIntegers F)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hbez := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hbez
    have h1 : ((1 : ℤ) : RingOfIntegers F) = ((m : ℤ) : RingOfIntegers F) * (Nat.gcdA m n : RingOfIntegers F) +
        ((n : ℤ) : RingOfIntegers F) * (Nat.gcdB m n : RingOfIntegers F) := by
      exact_mod_cast hbez
    rw [Int.cast_one] at h1
    rw [h1]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [Ideal.mem_span_singleton]; exact ⟨Nat.gcdA m n, by simp⟩
    · rw [Ideal.mem_span_singleton]; exact ⟨Nat.gcdB m n, by simp⟩
  have hmul_mono : ∀ A B C D : Ideal (RingOfIntegers F), A ≤ B → C ≤ D → A * C ≤ B * D :=
    fun _ _ _ _ hAB hCD => Ideal.mul_le.mpr fun _ ha _ hc => Ideal.mul_mem_mul (hAB ha) (hCD hc)
  have hspan_absNorm_dvd : ∀ (k : ℕ) (I : Ideal (RingOfIntegers F)),
      (k : RingOfIntegers F) ∈ I → Ideal.absNorm I ∣ k ^ Module.finrank ℚ F := by
    intro k I hk
    have hle : Ideal.span {(k : RingOfIntegers F)} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hk
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {(k : RingOfIntegers F)}) :=
      Ideal.absNorm_dvd_absNorm_of_le hle
    have hnorm : Ideal.absNorm (Ideal.span {(k : RingOfIntegers F)}) = k ^ Module.finrank ℚ F := by
      rw [Ideal.absNorm_span_singleton]
      have halg : (k : RingOfIntegers F) = algebraMap ℤ (RingOfIntegers F) (k : ℤ) := by simp
      rw [halg, Algebra.norm_algebraMap]
      have hrank : Module.finrank ℤ (RingOfIntegers F) = Module.finrank ℚ F := RingOfIntegers.rank F
      rw [hrank, Int.natAbs_pow, Int.natAbs_natCast]
    rwa [hnorm] at hdvd
  -- Build bijection {I // absNorm I = m} × {J // absNorm J = n} ≃ {K // absNorm K = m * n}
  have hK_split : ∀ K : Ideal (RingOfIntegers F), Ideal.absNorm K = m * n →
      (K ⊔ Ideal.span {(m : RingOfIntegers F)}) * (K ⊔ Ideal.span {(n : RingOfIntegers F)}) = K := by
    intro K hK
    set I := K ⊔ Ideal.span {(m : RingOfIntegers F)}
    set J := K ⊔ Ideal.span {(n : RingOfIntegers F)}
    have hIJ_top : I ⊔ J = ⊤ := by
      rw [eq_top_iff, ← hspan_cop]; exact sup_le_sup le_sup_right le_sup_right
    apply le_antisymm
    · rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      have hmem := Ideal.absNorm_mem K; rw [hK, Nat.cast_mul] at hmem; exact hmem
    · calc K = K * ⊤ := (Ideal.mul_top K).symm
        _ = K * (I ⊔ J) := by rw [hIJ_top]
        _ = K * I ⊔ K * J := Ideal.mul_sup _ _ _
        _ ≤ I * J := sup_le (by rw [mul_comm]; exact hmul_mono _ _ _ _ le_rfl le_sup_left)
            (hmul_mono _ _ _ _ le_sup_left le_rfl)
  have hK_norms : ∀ K : Ideal (RingOfIntegers F), Ideal.absNorm K = m * n →
      Ideal.absNorm (K ⊔ Ideal.span {(m : RingOfIntegers F)}) = m ∧
      Ideal.absNorm (K ⊔ Ideal.span {(n : RingOfIntegers F)}) = n := by
    intro K hK
    set I := K ⊔ Ideal.span {(m : RingOfIntegers F)}
    set J := K ⊔ Ideal.span {(n : RingOfIntegers F)}
    have hnorm_prod : Ideal.absNorm I * Ideal.absNorm J = m * n := by
      rw [← map_mul, hK_split K hK, hK]
    have hI_cop : Nat.Coprime (Ideal.absNorm I) n :=
      (hcop.pow_left _).coprime_dvd_left (hspan_absNorm_dvd m I (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hJ_cop : Nat.Coprime (Ideal.absNorm J) m :=
      (hcop.symm.pow_left _).coprime_dvd_left (hspan_absNorm_dvd n J (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hI_eq : Ideal.absNorm I = m :=
      Nat.dvd_antisymm (hI_cop.dvd_of_dvd_mul_right ⟨Ideal.absNorm J, hnorm_prod.symm⟩)
        (hJ_cop.symm.dvd_of_dvd_mul_right ⟨n, by linarith⟩)
    have hJ_eq : Ideal.absNorm J = n := by
      rw [hI_eq] at hnorm_prod
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hnorm_prod
    exact ⟨hI_eq, hJ_eq⟩
  have hleft : ∀ (I J : Ideal (RingOfIntegers F)), Ideal.absNorm I = m → Ideal.absNorm J = n →
      I * J ⊔ Ideal.span {(m : RingOfIntegers F)} = I ∧ I * J ⊔ Ideal.span {(n : RingOfIntegers F)} = J := by
    intro I J hI hJ
    have hIm : Ideal.span {(m : RingOfIntegers F)} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr (hI ▸ Ideal.absNorm_mem I)
    have hJn : Ideal.span {(n : RingOfIntegers F)} ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr (hJ ▸ Ideal.absNorm_mem J)
    constructor
    · apply le_antisymm (sup_le Ideal.mul_le_left hIm)
      have htop1 : J ⊔ Ideal.span {(m : RingOfIntegers F)} = ⊤ := by
        rw [eq_top_iff, ← hspan_cop, sup_comm]; exact sup_le_sup hJn le_rfl
      calc I = I * ⊤ := (Ideal.mul_top I).symm
        _ = I * (J ⊔ Ideal.span {(m : RingOfIntegers F)}) := by rw [htop1]
        _ = I * J ⊔ I * Ideal.span {(m : RingOfIntegers F)} := Ideal.mul_sup _ _ _
        _ ≤ I * J ⊔ Ideal.span {(m : RingOfIntegers F)} := sup_le_sup le_rfl Ideal.mul_le_right
    · apply le_antisymm (sup_le Ideal.mul_le_right hJn)
      have htop2 : I ⊔ Ideal.span {(n : RingOfIntegers F)} = ⊤ := by
        rw [eq_top_iff, ← hspan_cop]; exact sup_le_sup hIm le_rfl
      calc J = ⊤ * J := (Ideal.top_mul J).symm
        _ = (I ⊔ Ideal.span {(n : RingOfIntegers F)}) * J := by rw [htop2]
        _ = I * J ⊔ Ideal.span {(n : RingOfIntegers F)} * J := Ideal.sup_mul _ _ _
        _ ≤ I * J ⊔ Ideal.span {(n : RingOfIntegers F)} := sup_le_sup le_rfl Ideal.mul_le_left
  let heq : { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = m } × { J : Ideal (RingOfIntegers F) // Ideal.absNorm J = n } ≃
      { K : Ideal (RingOfIntegers F) // Ideal.absNorm K = m * n } :=
    { toFun := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => ⟨I * J, by rw [map_mul, hI, hJ]⟩
      invFun := fun ⟨K, hK⟩ =>
        (⟨K ⊔ Ideal.span {(m : RingOfIntegers F)}, (hK_norms K hK).1⟩,
         ⟨K ⊔ Ideal.span {(n : RingOfIntegers F)}, (hK_norms K hK).2⟩)
      left_inv := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ =>
        Prod.ext (Subtype.ext (hleft I J hI hJ).1) (Subtype.ext (hleft I J hI hJ).2)
      right_inv := fun ⟨K, hK⟩ => Subtype.ext (hK_split K hK) }
  rw [← Nat.card_prod]
  exact Nat.card_congr heq.symm

private lemma idealCount_isMultiplicative (F : Type*) [Field F] [NumberField F] :
    (idealCount F).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [idealCount, idealCountNat_one]
  · intro m n hcop
    simp only [idealCount, ArithmeticFunction.coe_mk]
    rw [idealCountNat_mul_coprime F hcop, Nat.cast_mul]

private lemma abscissaOfAbsConv_idealCount_le_one (F : Type*) [Field F] [NumberField F] :
    LSeries.abscissaOfAbsConv (fun n => idealCount F n) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  -- Bound cumulative count of ideals with norm ≤ X by C * X from tendsto_norm_le_div_atTop
  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop F
  rw [← NumberField.dedekindZeta_residue_def] at htend
  set R := dedekindZeta_residue F
  have hev := (tendsto_order.mp htend).2 (R + 1) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 1 (Nat.ceil X0)
  have hfin_eq : ∀ n : ℕ, Finite { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = n } := fun n => by
    by_cases hn : n = 0
    · haveI : Subsingleton { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = n } := ⟨fun ⟨I, hI⟩ ⟨J, hJ⟩ => by
        rw [hn, Ideal.absNorm_eq_zero_iff] at hI hJ; exact Subtype.ext (hI.trans hJ.symm)⟩
      infer_instance
    · exact Ideal.finite_setOf_absNorm_eq n
  have hfin_le : ∀ N : ℕ, Finite { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } := by
    intro N
    let hsub : { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } →
        Σ k : Fin (N + 1), { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = k.val } :=
      fun ⟨I, hI⟩ => ⟨⟨Ideal.absNorm I, by exact_mod_cast (show (Ideal.absNorm I : ℝ) < N + 1 by linarith)⟩, ⟨I, rfl⟩⟩
    have hinj : Function.Injective hsub := fun ⟨I1, hI1⟩ ⟨I2, hI2⟩ h =>
      Subtype.ext (by simpa [hsub] using congrArg (fun x => x.2.1) h)
    haveI : ∀ k : Fin (N + 1), Finite { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = k.val } := fun k => hfin_eq k.val
    exact Finite.of_injective hsub hinj
  let C : ℝ := max (R + 1) (Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N0 : ℝ) } : ℝ)
  have hC_pos : 0 ≤ C := le_trans (le_of_lt (by linarith [dedekindZeta_residue_pos F])) (le_max_left _ _)
  have hbound_cum : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, idealCountNat F n : ℝ) ≤ C * (N : ℝ) := by
    intro N hN
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, idealCountNat F n ≤
        Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } := by
      haveI := hfin_le N
      haveI : ∀ a : Finset.Icc 1 N, Finite { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = a.val } :=
        fun a => hfin_eq a.val
      have hcard_eq : (∑ n ∈ Finset.Icc 1 N, idealCountNat F n) =
          Nat.card (Σ n : Finset.Icc 1 N, { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = n.val }) := by
        rw [Nat.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 N) (fun n => Nat.card { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = n })]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
        simp [idealCountNat, hn0]
      rw [hcard_eq]
      refine Nat.card_le_card_of_injective
        (fun x => ⟨x.2.1, by
          have hn := (Finset.mem_Icc.mp x.1.property).2
          rw [x.2.2]; exact_mod_cast hn⟩) ?_
      intro ⟨⟨n1, _⟩, ⟨I1, hI1⟩⟩ ⟨⟨n2, _⟩, ⟨I2, hI2⟩⟩ hEq
      have hI : I1 = I2 := congrArg Subtype.val hEq
      subst hI
      have hn : n1 = n2 := hI1.symm.trans hI2
      subst hn; rfl
    have hcard_bound : (Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } : ℝ) ≤ C * (N : ℝ) := by
      by_cases hbig : X0 ≤ (N : ℝ)
      · have hlt := hX0 (N : ℝ) hbig
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } : ℝ) ≤ (R + 1) * (N : ℝ) :=
          le_of_lt ((div_lt_iff₀ hNpos).mp hlt)
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hNpos))
      · have hleN0 : N ≤ N0 := by
          have : (N : ℝ) ≤ (Nat.ceil X0 : ℝ) := le_trans (le_of_not_ge hbig) (Nat.le_ceil X0)
          have : N ≤ Nat.ceil X0 := by exact_mod_cast this
          exact le_trans this (le_max_right _ _)
        haveI := hfin_le N0
        have hmono : Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } ≤
            Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N0 : ℝ) } := by
          refine Nat.card_le_card_of_injective
            (fun x => ⟨x.1, le_trans x.2 (by exact_mod_cast hleN0)⟩) ?_
          intro x1 x2 h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
        have h1 : (Nat.card { I : Ideal (RingOfIntegers F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ) } : ℝ) ≤ C :=
          le_trans (by exact_mod_cast hmono) (le_max_right _ _)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
    exact le_trans (by exact_mod_cast hsum_le) hcard_bound
  -- Show LSeriesSummable (idealCount F) y via dyadic blocks
  unfold LSeriesSummable
  rw [← summable_norm_iff]
  have hdyad_sum : Summable (fun k : ℕ => (2 * C) * ((2 : ℝ) ^ (1 - y)) ^ k) := by
    refine Summable.mul_left (2 * C) (summable_geometric_of_lt_one (by positivity) ?_)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum_bound : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖ ≤
        ∑' k : ℕ, (2 * C) * ((2 : ℝ) ^ (1 - y)) ^ k := by
    intro s
    let K : ℕ := (s.sup id) + 1
    have hsub : s ⊆ Finset.range (2 ^ K) := by
      intro n hn
      rw [Finset.mem_range]
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      have hlt : n < K := by omega
      exact lt_of_lt_of_le hlt (Nat.le_of_lt (Nat.lt_two_pow_self))
    calc ∑ n ∈ s, ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖
        ≤ ∑ n ∈ Finset.range (2 ^ K), ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖ := by
          induction K with
          | zero => simp [LSeries.term]
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih]
            have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
            have hunion : Finset.range (2 ^ (m + 1)) = Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
              ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
              have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            rw [hunion, Finset.sum_union hdisj]
      _ ≤ ∑ k ∈ Finset.range K, (2 * C) * ((2 : ℝ) ^ (1 - y)) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hblock : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖ ≤
                (idealCountNat F n : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ y := by
            intro n hn
            rw [Finset.mem_Ico] at hn
            have hn0 : n ≠ 0 := by have : 0 < 2 ^ k := pow_pos (by omega) k; omega
            rw [LSeries.term_of_ne_zero hn0, norm_div]
            have hnum : ‖idealCount F n‖ = (idealCountNat F n : ℝ) := by
              simp [idealCount]
            have hden : ‖(n : ℂ) ^ (y : ℂ)‖ = (n : ℝ) ^ y := by
              rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]; simp
            rw [hnum, hden]
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by positivity) y) ?_
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.1) (by linarith)
          calc ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖LSeries.term (fun n => idealCount F n) (y : ℂ) n‖
              ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (idealCountNat F n : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ y :=
                Finset.sum_le_sum hblock
            _ = (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (idealCountNat F n : ℝ)) / ((2 ^ k : ℕ) : ℝ) ^ y := by
                rw [Finset.sum_div]
            _ ≤ (∑ n ∈ Finset.Icc 1 (2 ^ (k + 1)), (idealCountNat F n : ℝ)) / ((2 ^ k : ℕ) : ℝ) ^ y := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
                intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]
                have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
                omega
            _ ≤ (C * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) ^ y := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                have h1 := hbound_cum (2 ^ (k + 1)) (Nat.one_le_pow _ 2 (by omega))
                simpa [Nat.cast_sum] using h1
            _ = (2 * C) * ((2 : ℝ) ^ (1 - y)) ^ k := by
                push_cast
                rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - y)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    show (1 - y) * (k : ℝ) = (k : ℝ) - (k : ℝ) * y by ring,
                    Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
                ring
      _ ≤ ∑' k : ℕ, (2 * C) * ((2 : ℝ) ^ (1 - y)) ^ k :=
          hdyad_sum.sum_le_tsum (Finset.range K) (fun k _ => by positivity)
  exact summable_of_sum_le (fun n => norm_nonneg _) hsum_bound

private noncomputable def ringOfIntegersRatEquiv : RingOfIntegers ℚ ≃+* ℤ :=
  (RingEquiv.ofBijective (algebraMap ℤ (RingOfIntegers ℚ))
    ⟨FaithfulSMul.algebraMap_injective ℤ (RingOfIntegers ℚ), fun x => by
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp x.2
      exact ⟨z, Subtype.ext hz⟩⟩).symm

private lemma dedekindZeta_residue_rat : dedekindZeta_residue ℚ = 1 := by
  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop ℚ
  -- Show for s ≥ 1, Nat.card {I : Ideal (RingOfIntegers ℚ) // (Ideal.absNorm I : ℝ) ≤ s} = ⌊s⌋₊ + 1
  -- (including ⊥ of norm 0 and span {n} for 1 ≤ n ≤ ⌊s⌋₊)
  have hcount : ∀ s : ℝ, 1 ≤ s →
      Nat.card { I : Ideal (RingOfIntegers ℚ) // (Ideal.absNorm I : ℝ) ≤ s } = Nat.floor s + 1 := by
    intro s hs
    let e : RingOfIntegers ℚ ≃+* ℤ := ringOfIntegersRatEquiv
    have hbij : { I : Ideal (RingOfIntegers ℚ) // (Ideal.absNorm I : ℝ) ≤ s } ≃ Fin (Nat.floor s + 1) :=
      { toFun := fun ⟨I, hI⟩ => ⟨Ideal.absNorm I, by
          have : Ideal.absNorm I ≤ Nat.floor s := Nat.le_floor hI
          omega⟩
        invFun := fun k => ⟨Ideal.span {((k.val : ℤ) : RingOfIntegers ℚ)}, by
          have hnorm : Ideal.absNorm (Ideal.span {((k.val : ℤ) : RingOfIntegers ℚ)}) = k.val := by
            rw [Ideal.absNorm_span_singleton]
            have halg : ((k.val : ℤ) : RingOfIntegers ℚ) = algebraMap ℤ (RingOfIntegers ℚ) (k.val : ℤ) := by simp
            rw [halg, Algebra.norm_algebraMap, RingOfIntegers.rank ℚ, Module.finrank_self,
                pow_one, Int.natAbs_natCast]
          rw [hnorm]
          exact le_trans (by exact_mod_cast (show k.val ≤ Nat.floor s by omega)) (Nat.floor_le (by linarith))⟩
        left_inv := fun ⟨I, _⟩ => by
          apply Subtype.ext
          dsimp only
          -- Every ideal in RingOfIntegers ℚ is generated by its absNorm!
          let J : Ideal ℤ := I.map e.toRingHom
          obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
          have hI_eq : I = Ideal.span {(e.symm a : RingOfIntegers ℚ)} := by
            have h1 : I = J.map e.symm.toRingHom := by
              simp [J, Ideal.map_map]
            rw [h1, ha, Ideal.map_span, Set.image_singleton]; rfl
          have habs : Ideal.absNorm I = a.natAbs := by
            rw [hI_eq, Ideal.absNorm_span_singleton]
            have heq : e.symm a = algebraMap ℤ (RingOfIntegers ℚ) a := by
              apply e.injective
              rw [e.apply_symm_apply]
              simp
            rw [heq, Algebra.norm_algebraMap, RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]
          rw [habs, hI_eq]
          have hcast : ((a.natAbs : ℤ) : RingOfIntegers ℚ) = e.symm (a.natAbs : ℤ) := by
            apply e.injective; rw [e.apply_symm_apply]; simp
          rw [hcast]
          rcases Int.natAbs_eq a with hpos | hneg
          · rw [← hpos]
          · have hneg' : (a.natAbs : ℤ) = -a := by linarith
            rw [hneg', map_neg, Ideal.span_singleton_neg]
        right_inv := fun k => by
          apply Fin.ext
          dsimp only
          rw [Ideal.absNorm_span_singleton]
          have halg : ((k.val : ℤ) : RingOfIntegers ℚ) = algebraMap ℤ (RingOfIntegers ℚ) (k.val : ℤ) := by simp
          rw [halg, Algebra.norm_algebraMap, RingOfIntegers.rank ℚ, Module.finrank_self,
              pow_one, Int.natAbs_natCast] }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htend1 : Tendsto (fun s : ℝ => (Nat.card { I : Ideal (RingOfIntegers ℚ) // (Ideal.absNorm I : ℝ) ≤ s } : ℝ) / s)
      atTop (𝓝 1) := by
    have hfloor : Tendsto (fun s : ℝ => ((Nat.floor s + 1 : ℕ) : ℝ) / s) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun s : ℝ => 1 + 1 / s) atTop (𝓝 1) by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
        rw [le_div_iff₀ (by linarith), one_mul]
        push_cast; linarith [Nat.lt_floor_add_one s]
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
        have hpos : 0 < s := by linarith
        rw [div_le_iff₀ hpos]
        push_cast
        have h1 : (1 + 1 / s) * s = s + 1 := by field_simp [ne_of_gt hpos]
        rw [h1]; linarith [Nat.floor_le (le_of_lt hpos)]
    refine hfloor.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    rw [hcount s hs]
  exact tendsto_nhds_unique htend htend1

/-! ### Section 4: Local Prime-Power Generating Series in `PowerSeries ℤ` -/

private def geomPS (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if d ∣ m then 1 else 0

private lemma one_sub_X_pow_mul_geomPS {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * geomPS d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  by_cases hm : m < d
  · rw [PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hm), sub_zero]
    simp only [geomPS, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0, if_neg]
      intro hdvd; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) (not_le.mpr hm)
  · have hge : d ≤ m := le_of_not_gt hm
    have hm0 : m ≠ 0 := by omega
    rw [if_neg hm0, PowerSeries.coeff_X_pow_mul', if_pos hge]
    simp only [geomPS, PowerSeries.coeff_mk]
    have hdvd_iff : d ∣ m ↔ d ∣ m - d := by
      constructor
      · intro h; exact (Nat.dvd_sub_iff_left hge (dvd_refl d)).mpr h
      · intro ⟨k, hk⟩; exact ⟨k + 1, by rw [mul_add, mul_one]; omega⟩
    by_cases h : d ∣ m
    · rw [if_pos h, if_pos (hdvd_iff.mp h), sub_self]
    · rw [if_neg h, if_neg (mt hdvd_iff.mpr h), sub_self]

private lemma coeff_prod_geomPS {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ)
    (hw : ∀ a ∈ S, 0 < w a) (m : ℕ) :
    PowerSeries.coeff m (∏ a ∈ S, geomPS (w a)) =
      ((Finset.univ.filter (fun v : S → Fin (m + 1) => ∑ a : S, (v a).val * w a.val = m)).card : ℤ) := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      have hcard : (Finset.univ.filter (fun v : (∅ : Finset α) → Fin 1 =>
          ∑ a : (∅ : Finset α), (v a).val * w a.val = 0)).card = 1 := by
        simp
      simp [hcard]
    · have hcard : (Finset.univ.filter (fun v : (∅ : Finset α) → Fin (m + 1) =>
          ∑ a : (∅ : Finset α), (v a).val * w a.val = m)).card = 0 := by
        simp [Ne.symm hm]
      simp [hm, Ne.symm hm]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    have hwa : 0 < w a := hw a (Finset.mem_insert_self a T)
    have hwT : ∀ b ∈ T, 0 < w b := fun b hb => hw b (Finset.mem_insert_of_mem hb)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        PowerSeries.coeff x (geomPS (w a)) * PowerSeries.coeff y (∏ b ∈ T, geomPS (w b)))]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k (geomPS (w a)) * PowerSeries.coeff (m - k) (∏ b ∈ T, geomPS (w b)) =
        ∑ k ∈ Finset.range (m + 1) with w a ∣ k,
          ((Finset.univ.filter (fun v : T → Fin (m - k + 1) =>
            ∑ b : T, (v b).val * w b.val = m - k)).card : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : PowerSeries.coeff k (geomPS (w a)) = if w a ∣ k then 1 else 0 := PowerSeries.coeff_mk _ _
      rw [hc]
      split_ifs with hdvd
      · rw [one_mul, ih hwT (m - k)]
      · rw [zero_mul]
    rw [hsum, ← Nat.cast_sum]
    congr 1
    -- Helper: split sum over ↥(insert a T) into head `a` + tail `T`
    have hsplit : ∀ v : ↥(insert a T) → Fin (m + 1),
        ∑ x : ↥(insert a T), (v x).val * w x.val =
          (v ⟨a, Finset.mem_insert_self a T⟩).val * w a +
          ∑ b : T, (v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val * w b.val := by
      intro v
      rw [← Finset.add_sum_erase Finset.univ (fun x : ↥(insert a T) => (v x).val * w x.val)
            (Finset.mem_univ ⟨a, Finset.mem_insert_self a T⟩)]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left
          (fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h))⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => Subtype.ext (congrArg (fun y : T => y.val) hEq))
        (fun b _ => ⟨⟨b.val, Finset.mem_insert_of_mem b.property⟩,
          Finset.mem_erase.mpr ⟨fun h => ha (by
            have hba : b.val = a := congrArg Subtype.val h
            rw [← hba]; exact b.property), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    -- Bijection between Σ k (with w a ∣ k), {v : T → Fin (m - k + 1) | sum = m - k} and
    -- {v : insert a T → Fin (m + 1) | sum = m}
    symm
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun v : ↥(insert a T) → Fin (m + 1) => (v ⟨a, Finset.mem_insert_self a T⟩).val * w a)
      (t := (Finset.range (m + 1)).filter (fun k => w a ∣ k))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨q, hq⟩
      refine Finset.card_bij
        (fun v hv => fun b : T =>
          (⟨(v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val, by
            rw [Finset.mem_filter] at hv
            have htot := (Finset.mem_filter.mp hv.1).2
            have hsum_split := hsplit v
            have hle : (v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val * w b.val ≤
                ∑ c : T, (v ⟨c.val, Finset.mem_insert_of_mem c.property⟩).val * w c.val :=
              Finset.single_le_sum (f := fun c : T => (v ⟨c.val, Finset.mem_insert_of_mem c.property⟩).val * w c.val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
            have hwb : 1 ≤ w b.val := hwT b.val b.property
            have hv_le : (v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val ≤
                (v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val * w b.val :=
              Nat.le_mul_of_pos_right _ hwb
            omega⟩ : Fin (m - k + 1))) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have htot := (Finset.mem_filter.mp hv.1).2
        have hsum_split := hsplit v
        dsimp only at htot hsum_split ⊢
        omega
      · intro v1 hv1 v2 hv2 hEq
        rw [Finset.mem_filter] at hv1 hv2
        funext ⟨x, hx⟩
        by_cases hxa : x = a
        · subst hxa
          apply Fin.ext
          have : (v1 ⟨x, hx⟩).val * w x = (v2 ⟨x, hx⟩).val * w x := hv1.2.trans hv2.2.symm
          exact Nat.eq_of_mul_eq_mul_right hwa this
        · have hxT : x ∈ T := (Finset.mem_insert.mp hx).resolve_left hxa
          have h := congrArg Fin.val (congrFun hEq ⟨x, hxT⟩)
          exact Fin.ext h
      · intro u hu
        rw [Finset.mem_filter] at hu
        have hq_le : q ≤ m := by
          have : q ≤ w a * q := Nat.le_mul_of_pos_left q hwa
          omega
        let v : ↥(insert a T) → Fin (m + 1) := fun ⟨x, hx⟩ =>
          if hxa : x = a then ⟨q, by omega⟩
          else ⟨(u ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩).val, by
            have := (u ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩).isLt; omega⟩
        refine ⟨v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hsplit v]
            have h1 : (v ⟨a, Finset.mem_insert_self a T⟩).val * w a = k := by
              simp only [v, dif_pos rfl]; rw [mul_comm, ← hq]
            have h2 : ∑ b : T, (v ⟨b.val, Finset.mem_insert_of_mem b.property⟩).val * w b.val =
                ∑ b : T, (u b).val * w b.val := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hne : b.val ≠ a := fun h => ha (h ▸ b.property)
              simp [v, hne]
            rw [h1, h2, hu.2]; omega
          · simp only [v, dif_pos rfl]; rw [mul_comm, ← hq]
        · funext b
          have hne : b.val ≠ a := fun h => ha (h ▸ b.property)
          apply Fin.ext; simp [v, hne]
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hv ⊢
      refine ⟨?_, dvd_mul_left _ _⟩
      have hle : (v ⟨a, Finset.mem_insert_self a T⟩).val * w a ≤
          ∑ x : ↥(insert a T), (v x).val * w x.val :=
        Finset.single_le_sum (f := fun x : ↥(insert a T) => (v x).val * w x.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨a, Finset.mem_insert_self a T⟩ : ↥(insert a T)))
      omega

private lemma ne_bot_of_mem_primesOver_span {F : Type*} [Field F] [NumberField F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal (RingOfIntegers F)}
    (hP : P ∈ (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers F)) : P ≠ ⊥ := by
  haveI : P.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) := hP.2
  intro hbot
  have hmem : (ℓ : ℤ) ∈ P.comap (algebraMap ℤ (RingOfIntegers F)) := by
    rw [← Ideal.under_def, ← Ideal.LiesOver.over (P := P) (p := (Ideal.span {(ℓ : ℤ)} : Ideal ℤ))]
    exact Ideal.mem_span_singleton_self _
  rw [hbot, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (RingOfIntegers F)),
      Ideal.mem_bot] at hmem
  exact hℓ.ne_zero (Int.natCast_eq_zero.mp hmem)

private noncomputable def primesFinset (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) (hℓ : ℓ.Prime) : Finset (Ideal (RingOfIntegers F)) :=
  haveI : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hℓ)
  haveI : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
  (Set.toFinite ((Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers F))).toFinset

private lemma mem_primesFinset {F : Type*} [Field F] [NumberField F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal (RingOfIntegers F)} :
    P ∈ primesFinset F ℓ hℓ ↔ P ∈ (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers F) := by
  unfold primesFinset
  exact Set.Finite.mem_toFinset _

private lemma card_primesFinset (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (primesFinset F ℓ hℓ).card = ((Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers F)).ncard := by
  unfold primesFinset
  exact (Set.ncard_eq_toFinset_card _ _).symm

private noncomputable def quotientEquivResidueField {R : Type*} [CommRing R]
    (M : Ideal R) [M.IsMaximal] : (R ⧸ M) ≃+* M.ResidueField := by
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  have hinj : Function.Injective (algebraMap (R ⧸ M) M.ResidueField) :=
    (algebraMap (R ⧸ M) M.ResidueField).injective
  have hsurj : Function.Surjective (algebraMap (R ⧸ M) M.ResidueField) := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
    have hs0 : (Ideal.Quotient.mk M (s : R) : R ⧸ M) ≠ 0 := by
      intro h0; exact s.property (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk M (s : R))⁻¹
    have hst : (s : R) * t - 1 ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ht]
      have hmul1 : (Ideal.Quotient.mk M (s : R) : R ⧸ M) * (Ideal.Quotient.mk M (s : R))⁻¹ = 1 :=
        mul_inv_cancel₀ hs0
      rw [hmul1, sub_self]
    refine ⟨Ideal.Quotient.mk M (a * t), ?_⟩
    have h1 : algebraMap (R ⧸ M) M.ResidueField (Ideal.Quotient.mk M (a * t)) =
        IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (a * t)) := rfl
    rw [h1]
    have hinv : IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (s : R)) *
        IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) t) = 1 := by
      rw [← map_mul, ← map_mul]
      have hmem : algebraMap R (Localization.AtPrime M) ((s : R) * t - 1) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime M) := by
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ M]; exact hst
      have hzero : IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) ((s : R) * t - 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa [map_sub, sub_eq_zero] using hzero
    have hmul : IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (s : R)) *
        IsLocalRing.residue (Localization.AtPrime M) (IsLocalization.mk' (Localization.AtPrime M) a s) =
        IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) a) := by
      rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    have hs_ne : IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (s : R)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    apply mul_left_cancel₀ hs_ne
    rw [hmul, map_mul, map_mul]
    calc IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (s : R)) *
          (IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) a) *
           IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) t))
        = IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) a) *
          (IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) (s : R)) *
           IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) t)) := by ring
      _ = IsLocalRing.residue (Localization.AtPrime M) (algebraMap R (Localization.AtPrime M) a) := by
          rw [hinv, mul_one]
  exact RingEquiv.ofBijective (algebraMap (R ⧸ M) M.ResidueField) ⟨hinj, hsurj⟩

private lemma finrank_pos_of_fintype {K V : Type*} [DivisionRing K] [AddCommGroup V]
    (inst : Module K V) [Fintype K] [Fintype V] [Nontrivial V] :
    0 < @Module.finrank K V _ _ inst := by
  letI : Module K V := inst
  haveI : Module.Finite K V :=
    Module.Finite.of_fg_top ⟨Finset.univ, eq_top_iff.mpr fun x _ => Submodule.subset_span (Finset.mem_univ x)⟩
  exact Module.finrank_pos

private lemma card_eq_pow_finrank_of_fintype {K V : Type*} [DivisionRing K] [AddCommGroup V]
    (inst : Module K V) [Fintype K] [Fintype V] :
    Fintype.card V = Fintype.card K ^ @Module.finrank K V _ _ inst := by
  letI : Module K V := inst
  haveI : Module.Finite K V :=
    Module.Finite.of_fg_top ⟨Finset.univ, eq_top_iff.mpr fun x _ => Submodule.subset_span (Finset.mem_univ x)⟩
  exact Module.card_eq_pow_finrank

private lemma inertiaDeg_and_absNorm_of_liesOver_span (F : Type*) [Field F] [NumberField F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal (RingOfIntegers F)}
    (hmem : P ∈ (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers F)) :
    0 < P.inertiaDeg ℤ ∧ Ideal.absNorm P = ℓ ^ (P.inertiaDeg ℤ) := by
  set pℤ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  haveI : pℤ.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hℓ)
  haveI : pℤ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
  haveI : P.IsPrime := hmem.1
  haveI : P.LiesOver pℤ := hmem.2
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hmem.1 (ne_bot_of_mem_primesOver_span hℓ hmem)
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have heqZ : (ℤ ⧸ pℤ) ≃+* ZMod ℓ := Int.quotientSpanNatEquivZMod ℓ
  haveI : Fintype (ℤ ⧸ pℤ) := Fintype.ofEquiv (ZMod ℓ) heqZ.symm.toEquiv
  haveI : Module.Finite ℤ ((RingOfIntegers F) ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite (ℤ ⧸ pℤ) ((RingOfIntegers F) ⧸ P) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pℤ) ((RingOfIntegers F) ⧸ P)
  haveI : Finite ((RingOfIntegers F) ⧸ P) := Module.finite_of_finite (ℤ ⧸ pℤ)
  haveI : Finite P.ResidueField := Finite.of_equiv ((RingOfIntegers F) ⧸ P) (quotientEquivResidueField P).toEquiv
  haveI : Fintype P.ResidueField := Fintype.ofFinite _
  have hunder : P.under ℤ = pℤ := (Ideal.LiesOver.over (P := P) (p := pℤ)).symm
  haveI : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
  haveI : P.LiesOver (P.under ℤ) := Ideal.over_under P
  haveI : (P.under ℤ).IsMaximal := hunder ▸ inferInstance
  have eUnder : (ℤ ⧸ pℤ) ≃+* (P.under ℤ).ResidueField :=
    (Ideal.quotEquivOfEq hunder.symm).trans (quotientEquivResidueField (P.under ℤ))
  haveI : Finite (P.under ℤ).ResidueField := Finite.of_equiv (ℤ ⧸ pℤ) eUnder.toEquiv
  haveI : Fintype (P.under ℤ).ResidueField := Fintype.ofFinite _
  have hcard_under : Nat.card (P.under ℤ).ResidueField = ℓ := by
    rw [← Nat.card_congr eUnder.toEquiv, Nat.card_congr heqZ.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hcard_P : Nat.card P.ResidueField = Ideal.absNorm P := by
    rw [← Nat.card_congr (quotientEquivResidueField P).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot]
    exact (AddSubgroup.index_eq_card P.toAddSubgroup).symm
  refine ⟨?_, ?_⟩
  · rw [Ideal.inertiaDeg, dif_pos (inferInstance : P.IsPrime)]
    exact finrank_pos_of_fintype _
  · rw [← hcard_P, ← hcard_under, Ideal.inertiaDeg, dif_pos (inferInstance : P.IsPrime),
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact card_eq_pow_finrank_of_fintype _

private lemma inertiaDeg_tower_span (M L : Type*) [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra M L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : Ideal (RingOfIntegers M)} {P : Ideal (RingOfIntegers L)}
    (hQ : Q ∈ (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers M))
    (hP : P ∈ (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).primesOver (RingOfIntegers L))
    [P.LiesOver Q] :
    Q.inertiaDeg ℤ * P.inertiaDeg (RingOfIntegers M) = P.inertiaDeg ℤ := by
  haveI : Q.IsPrime := hQ.1
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 (ne_bot_of_mem_primesOver_span hℓ hQ)
  haveI : P.IsPrime := hP.1
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hP.1 (ne_bot_of_mem_primesOver_span hℓ hP)
  have hQ_norm : Ideal.absNorm Q = ℓ ^ (Q.inertiaDeg ℤ) :=
    (inertiaDeg_and_absNorm_of_liesOver_span M hℓ hQ).2
  have hP_norm : Ideal.absNorm P = ℓ ^ (P.inertiaDeg ℤ) :=
    (inertiaDeg_and_absNorm_of_liesOver_span L hℓ hP).2
  have hQ_pos : 0 < Ideal.absNorm Q := by rw [hQ_norm]; exact pow_pos hℓ.pos _
  have hP_pos : 0 < Ideal.absNorm P := by rw [hP_norm]; exact pow_pos hℓ.pos _
  haveI : Finite ((RingOfIntegers M) ⧸ Q) := by
    have hne : Nat.card ((RingOfIntegers M) ⧸ Q.toAddSubgroup) ≠ 0 := by
      rw [← AddSubgroup.index_eq_card Q.toAddSubgroup, ← Submodule.cardQuot, ← Ideal.absNorm_apply]
      omega
    exact Nat.finite_of_card_ne_zero hne
  haveI : Finite ((RingOfIntegers L) ⧸ P) := by
    have hne : Nat.card ((RingOfIntegers L) ⧸ P.toAddSubgroup) ≠ 0 := by
      rw [← AddSubgroup.index_eq_card P.toAddSubgroup, ← Submodule.cardQuot, ← Ideal.absNorm_apply]
      omega
    exact Nat.finite_of_card_ne_zero hne
  haveI : Finite P.ResidueField := Finite.of_equiv ((RingOfIntegers L) ⧸ P) (quotientEquivResidueField P).toEquiv
  haveI : Fintype P.ResidueField := Fintype.ofFinite _
  have hunder : P.under (RingOfIntegers M) = Q := (Ideal.LiesOver.over (P := P) (p := Q)).symm
  haveI : (P.under (RingOfIntegers M)).IsPrime := Ideal.IsPrime.under (RingOfIntegers M) P
  haveI : P.LiesOver (P.under (RingOfIntegers M)) := Ideal.over_under P
  haveI : (P.under (RingOfIntegers M)).IsMaximal := hunder ▸ inferInstance
  have eUnder : ((RingOfIntegers M) ⧸ Q) ≃+* (P.under (RingOfIntegers M)).ResidueField :=
    (Ideal.quotEquivOfEq hunder.symm).trans (quotientEquivResidueField (P.under (RingOfIntegers M)))
  haveI : Finite (P.under (RingOfIntegers M)).ResidueField := Finite.of_equiv ((RingOfIntegers M) ⧸ Q) eUnder.toEquiv
  haveI : Fintype (P.under (RingOfIntegers M)).ResidueField := Fintype.ofFinite _
  have hcard_Q : Nat.card (P.under (RingOfIntegers M)).ResidueField = Ideal.absNorm Q := by
    rw [← Nat.card_congr eUnder.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot]
    exact (AddSubgroup.index_eq_card Q.toAddSubgroup).symm
  have hcard_P : Nat.card P.ResidueField = Ideal.absNorm P := by
    rw [← Nat.card_congr (quotientEquivResidueField P).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot]
    exact (AddSubgroup.index_eq_card P.toAddSubgroup).symm
  have hpow : ℓ ^ (Q.inertiaDeg ℤ * P.inertiaDeg (RingOfIntegers M)) = ℓ ^ (P.inertiaDeg ℤ) := by
    rw [pow_mul, ← hQ_norm, ← hP_norm, ← hcard_Q, ← hcard_P, Ideal.inertiaDeg,
        dif_pos (inferInstance : P.IsPrime),
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (card_eq_pow_finrank_of_fintype _).symm
  exact Nat.pow_right_injective hℓ.two_le hpow

private lemma local_generating_series (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (∏ P ∈ primesFinset F ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (P.inertiaDeg ℤ))) *
      PowerSeries.mk (fun m => (idealCountNat F (ℓ ^ m) : ℤ)) = 1 := by
  set pℤ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  set S : Finset (Ideal (RingOfIntegers F)) := primesFinset F ℓ hℓ
  haveI : pℤ.IsPrime := Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.ne_zero) |>.mpr
    (Nat.prime_iff_prime_int.mp hℓ)
  haveI : pℤ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
  have hP_pos : ∀ P ∈ S, 0 < P.inertiaDeg ℤ := fun P hP =>
    (inertiaDeg_and_absNorm_of_liesOver_span F hℓ ((mem_primesFinset hℓ).mp hP)).1
  have hP_norm : ∀ P ∈ S, Ideal.absNorm P = ℓ ^ (P.inertiaDeg ℤ) := fun P hP =>
    (inertiaDeg_and_absNorm_of_liesOver_span F hℓ ((mem_primesFinset hℓ).mp hP)).2
  have hP_max : ∀ P ∈ S, P.IsMaximal := fun P hP => by
    have hmem := (mem_primesFinset hℓ).mp hP
    exact Ideal.IsPrime.isMaximal hmem.1 (ne_bot_of_mem_primesOver_span hℓ hmem)
  have hP_ne_bot : ∀ P ∈ S, P ≠ ⊥ := fun P hP =>
    ne_bot_of_mem_primesOver_span hℓ ((mem_primesFinset hℓ).mp hP)
  -- Show PowerSeries.mk (fun m => idealCountNat F (ℓ^m)) = ∏ P ∈ S, geomPS (P.inertiaDeg ℤ)
  have hG_eq : PowerSeries.mk (fun m => (idealCountNat F (ℓ ^ m) : ℤ)) =
      ∏ P ∈ S, geomPS (P.inertiaDeg ℤ) := by
    ext m
    rw [PowerSeries.coeff_mk, coeff_prod_geomPS S (fun P => P.inertiaDeg ℤ) hP_pos m]
    congr 1
    have hpow_ne : ℓ ^ m ≠ 0 := pow_ne_zero m hℓ.ne_zero
    simp only [idealCountNat, hpow_ne, ↓reduceIte]
    -- Elementary bijection V ≃ {I // absNorm I = ℓ^m} via Dedekind ideal factorization!
    let V := Finset.univ.filter (fun v : S → Fin (m + 1) => ∑ P : S, (v P).val * P.val.inertiaDeg ℤ = m)
    let f : V → { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = ℓ ^ m } := fun ⟨v, hv⟩ =>
      ⟨∏ P : S, P.val ^ (v P).val, by
        rw [map_prod]
        have hprod : ∏ P : S, Ideal.absNorm (P.val ^ (v P).val) =
            ∏ P : S, ℓ ^ ((v P).val * P.val.inertiaDeg ℤ) := by
          refine Finset.prod_congr rfl fun P _ => ?_
          rw [map_pow, hP_norm P.val P.property, ← pow_mul, mul_comm]
        rw [hprod, Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hv).2]⟩
    -- Prove f is injective by cancelling prime factors from ∏ P^v = ∏ P^w
    have hf_inj : Function.Injective f := by
      have hprod_inj : ∀ (v w : S → ℕ), (∏ P : S, P.val ^ v P) = (∏ P : S, P.val ^ w P) → v = w := by
        intro v w
        induction hn : ∑ P : S, v P generalizing v w with
        | zero =>
          intro hEq
          have hv0 : ∀ P : S, v P = 0 := fun P =>
            Nat.eq_zero_of_le_zero (hn ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ P))
          have htop : (∏ P : S, P.val ^ w P) = ⊤ := by
            rw [← hEq, ← Ideal.one_eq_top]
            exact Finset.prod_eq_one fun P _ => by rw [hv0 P, pow_zero]
          funext P
          rw [hv0 P]
          by_contra hwP
          have hle : (∏ Q : S, Q.val ^ w Q) ≤ P.val := by
            rw [← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ w Q) (Finset.mem_univ P)]
            exact Ideal.mul_le_left.trans (Ideal.pow_le_self (Ne.symm hwP))
          rw [htop] at hle
          exact (hP_max P.val P.property).ne_top (top_le_iff.mp hle)
        | succ n ih =>
          intro hEq
          have hex : ∃ P0 : S, 0 < v P0 := by
            by_contra hall; push Not at hall
            have : ∑ P : S, v P = 0 := Finset.sum_eq_zero fun P _ => Nat.eq_zero_of_le_zero (hall P)
            omega
          obtain ⟨P0, hP0_pos⟩ := hex
          have hleP0 : (∏ Q : S, Q.val ^ w Q) ≤ P0.val := by
            rw [← hEq, ← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ v Q) (Finset.mem_univ P0)]
            exact Ideal.mul_le_left.trans (Ideal.pow_le_self (Nat.ne_of_gt hP0_pos))
          have hwP0_pos : 0 < w P0 := by
            by_contra hw0
            have hw0' : w P0 = 0 := by omega
            haveI : P0.val.IsPrime := ((mem_primesFinset hℓ).mp P0.property).1
            have hmem_ex : ∃ Q ∈ (Finset.univ : Finset S), Q.val ^ w Q ≤ P0.val := by
              by_contra hnone; push Not at hnone
              have hnot : ¬ (∏ Q : S, Q.val ^ w Q) ≤ P0.val := by
                have hprod_mem : ∀ T : Finset S, (∀ Q ∈ T, ¬ Q.val ^ w Q ≤ P0.val) →
                    ¬ (∏ Q ∈ T, Q.val ^ w Q) ≤ P0.val := by
                  intro T
                  induction T using Finset.induction_on with
                  | empty => intro _ h1; rw [Finset.prod_empty, Ideal.one_eq_top] at h1; exact (hP_max P0.val P0.property).ne_top (top_le_iff.mp h1)
                  | @insert Q T' hQT ihT =>
                    intro hall hprod
                    rw [Finset.prod_insert hQT] at hprod
                    rcases (inferInstance : P0.val.IsPrime).mul_le.mp hprod with hQ | hT'
                    · exact hall Q (Finset.mem_insert_self Q T') hQ
                    · exact ihT (fun x hx => hall x (Finset.mem_insert_of_mem hx)) hT'
                exact hprod_mem Finset.univ hnone
              exact hnot hleP0
            obtain ⟨Q, _, hQle⟩ := hmem_ex
            by_cases hwQ : w Q = 0
            · rw [hwQ, pow_zero, Ideal.one_eq_top] at hQle
              exact (hP_max P0.val P0.property).ne_top (top_le_iff.mp hQle)
            · have hpow_le_prime : ∀ m : ℕ, m ≠ 0 → Q.val ^ m ≤ P0.val → Q.val ≤ P0.val := by
                intro m
                induction m with
                | zero => intro h; exact absurd rfl h
                | succ m ihm =>
                  intro _ hle
                  rw [pow_succ'] at hle
                  rcases (inferInstance : P0.val.IsPrime).mul_le.mp hle with h1 | h2
                  · exact h1
                  · by_cases hm0 : m = 0
                    · rw [hm0, pow_zero, Ideal.one_eq_top] at h2
                      exact absurd (top_le_iff.mp h2) (hP_max P0.val P0.property).ne_top
                    · exact ihm hm0 h2
              have hQ_le_P0 : Q.val ≤ P0.val := hpow_le_prime (w Q) hwQ hQle
              have hQP0 : Q = P0 := Subtype.ext ((hP_max Q.val Q.property).eq_of_le (hP_max P0.val P0.property).ne_top hQ_le_P0)
              subst hQP0; exact hwQ hw0'
          let v' : S → ℕ := fun Q => if Q = P0 then v P0 - 1 else v Q
          let w' : S → ℕ := fun Q => if Q = P0 then w P0 - 1 else w Q
          have hfact_v : (∏ Q : S, Q.val ^ v Q) = P0.val * (∏ Q : S, Q.val ^ v' Q) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ v Q) (Finset.mem_univ P0),
                ← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ v' Q) (Finset.mem_univ P0),
                ← mul_assoc]
            congr 1
            · simp only [v', if_pos rfl]
              conv_lhs => rw [show v P0 = (v P0 - 1) + 1 by omega, pow_succ']
            · refine Finset.prod_congr rfl fun Q hQ => ?_
              simp only [v', if_neg (Finset.ne_of_mem_erase hQ)]
          have hfact_w : (∏ Q : S, Q.val ^ w Q) = P0.val * (∏ Q : S, Q.val ^ w' Q) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ w Q) (Finset.mem_univ P0),
                ← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ w' Q) (Finset.mem_univ P0),
                ← mul_assoc]
            congr 1
            · simp only [w', if_pos rfl]
              conv_lhs => rw [show w P0 = (w P0 - 1) + 1 by omega, pow_succ']
            · refine Finset.prod_congr rfl fun Q hQ => ?_
              simp only [w', if_neg (Finset.ne_of_mem_erase hQ)]
          rw [hfact_v, hfact_w] at hEq
          have hEq' : (∏ Q : S, Q.val ^ v' Q) = (∏ Q : S, Q.val ^ w' Q) :=
            mul_left_cancel₀ (hP_ne_bot P0.val P0.property) hEq
          have hsum_v' : ∑ Q : S, v' Q = n := by
            have h1 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ P0)
            have h2 := Finset.add_sum_erase Finset.univ v' (Finset.mem_univ P0)
            have h3 : ∑ Q ∈ Finset.univ.erase P0, v' Q = ∑ Q ∈ Finset.univ.erase P0, v Q :=
              Finset.sum_congr rfl fun Q hQ => if_neg (Finset.ne_of_mem_erase hQ)
            simp only [v', if_pos rfl] at h2
            rw [h3] at h2
            rw [← h2]; rw [hn] at h1; omega
          have hvw' : v' = w' := ih v' w' hsum_v' hEq'
          funext Q
          have hQ := congrFun hvw' Q
          by_cases hQP : Q = P0
          · subst hQP; simp only [v', w', if_pos rfl] at hQ; omega
          · simpa [v', w', hQP] using hQ
      intro ⟨v, hv⟩ ⟨w, hw⟩ hEq
      have hprod : (∏ P : S, P.val ^ (v P).val) = (∏ P : S, P.val ^ (w P).val) :=
        congrArg Subtype.val hEq
      have hval := hprod_inj (fun P => (v P).val) (fun P => (w P).val) hprod
      exact Subtype.ext (funext fun P => Fin.ext (congrFun hval P))
    -- Prove f is surjective by strong induction on m!
    have hf_surj : Function.Surjective f := by
      have hexists : ∀ k : ℕ, ∀ I : Ideal (RingOfIntegers F), Ideal.absNorm I = ℓ ^ k →
          ∃ v : S → ℕ, (∏ P : S, P.val ^ v P) = I ∧ ∑ P : S, v P * P.val.inertiaDeg ℤ = k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro I hI
          by_cases hk : k = 0
          · subst hk
            rw [pow_zero] at hI
            refine ⟨fun _ => 0, ?_, by simp⟩
            rw [Ideal.absNorm_eq_one_iff.mp hI, ← Ideal.one_eq_top]
            exact Finset.prod_eq_one fun _ _ => pow_zero _
          · have hI_ne_top : I ≠ ⊤ := by
              intro htop; rw [htop, Ideal.absNorm_top] at hI
              have : 1 < ℓ ^ k := one_lt_pow₀ hℓ.one_lt hk
              omega
            obtain ⟨P, hP_max_I, hI_le_P⟩ := Ideal.exists_le_maximal I hI_ne_top
            have hP_in_S : P ∈ S := by
              rw [mem_primesFinset hℓ]
              refine ⟨hP_max_I.isPrime, ?_⟩
              rw [Ideal.liesOver_iff, Ideal.under_def]
              have hℓ_in_P : (ℓ : RingOfIntegers F) ∈ P := by
                have hpow_in_P : ((ℓ : RingOfIntegers F) ^ k) ∈ P := by
                  have := Ideal.absNorm_mem I; rw [hI, Nat.cast_pow] at this
                  exact hI_le_P this
                exact hP_max_I.isPrime.mem_of_pow_mem k hpow_in_P
              have hle : pℤ ≤ P.comap (algebraMap ℤ (RingOfIntegers F)) := by
                rw [Ideal.span_singleton_le_iff_mem]; simpa using hℓ_in_P
              have hne_top : P.comap (algebraMap ℤ (RingOfIntegers F)) ≠ ⊤ := by
                intro htop
                have h1 : (1 : ℤ) ∈ P.comap (algebraMap ℤ (RingOfIntegers F)) := by rw [htop]; trivial
                exact hP_max_I.ne_top ((Ideal.eq_top_iff_one P).mpr (by simpa using h1))
              exact Ideal.IsMaximal.eq_of_le inferInstance hne_top hle
            obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hI_le_P
            have hnorm_J : Ideal.absNorm P * Ideal.absNorm J = ℓ ^ k := by
              rw [← map_mul, ← hIJ, hI]
            rw [hP_norm P hP_in_S] at hnorm_J
            have hf_le : P.inertiaDeg ℤ ≤ k :=
              (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp ⟨Ideal.absNorm J, hnorm_J.symm⟩
            have hf_pos : 0 < P.inertiaDeg ℤ := hP_pos P hP_in_S
            have hJ_abs : Ideal.absNorm J = ℓ ^ (k - P.inertiaDeg ℤ) := by
              have hpow : ℓ ^ P.inertiaDeg ℤ * Ideal.absNorm J = ℓ ^ P.inertiaDeg ℤ * ℓ ^ (k - P.inertiaDeg ℤ) := by
                rw [← pow_add, Nat.add_sub_of_le hf_le, hnorm_J]
              exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos _) hpow
            obtain ⟨v0, hv0_prod, hv0_sum⟩ := ih (k - P.inertiaDeg ℤ) (by omega) J hJ_abs
            let Psub : S := ⟨P, hP_in_S⟩
            let v : S → ℕ := fun Q => if Q = Psub then v0 Psub + 1 else v0 Q
            refine ⟨v, ?_, ?_⟩
            · have hfact : (∏ Q : S, Q.val ^ v Q) = P * (∏ Q : S, Q.val ^ v0 Q) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ v Q) (Finset.mem_univ Psub),
                    ← Finset.mul_prod_erase Finset.univ (fun Q : S => Q.val ^ v0 Q) (Finset.mem_univ Psub),
                    ← mul_assoc]
                congr 1
                · simp only [v, if_pos rfl, Psub, pow_succ']
                · refine Finset.prod_congr rfl fun Q hQ => ?_
                  simp only [v, if_neg (Finset.ne_of_mem_erase hQ)]
              rw [hfact, hv0_prod, ← hIJ]
            · have h1 := Finset.add_sum_erase Finset.univ (fun Q : S => v Q * Q.val.inertiaDeg ℤ) (Finset.mem_univ Psub)
              have h2 := Finset.add_sum_erase Finset.univ (fun Q : S => v0 Q * Q.val.inertiaDeg ℤ) (Finset.mem_univ Psub)
              have h3 : ∑ Q ∈ Finset.univ.erase Psub, v Q * Q.val.inertiaDeg ℤ =
                  ∑ Q ∈ Finset.univ.erase Psub, v0 Q * Q.val.inertiaDeg ℤ :=
                Finset.sum_congr rfl fun Q hQ => by simp only [v, if_neg (Finset.ne_of_mem_erase hQ)]
              calc ∑ Q : S, v Q * Q.val.inertiaDeg ℤ
                  = v Psub * Psub.val.inertiaDeg ℤ + ∑ Q ∈ Finset.univ.erase Psub, v Q * Q.val.inertiaDeg ℤ := h1.symm
                _ = (v0 Psub + 1) * Psub.val.inertiaDeg ℤ + ∑ Q ∈ Finset.univ.erase Psub, v0 Q * Q.val.inertiaDeg ℤ := by
                    rw [h3]; simp only [v, if_pos rfl]
                _ = (v0 Psub * Psub.val.inertiaDeg ℤ + ∑ Q ∈ Finset.univ.erase Psub, v0 Q * Q.val.inertiaDeg ℤ) +
                      Psub.val.inertiaDeg ℤ := by ring
                _ = (k - P.inertiaDeg ℤ) + P.inertiaDeg ℤ := by rw [h2, hv0_sum]
                _ = k := Nat.sub_add_cancel hf_le
      intro ⟨I, hI⟩
      obtain ⟨v, hv_prod, hv_sum⟩ := hexists m I hI
      let vFin : S → Fin (m + 1) := fun P =>
        ⟨v P, by
          have hle : v P * P.val.inertiaDeg ℤ ≤ m :=
            hv_sum ▸ Finset.single_le_sum (f := fun Q : S => v Q * Q.val.inertiaDeg ℤ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
          have hpos := hP_pos P.val P.property
          nlinarith⟩
      refine ⟨⟨vFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sum⟩⟩, Subtype.ext hv_prod⟩
    have hbij : V ≃ { I : Ideal (RingOfIntegers F) // Ideal.absNorm I = ℓ ^ m } :=
      Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hG_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun P hP => one_sub_X_pow_mul_geomPS (hP_pos P hP)

/-! ### Section 5: Local Polynomial Identity for Dihedral `D_p` Extensions at Every Prime `ℓ` -/

set_option maxHeartbeats 800000 in
private lemma local_poly_identity
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (e : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    let H_K : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
    let H_k : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
    let K := IntermediateField.fixedField H_K
    let k := IntermediateField.fixedField H_k
    (∏ P ∈ primesFinset L ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (P.inertiaDeg ℤ))) *
      (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2 =
    (∏ Q ∈ primesFinset k ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (Q.inertiaDeg ℤ))) *
      (∏ q ∈ primesFinset K ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ))) ^ 2 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set G := (L ≃ₐ[ℚ] L)
  set H_K : Subgroup G := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
  set H_k : Subgroup G := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
  set K := IntermediateField.fixedField H_K
  set k := IntermediateField.fixedField H_k
  set pℤ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  haveI hpℤ_prime : pℤ.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hℓ)
  haveI hpℤ_max : pℤ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
  -- Basic finiteness & Galois group instances
  have hcardG : Nat.card G = 2 * p := by
    rw [Nat.card_congr e.toEquiv, card_dihedral p]
  have hcardHK : Nat.card H_K = 2 := by
    rw [Nat.card_zpowers, ← e.orderOf_eq, e.apply_symm_apply, orderOf_sr]
  have hcardHk : Nat.card H_k = p := by
    rw [Nat.card_zpowers, ← e.orderOf_eq, e.apply_symm_apply, orderOf_r1]
  have hrankL : Module.finrank ℚ L = 2 * p := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, hcardG]
  have hrankKL : Module.finrank K L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card H_K, hcardHK]
  have hrankkL : Module.finrank k L = p := by
    rw [IntermediateField.finrank_fixedField_eq_card H_k, hcardHk]
  have hrankK : Module.finrank ℚ K = p := by
    have h := Module.finrank_mul_finrank ℚ K L
    rw [hrankKL, hrankL] at h; omega
  have hrankk : Module.finrank ℚ k = 2 := by
    have h := Module.finrank_mul_finrank ℚ k L
    rw [hrankkL, hrankL] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
  -- k/ℚ is Galois (index 2 subgroup H_k is normal!)
  haveI : H_k.Normal := by
    have hind : H_k.index = 2 := by
      have h := Subgroup.card_mul_index H_k
      rw [hcardHk, hcardG] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    exact Subgroup.normal_of_index_eq_two hind
  haveI : IsGalois ℚ k := IsGalois.of_fixedField_normal_subgroup H_k
  haveI : IsGalois K L := inferInstance
  -- IsGaloisGroup on rings of integers
  haveI : IsGaloisGroup G ℚ L := IsGaloisGroup.of_isGalois ℚ L
  haveI : IsGaloisGroup G ℤ (RingOfIntegers L) := IsGaloisGroup.of_isFractionRing G ℤ (RingOfIntegers L) ℚ L
  haveI : IsGaloisGroup (k ≃ₐ[ℚ] k) ℚ k := IsGaloisGroup.of_isGalois ℚ k
  haveI : IsGaloisGroup (k ≃ₐ[ℚ] k) ℤ (RingOfIntegers k) := IsGaloisGroup.of_isFractionRing (k ≃ₐ[ℚ] k) ℤ (RingOfIntegers k) ℚ k
  haveI : IsGaloisGroup (L ≃ₐ[K] L) K L := IsGaloisGroup.of_isGalois K L
  haveI : IsGaloisGroup (L ≃ₐ[K] L) (RingOfIntegers K) (RingOfIntegers L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (RingOfIntegers K) (RingOfIntegers L) K L
  -- Ramification / inertia / splitting invariants of L/ℚ and k/ℚ at pℤ
  set eL := pℤ.ramificationIdxIn (RingOfIntegers L)
  set fL := pℤ.inertiaDegIn (RingOfIntegers L)
  set gL := (pℤ.primesOver (RingOfIntegers L)).ncard
  set ek := pℤ.ramificationIdxIn (RingOfIntegers k)
  set fk := pℤ.inertiaDegIn (RingOfIntegers k)
  set gk := (pℤ.primesOver (RingOfIntegers k)).ncard
  have hL_eq : gL * (eL * fL) = 2 * p := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pℤ (RingOfIntegers L) G
    rwa [hcardG] at h
  have hk_eq : gk * (ek * fk) = 2 := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pℤ (RingOfIntegers k) (k ≃ₐ[ℚ] k)
    have hcard_k : Nat.card (k ≃ₐ[ℚ] k) = 2 := by rw [IsGalois.card_aut_eq_finrank ℚ k, hrankk]
    rwa [hcard_k] at h
  -- Existence of primes over pℤ
  have hSL_fin : (pℤ.primesOver (RingOfIntegers L)).Finite := Set.toFinite _
  have hSk_fin : (pℤ.primesOver (RingOfIntegers k)).Finite := Set.toFinite _
  have hSK_fin : (pℤ.primesOver (RingOfIntegers K)).Finite := Set.toFinite _
  have hgL_pos : 0 < gL := by
    by_contra h0; have : gL = 0 := by omega
    rw [this, zero_mul] at hL_eq; have := hp.pos; omega
  have hSL_ne : (pℤ.primesOver (RingOfIntegers L)).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨P0, hP0⟩ := hSL_ne
  haveI : P0.IsPrime := hP0.1
  haveI : P0.LiesOver pℤ := hP0.2
  haveI : P0.IsMaximal := Ideal.IsPrime.isMaximal hP0.1 (ne_bot_of_mem_primesOver_span hℓ hP0)
  -- Helper: finite field instance on ℤ ⧸ pℤ and (RingOfIntegers L) ⧸ P0
  letI : Field (ℤ ⧸ pℤ) := Ideal.Quotient.field pℤ
  letI : Field ((RingOfIntegers L) ⧸ P0) := Ideal.Quotient.field P0
  haveI : Fintype (ℤ ⧸ pℤ) := by
    have heq : (ℤ ⧸ pℤ) ≃+* ZMod ℓ := Int.quotientSpanNatEquivZMod ℓ
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    exact Fintype.ofEquiv (ZMod ℓ) heq.symm.toEquiv
  haveI : Finite ((RingOfIntegers L) ⧸ P0) := by
    haveI : Module.Finite ℤ ((RingOfIntegers L) ⧸ P0) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P0).toLinearMap Ideal.Quotient.mk_surjective
    haveI : Module.Finite (ℤ ⧸ pℤ) ((RingOfIntegers L) ⧸ P0) :=
      Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pℤ) ((RingOfIntegers L) ⧸ P0)
    exact Module.finite_of_finite (ℤ ⧸ pℤ)
  haveI : Fintype ((RingOfIntegers L) ⧸ P0) := Fintype.ofFinite _
  haveI : PerfectField pℤ.ResidueField := by
    haveI : Finite pℤ.ResidueField := Finite.of_equiv (ℤ ⧸ pℤ) (quotientEquivResidueField pℤ).toEquiv
    infer_instance
  -- Kill fL = 2 * p (non-abelian D_p cannot embed in abelian Aut(finite field))
  have hfL_ne_2p : fL ≠ 2 * p := by
    intro hf2p
    have hge1 : gL * eL = 1 := Nat.eq_of_mul_eq_mul_right (by have := hp.pos; omega : 0 < 2 * p)
      (calc (gL * eL) * (2 * p) = gL * (eL * fL) := by rw [hf2p]; ring
        _ = 1 * (2 * p) := by rw [hL_eq, one_mul])
    have hg1 : gL = 1 := (mul_eq_one.mp hge1).1
    have he1 : eL = 1 := (mul_eq_one.mp hge1).2
    have hstab_card : Nat.card (MulAction.stabilizer G P0) = 2 * p := by
      rw [Ideal.card_stabilizer_eq pℤ P0]
      change eL * fL = 2 * p
      rw [he1, hf2p, one_mul]
    have hstab_top : MulAction.stabilizer G P0 = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hstab_card.trans hcardG.symm)
    have hinert_card : Nat.card (Ideal.inertia G P0) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn pℤ P0]
      exact he1
    -- ker (stabilizerHom) has card 1, so stabilizerHom is injective!
    let φ := Ideal.Quotient.stabilizerHom P0 pℤ G
    have hker : φ.ker = ⊥ := by
      rw [Ideal.Quotient.ker_stabilizerHom]
      ext ⟨σ, hσ⟩
      simp only [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
      constructor
      · intro hmem
        have hσ_in : σ ∈ Ideal.inertia G P0 := hmem
        have hbot : Ideal.inertia G P0 = ⊥ := by
          apply Subgroup.eq_bot_of_card_eq; exact hinert_card
        rw [hbot] at hσ_in; exact hσ_in
      · intro h; subst h; exact Subgroup.one_mem _
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
    have hcomm_stab : ∀ x y : MulAction.stabilizer G P0, x * y = y * x := by
      intro x y
      apply hinj
      rw [map_mul, map_mul]
      apply AlgEquiv.ext
      intro z
      exact RingEquiv.congr_fun
        (finiteField_ringEquiv_comm ((RingOfIntegers L) ⧸ P0) (φ x).toRingEquiv (φ y).toRingEquiv) z
    apply dihedral_not_comm (p := p) hp2
    intro a b
    have hG : e.symm a * e.symm b = e.symm b * e.symm a := by
      have ha : e.symm a ∈ MulAction.stabilizer G P0 := by rw [hstab_top]; trivial
      have hb : e.symm b ∈ MulAction.stabilizer G P0 := by rw [hstab_top]; trivial
      exact congrArg Subtype.val (hcomm_stab ⟨e.symm a, ha⟩ ⟨e.symm b, hb⟩)
    have := congrArg e hG
    simpa using this
  -- Kill (eL, fL, gL) = (2, p, 1) (D_p has no normal subgroup of order 2)
  have hno_2_p_1 : ¬ (eL = 2 ∧ fL = p ∧ gL = 1) := by
    rintro ⟨he2, hfp, hg1⟩
    have hstab_card : Nat.card (MulAction.stabilizer G P0) = 2 * p := by
      rw [Ideal.card_stabilizer_eq pℤ P0]
      change eL * fL = 2 * p
      rw [he2, hfp]
    have hstab_top : MulAction.stabilizer G P0 = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hstab_card.trans hcardG.symm)
    have hinert_card : Nat.card (Ideal.inertia G P0) = 2 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn pℤ P0]
      exact he2
    -- Ideal.inertia G P0 is the image of ker (stabilizerHom) under subtype, hence normal in G!
    let φ := Ideal.Quotient.stabilizerHom P0 pℤ G
    have hI_eq : Ideal.inertia G P0 = φ.ker.map (MulAction.stabilizer G P0).subtype := by
      rw [Ideal.Quotient.ker_stabilizerHom]
      ext σ
      simp only [Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · intro hσ
        exact ⟨⟨σ, Ideal.inertia_le_stabilizer P0 hσ⟩, hσ, rfl⟩
      · rintro ⟨⟨σ, _⟩, hσ, rfl⟩; exact hσ
    have hI_norm : (Ideal.inertia G P0).Normal := by
      constructor
      intro n hn g
      have hg : g ∈ MulAction.stabilizer G P0 := by rw [hstab_top]; trivial
      have hn' : n ∈ MulAction.stabilizer G P0 := Ideal.inertia_le_stabilizer P0 hn
      have hker_n : (⟨n, hn'⟩ : MulAction.stabilizer G P0) ∈ φ.ker := by
        rw [Ideal.Quotient.ker_stabilizerHom]; exact hn
      have hconj : (⟨g, hg⟩ : MulAction.stabilizer G P0) * ⟨n, hn'⟩ * (⟨g, hg⟩ : MulAction.stabilizer G P0)⁻¹ ∈ φ.ker :=
        φ.normal_ker.conj_mem _ hker_n _
      rw [Ideal.Quotient.ker_stabilizerHom] at hconj
      exact hconj
    let N : Subgroup (DihedralGroup p) := (Ideal.inertia G P0).map e.toMonoidHom
    haveI : N.Normal := by
      constructor
      intro n hn g
      rcases hn with ⟨x, hx, rfl⟩
      refine ⟨e.symm g * x * (e.symm g)⁻¹, hI_norm.conj_mem x hx (e.symm g), ?_⟩
      simp
    have hN_card : Nat.card N = 2 := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective (Ideal.inertia G P0) e.toMonoidHom e.injective).toEquiv,
          hinert_card]
    exact dihedral_no_normal_order_two hp2 N hN_card
  -- Product formulas for L and k (all primes over pℤ have same inertia degree fL / fk)
  have hprodL : ∏ P ∈ primesFinset L ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (P.inertiaDeg ℤ)) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ fL) ^ gL := by
    have hcongr : ∀ P ∈ primesFinset L ℓ hℓ, P.inertiaDeg ℤ = fL := by
      intro P hP
      have hmem := (mem_primesFinset hℓ).mp hP
      haveI := hmem.1; haveI := hmem.2
      exact (Ideal.inertiaDegIn_eq_inertiaDeg pℤ P G).symm
    calc ∏ P ∈ primesFinset L ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (P.inertiaDeg ℤ))
        = ∏ _P ∈ primesFinset L ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ fL) :=
          Finset.prod_congr rfl fun P hP => by rw [hcongr P hP]
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ fL) ^ (primesFinset L ℓ hℓ).card := Finset.prod_const _
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ fL) ^ gL := by rw [card_primesFinset L ℓ hℓ]
  have hprodk : ∏ Q ∈ primesFinset k ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (Q.inertiaDeg ℤ)) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ fk) ^ gk := by
    have hcongr : ∀ Q ∈ primesFinset k ℓ hℓ, Q.inertiaDeg ℤ = fk := by
      intro Q hQ
      have hmem := (mem_primesFinset hℓ).mp hQ
      haveI := hmem.1; haveI := hmem.2
      exact (Ideal.inertiaDegIn_eq_inertiaDeg pℤ Q (k ≃ₐ[ℚ] k)).symm
    calc ∏ Q ∈ primesFinset k ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (Q.inertiaDeg ℤ))
        = ∏ _Q ∈ primesFinset k ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ fk) :=
          Finset.prod_congr rfl fun Q hQ => by rw [hcongr Q hQ]
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ fk) ^ (primesFinset k ℓ hℓ).card := Finset.prod_const _
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ fk) ^ gk := by rw [card_primesFinset k ℓ hℓ]
  -- Divisibility of ek, fk, gk into eL, fL, gL via Q0 = P0.under (RingOfIntegers k)
  let Q0 : Ideal (RingOfIntegers k) := P0.under (RingOfIntegers k)
  haveI : Q0.IsPrime := Ideal.IsPrime.under (RingOfIntegers k) P0
  haveI : P0.LiesOver Q0 := Ideal.over_under P0
  haveI : Q0.LiesOver pℤ := ⟨by rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := P0) (p := pℤ)⟩
  haveI : Q0.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (ne_bot_of_mem_primesOver_span hℓ ⟨inferInstance, inferInstance⟩)
  have hfk_dvd : fk ∣ fL := by
    dsimp only [fk, fL]
    rw [Ideal.inertiaDegIn_eq_inertiaDeg pℤ Q0 (k ≃ₐ[ℚ] k),
        Ideal.inertiaDegIn_eq_inertiaDeg pℤ P0 G]
    have ht := inertiaDeg_tower_span k L hℓ (⟨inferInstance, inferInstance⟩ : Q0 ∈ pℤ.primesOver (RingOfIntegers k)) hP0
    exact ⟨P0.inertiaDeg (RingOfIntegers k), ht.symm⟩
  have hgk_dvd : gk ∣ gL := by
    have h := Ideal.ncard_primesOver_mul_ncard_primesOver (A := ℤ) (B := RingOfIntegers k) (C := RingOfIntegers L)
      (p := pℤ) Q0 (k ≃ₐ[ℚ] k) G
    exact ⟨(Q0.primesOver (RingOfIntegers L)).ncard, h.symm⟩
  have hek_dvd : ek ∣ eL := by
    haveI : IsGalois k L := inferInstance
    haveI : IsGaloisGroup (L ≃ₐ[k] L) k L := IsGaloisGroup.of_isGalois k L
    haveI : IsGaloisGroup (L ≃ₐ[k] L) (RingOfIntegers k) (RingOfIntegers L) :=
      IsGaloisGroup.of_isFractionRing (L ≃ₐ[k] L) (RingOfIntegers k) (RingOfIntegers L) k L
    have hLk := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn Q0 (RingOfIntegers L) (L ≃ₐ[k] L)
    have hcard_Lk : Nat.card (L ≃ₐ[k] L) = p := by rw [IsGalois.card_aut_eq_finrank k L, hrankkL]
    rw [hcard_Lk] at hLk
    have hg_mul : gk * (Q0.primesOver (RingOfIntegers L)).ncard = gL :=
      Ideal.ncard_primesOver_mul_ncard_primesOver (A := ℤ) (B := RingOfIntegers k) (C := RingOfIntegers L) (p := pℤ) Q0 (k ≃ₐ[ℚ] k) G
    have hf_mul : fk * Q0.inertiaDegIn (RingOfIntegers L) = fL := by
      dsimp only [fk, fL]
      rw [Ideal.inertiaDegIn_eq_inertiaDeg pℤ Q0 (k ≃ₐ[ℚ] k),
          Ideal.inertiaDegIn_eq_inertiaDeg Q0 P0 (L ≃ₐ[k] L),
          Ideal.inertiaDegIn_eq_inertiaDeg pℤ P0 G]
      exact inertiaDeg_tower_span k L hℓ (⟨inferInstance, inferInstance⟩ : Q0 ∈ pℤ.primesOver (RingOfIntegers k)) hP0
    have hgf_pos : 0 < gL * fL := by
      by_contra h0; have : gL * fL = 0 := by omega
      have : gL * (eL * fL) = 0 := by rw [mul_left_comm, this, mul_zero]
      rw [hL_eq] at this; have := hp.pos; omega
    have heq : (gL * fL) * eL = (gL * fL) * (ek * Q0.ramificationIdxIn (RingOfIntegers L)) := by
      calc (gL * fL) * eL = gL * (eL * fL) := by ring
        _ = 2 * p := hL_eq
        _ = (gk * (ek * fk)) * ((Q0.primesOver (RingOfIntegers L)).ncard * (Q0.ramificationIdxIn (RingOfIntegers L) * Q0.inertiaDegIn (RingOfIntegers L))) := by
            rw [hk_eq, hLk]
        _ = ((gk * (Q0.primesOver (RingOfIntegers L)).ncard) * (fk * Q0.inertiaDegIn (RingOfIntegers L))) * (ek * Q0.ramificationIdxIn (RingOfIntegers L)) := by ring
        _ = (gL * fL) * (ek * Q0.ramificationIdxIn (RingOfIntegers L)) := by rw [hg_mul, hf_mul]
    exact ⟨Q0.ramificationIdxIn (RingOfIntegers L), Nat.eq_of_mul_eq_mul_left hgf_pos heq⟩
  -- For every q ∈ primesOver pℤ (RingOfIntegers K), relate (e(q), f(q), g(L/K, q)) to (eL, fL, gL)
  set SK := primesFinset K ℓ hℓ
  have hSK_sum : ∑ q ∈ SK, q.ramificationIdx ℤ * q.inertiaDeg ℤ = p := by
    haveI : Fintype (pℤ.primesOver (RingOfIntegers K)) := hSK_fin.fintype
    have h := Ideal.sum_ramification_inertia_eq_finrank pℤ (RingOfIntegers K)
    rw [RingOfIntegers.rank K, hrankK] at h
    rw [← h]
    symm
    refine Finset.sum_bij (fun (q : pℤ.primesOver (RingOfIntegers K)) _ => q.val)
      (fun q _ => (mem_primesFinset hℓ).mpr q.property)
      (fun _ _ _ _ hEq => Subtype.ext hEq)
      (fun q hq => ⟨⟨q, (mem_primesFinset hℓ).mp hq⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hq_tower : ∀ q ∈ SK,
      ∃ e' f' g' : ℕ, g' = (q.primesOver (RingOfIntegers L)).ncard ∧
        g' * (e' * f') = 2 ∧
        e' ∣ eL ∧
        q.inertiaDeg ℤ * f' = fL := by
    intro q hq
    have hmem := (mem_primesFinset hℓ).mp hq
    haveI : q.IsPrime := hmem.1
    haveI : q.LiesOver pℤ := hmem.2
    haveI : q.IsMaximal := Ideal.IsPrime.isMaximal hmem.1 (ne_bot_of_mem_primesOver_span hℓ hmem)
    haveI : PerfectField q.ResidueField := by
      haveI : Finite ((RingOfIntegers K) ⧸ q) := by
        have hq_norm := (inertiaDeg_and_absNorm_of_liesOver_span K hℓ hmem).2
        have hpos : 0 < Ideal.absNorm q := by rw [hq_norm]; exact pow_pos hℓ.pos _
        have hne : Nat.card ((RingOfIntegers K) ⧸ q.toAddSubgroup) ≠ 0 := by
          rw [← AddSubgroup.index_eq_card q.toAddSubgroup, ← Submodule.cardQuot, ← Ideal.absNorm_apply]
          omega
        exact Nat.finite_of_card_ne_zero hne
      haveI : Finite q.ResidueField := Finite.of_equiv ((RingOfIntegers K) ⧸ q) (quotientEquivResidueField q).toEquiv
      infer_instance
    have hcard_LK : Nat.card (L ≃ₐ[K] L) = 2 := by rw [IsGalois.card_aut_eq_finrank K L, hrankKL]
    have hgal := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (RingOfIntegers L) (L ≃ₐ[K] L)
    rw [hcard_LK] at hgal
    have hg'_pos : 0 < (q.primesOver (RingOfIntegers L)).ncard := by
      by_contra h0; have : (q.primesOver (RingOfIntegers L)).ncard = 0 := by omega
      rw [this, zero_mul] at hgal; omega
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hg'_pos)
    haveI : P.IsPrime := hP.1
    haveI : P.LiesOver q := hP.2
    haveI : P.LiesOver pℤ := Ideal.LiesOver.trans P q pℤ
    refine ⟨q.ramificationIdxIn (RingOfIntegers L), q.inertiaDegIn (RingOfIntegers L), (q.primesOver (RingOfIntegers L)).ncard, rfl, hgal, ?_, ?_⟩
    · dsimp only [eL]
      rw [← Ideal.card_inertia_eq_ramificationIdxIn q P (G := L ≃ₐ[K] L),
          ← Ideal.card_inertia_eq_ramificationIdxIn pℤ P (G := G)]
      let ι : (L ≃ₐ[K] L) →* G := AlgEquiv.restrictScalarsHom ℚ
      have hι_inj : Function.Injective ι := fun σ τ h => by
        ext x; exact congrFun (congrArg DFunLike.coe h) x
      have hle : (Ideal.inertia (L ≃ₐ[K] L) P).map ι ≤ Ideal.inertia G P := by
        rintro _ ⟨σ, hσ, rfl⟩ x
        exact hσ x
      have hcard_map : Nat.card ((Ideal.inertia (L ≃ₐ[K] L) P).map ι) = Nat.card (Ideal.inertia (L ≃ₐ[K] L) P) :=
        (Nat.card_congr (Subgroup.equivMapOfInjective (Ideal.inertia (L ≃ₐ[K] L) P) ι hι_inj).toEquiv).symm
      rw [← hcard_map]
      exact Subgroup.card_dvd_of_le hle
    · dsimp only [fL]
      rw [Ideal.inertiaDegIn_eq_inertiaDeg q P (L ≃ₐ[K] L),
          Ideal.inertiaDegIn_eq_inertiaDeg pℤ P G]
      exact inertiaDeg_tower_span K L hℓ hmem ⟨hP.1, inferInstance⟩
  -- Total primes of L above pℤ equals sum of (q.primesOver (RingOfIntegers L)).ncard over q ∈ SK
  have hSK_sum_g : ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = gL := by
    let fib : Ideal (RingOfIntegers K) → Finset (Ideal (RingOfIntegers L)) := fun q =>
      if h : (q.primesOver (RingOfIntegers L)).Finite then h.toFinset else ∅
    have hfib_fin : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).Finite := by
      intro q hq
      have hqm := (mem_primesFinset hℓ).mp hq
      haveI : q.IsPrime := hqm.1
      haveI : q.IsMaximal := Ideal.IsPrime.isMaximal hqm.1 (ne_bot_of_mem_primesOver_span hℓ hqm)
      exact Set.toFinite _
    have hmem_fib : ∀ q ∈ SK, ∀ P, P ∈ fib q ↔ P ∈ q.primesOver (RingOfIntegers L) := by
      intro q hq P
      simp only [fib, dif_pos (hfib_fin q hq), Set.Finite.mem_toFinset]
    have hdisj : Set.PairwiseDisjoint (SK : Set (Ideal (RingOfIntegers K))) fib := by
      intro q1 hq1 q2 hq2 hne
      change Disjoint (fib q1) (fib q2)
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have hm1 := (hmem_fib q1 hq1 P).mp hP1
      have hm2 := (hmem_fib q2 hq2 P).mp hP2
      haveI := hm1.2; haveI := hm2.2
      exact hne ((Ideal.LiesOver.over (P := P) (p := q1)).trans (Ideal.LiesOver.over (P := P) (p := q2)).symm)
    have hunion : primesFinset L ℓ hℓ = SK.biUnion fib := by
      ext P
      rw [mem_primesFinset hℓ, Finset.mem_biUnion]
      constructor
      · intro hP
        haveI := hP.1; haveI := hP.2
        let q := P.under (RingOfIntegers K)
        haveI : q.IsPrime := Ideal.IsPrime.under (RingOfIntegers K) P
        haveI : P.LiesOver q := Ideal.over_under P
        haveI : q.LiesOver pℤ := ⟨by rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := P) (p := pℤ)⟩
        have hq_mem : q ∈ SK := (mem_primesFinset hℓ).mpr ⟨inferInstance, inferInstance⟩
        exact ⟨q, hq_mem, (hmem_fib q hq_mem P).mpr ⟨hP.1, inferInstance⟩⟩
      · rintro ⟨q, hq, hP⟩
        have hqm := (mem_primesFinset hℓ).mp hq
        have hPm := (hmem_fib q hq P).mp hP
        haveI := hqm.1; haveI := hqm.2; haveI := hPm.1; haveI := hPm.2
        exact ⟨hPm.1, Ideal.LiesOver.trans P q pℤ⟩
    calc ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard
        = ∑ q ∈ SK, (fib q).card :=
          Finset.sum_congr rfl fun q hq => by
            simp only [fib, dif_pos (hfib_fin q hq)]
            exact Set.ncard_eq_toFinset_card _ (hfib_fin q hq)
      _ = (SK.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ = (primesFinset L ℓ hℓ).card := by rw [← hunion]
      _ = gL := card_primesFinset L ℓ hℓ
  -- When gL = p (so eL * fL = 2), there is a UNIQUE q ∈ SK with (q.primesOver (RingOfIntegers L)).ncard = 1!
  have huniq_g1 : gL = p → (SK.filter (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1)).card = 1 := by
    intro hgLp
    have hef2 : eL * fL = 2 := by
      have : p * (eL * fL) = p * 2 :=
        calc p * (eL * fL) = gL * (eL * fL) := by rw [hgLp]
          _ = 2 * p := hL_eq
          _ = p * 2 := mul_comm 2 p
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hstab_card : Nat.card (MulAction.stabilizer G P0) = 2 := by
      rw [Ideal.card_stabilizer_eq pℤ P0]
      exact hef2
    -- Pointwise action of G on pℤ.primesOver (RingOfIntegers L) so (σ • x).val = σ • x.val is rfl!
    have hsmul_mem_G : ∀ (σ : G) (P : Ideal (RingOfIntegers L)), P ∈ pℤ.primesOver (RingOfIntegers L) → σ • P ∈ pℤ.primesOver (RingOfIntegers L) := by
      intro σ P hP
      let φ : (RingOfIntegers L) ≃+* (RingOfIntegers L) := MulSemiringAction.toRingEquiv G (RingOfIntegers L) σ
      have heq_comap : σ • P = P.comap φ.symm.toRingHom := by
        ext x
        rw [Ideal.mem_comap]
        change x ∈ Ideal.map φ.toRingHom P ↔ φ.symm x ∈ P
        rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
        exact ⟨fun ⟨y, hy, hxy⟩ => by
                 rw [← hxy]; change φ.symm (φ y) ∈ P; rw [φ.symm_apply_apply]; exact hy,
               fun hx => ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩
      haveI := hP.1; haveI := hP.2
      refine ⟨heq_comap ▸ Ideal.comap_isPrime φ.symm.toRingHom P, ?_⟩
      rw [Ideal.liesOver_iff, Ideal.under_def, heq_comap, Ideal.comap_comap]
      have hcomp : φ.symm.toRingHom.comp (algebraMap ℤ (RingOfIntegers L)) = algebraMap ℤ (RingOfIntegers L) := by
        ext n; simp [φ, MulSemiringAction.toRingEquiv]
      rw [hcomp, ← Ideal.under_def]
      exact Ideal.LiesOver.over (P := P) (p := pℤ)
    -- Use a thin wrapper type so our pointwise MulAction doesn't clash with Ideal.primesOver.instMulAction!
    let PLType := { P : Ideal (RingOfIntegers L) // P ∈ pℤ.primesOver (RingOfIntegers L) }
    letI actG : MulAction G PLType :=
      { smul := fun σ x => ⟨σ • x.val, hsmul_mem_G σ x.val x.property⟩
        one_smul := fun x => Subtype.ext (one_smul G x.val)
        mul_smul := fun σ1 σ2 x => Subtype.ext (mul_smul σ1 σ2 x.val) }
    have htransG : ∀ x y : PLType, ∃ σ : G, σ • x = y := by
      let x0 : PLType := ⟨P0, hP0⟩
      have hstab_eq : MulAction.stabilizer G x0 = MulAction.stabilizer G P0 := by
        ext σ
        simp only [MulAction.mem_stabilizer_iff]
        exact Subtype.ext_iff
      have horb_card : Nat.card (MulAction.orbit G x0) = gL := by
        have hbij := MulAction.orbitEquivQuotientStabilizer G x0
        have hlag := Subgroup.card_mul_index (MulAction.stabilizer G x0)
        rw [Subgroup.index_eq_card, hcardG] at hlag
        have hcard_sx0 : Nat.card (MulAction.stabilizer G x0) = 2 := by rw [hstab_eq, hstab_card]
        rw [hcard_sx0] at hlag
        rw [Nat.card_congr hbij, hgLp]
        omega
      haveI : Fintype PLType := hSL_fin.fintype
      have hcard_all : Nat.card PLType = gL := by
        rw [Nat.card_coe_set_eq]
      have horb_univ : MulAction.orbit G x0 = Set.univ := by
        have hfin_univ : (Set.univ : Set PLType).Finite := Set.toFinite _
        apply Set.Finite.eq_of_subset_of_card_le hfin_univ (Set.subset_univ _)
        rw [Nat.card_coe_set_eq, Set.ncard_univ, horb_card, hcard_all]
      intro x y
      have hx : x ∈ MulAction.orbit G x0 := by rw [horb_univ]; trivial
      have hy : y ∈ MulAction.orbit G x0 := by rw [horb_univ]; trivial
      obtain ⟨σ1, rfl⟩ := hx
      obtain ⟨σ2, rfl⟩ := hy
      exact ⟨σ2 * σ1⁻¹, by dsimp only; rw [mul_smul, inv_smul_smul]⟩
    -- Transport the pointwise G-action on PLType to DihedralGroup p via e.symm
    letI actD : MulAction (DihedralGroup p) PLType :=
      MulAction.compHom PLType e.symm.toMonoidHom
    haveI htransD : MulAction.IsPretransitive (DihedralGroup p) PLType := by
      constructor
      intro x y
      obtain ⟨σ, hσ⟩ := htransG x y
      exact ⟨e σ, by change e.symm (e σ) • x = y; simpa using hσ⟩
    have hstabD : Nat.card (MulAction.stabilizer (DihedralGroup p) (⟨P0, hP0⟩ : PLType)) = 2 := by
      have heq : (MulAction.stabilizer (DihedralGroup p) (⟨P0, hP0⟩ : PLType)) =
          (MulAction.stabilizer G P0).map e.toMonoidHom := by
        ext d
        simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · intro hd
          refine ⟨e.symm d, ?_, e.apply_symm_apply d⟩
          exact congrArg Subtype.val hd
        · rintro ⟨σ, hσ, rfl⟩
          apply Subtype.ext
          change (e.symm (e σ) • P0) = P0
          change σ • P0 = P0 at hσ
          simpa using hσ
      rw [heq, ← Nat.card_congr (Subgroup.equivMapOfInjective (MulAction.stabilizer G P0) e.toMonoidHom e.injective).toEquiv,
          hstab_card]
    obtain ⟨⟨Pstar, hPstar⟩, hfix_star, huniq_star⟩ :=
      dihedral_unique_fixed_point hp2 (⟨P0, hP0⟩ : PLType) hstabD
    -- Relate (q.primesOver (RingOfIntegers L)).ncard = 1 to fixed points of τ = e.symm (sr 0)
    set τ : G := e.symm (DihedralGroup.sr 0)
    have hτ_in_HK : τ ∈ H_K := Subgroup.mem_zpowers τ
    -- Lift τ to Gal(L/K)
    let τK : L ≃ₐ[K] L :=
      { τ.toRingEquiv with
        commutes' := fun ⟨x, hx⟩ => hx ⟨τ, hτ_in_HK⟩ }
    have hτK_smul : ∀ P : Ideal (RingOfIntegers L), τK • P = τ • P := by
      intro P; rfl
    have hsmul_mem_K : ∀ (q : Ideal (RingOfIntegers K)) (P : Ideal (RingOfIntegers L)),
        P ∈ q.primesOver (RingOfIntegers L) → τK • P ∈ q.primesOver (RingOfIntegers L) := by
      intro q P hP
      let φ : (RingOfIntegers L) ≃+* (RingOfIntegers L) := MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) (RingOfIntegers L) τK
      have heq_comap : τK • P = P.comap φ.symm.toRingHom := by
        ext x
        rw [Ideal.mem_comap]
        change x ∈ Ideal.map φ.toRingHom P ↔ φ.symm x ∈ P
        rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
        exact ⟨fun ⟨y, hy, hxy⟩ => by
                 rw [← hxy]; change φ.symm (φ y) ∈ P; rw [φ.symm_apply_apply]; exact hy,
               fun hx => ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩
      haveI := hP.1; haveI := hP.2
      refine ⟨heq_comap ▸ Ideal.comap_isPrime φ.symm.toRingHom P, ?_⟩
      rw [Ideal.liesOver_iff, Ideal.under_def, heq_comap, Ideal.comap_comap]
      have hcomp : φ.symm.toRingHom.comp (algebraMap (RingOfIntegers K) (RingOfIntegers L)) = algebraMap (RingOfIntegers K) (RingOfIntegers L) := by
        ext a
        change (τK⁻¹ : L ≃ₐ[K] L) (algebraMap K L a.val) = algebraMap K L a.val
        exact AlgEquiv.commutes τK⁻¹ a.val
      rw [hcomp, ← Ideal.under_def]
      exact Ideal.LiesOver.over (P := P) (p := q)
    have hfix_iff : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = 1 ↔
        ∃ P : PLType, P.val.under (RingOfIntegers K) = q ∧ DihedralGroup.sr (0 : ZMod p) • P = P := by
      intro q hq
      have hqm := (mem_primesFinset hℓ).mp hq
      haveI := hqm.1; haveI := hqm.2
      constructor
      · intro h1
        obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero (s := q.primesOver (RingOfIntegers L)) (by omega)
        haveI := hP.1; haveI := hP.2
        have hP_over : P ∈ pℤ.primesOver (RingOfIntegers L) := ⟨hP.1, Ideal.LiesOver.trans P q pℤ⟩
        refine ⟨⟨P, hP_over⟩, (Ideal.LiesOver.over (P := P) (p := q)).symm, ?_⟩
        apply Subtype.ext
        change τ • P = P
        rw [← hτK_smul]
        obtain ⟨P1, hP1⟩ := Set.ncard_eq_one.mp h1
        have h2 : τK • P ∈ q.primesOver (RingOfIntegers L) := hsmul_mem_K q P hP
        rw [hP1, Set.mem_singleton_iff] at hP h2
        exact h2.trans hP.symm
      · rintro ⟨⟨P, hP⟩, hunder, hfix⟩
        haveI := hP.1; haveI := hP.2
        haveI : P.LiesOver q := by rw [← hunder]; exact Ideal.over_under P
        have hτ_in_stab : τK ∈ MulAction.stabilizer (L ≃ₐ[K] L) P := by
          change τK • P = P
          rw [hτK_smul]
          exact congrArg Subtype.val hfix
        have hτK_ne1 : τK ≠ 1 := by
          intro h1
          have hτ1 : τ = 1 := by
            ext x; exact congrFun (congrArg DFunLike.coe h1) x
          have := congrArg e hτ1
          rw [e.apply_symm_apply, map_one, DihedralGroup.one_def] at this
          exact dihedral_sr_ne_r _ _ this
        haveI : q.IsMaximal := Ideal.IsPrime.isMaximal hqm.1 (ne_bot_of_mem_primesOver_span hℓ hqm)
        haveI : PerfectField q.ResidueField := by
          haveI : Finite ((RingOfIntegers K) ⧸ q) := by
            have hq_norm := (inertiaDeg_and_absNorm_of_liesOver_span K hℓ hqm).2
            have hpos : 0 < Ideal.absNorm q := by rw [hq_norm]; exact pow_pos hℓ.pos _
            have hne : Nat.card ((RingOfIntegers K) ⧸ q.toAddSubgroup) ≠ 0 := by
              rw [← AddSubgroup.index_eq_card q.toAddSubgroup, ← Submodule.cardQuot, ← Ideal.absNorm_apply]
              omega
            exact Nat.finite_of_card_ne_zero hne
          haveI : Finite q.ResidueField := Finite.of_equiv ((RingOfIntegers K) ⧸ q) (quotientEquivResidueField q).toEquiv
          infer_instance
        have hstab_ge2 : 2 ≤ Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) := by
          let S := MulAction.stabilizer (L ≃ₐ[K] L) P
          have hpair : ({(1 : S), ⟨τK, hτ_in_stab⟩} : Finset S).card = 2 :=
            Finset.card_pair (fun h => hτK_ne1 (congrArg Subtype.val h).symm)
          have hle : ({(1 : S), ⟨τK, hτ_in_stab⟩} : Finset S).card ≤ Nat.card S := by
            rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
          change 2 ≤ Nat.card S
          omega
        have hstab_eq : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) =
            q.ramificationIdxIn (RingOfIntegers L) * q.inertiaDegIn (RingOfIntegers L) := Ideal.card_stabilizer_eq q P
        have hgal := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (RingOfIntegers L) (L ≃ₐ[K] L)
        have hcard_LK : Nat.card (L ≃ₐ[K] L) = 2 := by rw [IsGalois.card_aut_eq_finrank K L, hrankKL]
        rw [hcard_LK, ← hstab_eq] at hgal
        have hpos_g : 0 < (q.primesOver (RingOfIntegers L)).ncard := by
          by_contra h0; have : (q.primesOver (RingOfIntegers L)).ncard = 0 := by omega
          rw [this, zero_mul] at hgal; omega
        nlinarith
    haveI := hPstar.1; haveI := hPstar.2
    let qstar : Ideal (RingOfIntegers K) := Pstar.under (RingOfIntegers K)
    haveI : qstar.IsPrime := Ideal.IsPrime.under (RingOfIntegers K) Pstar
    haveI : Pstar.LiesOver qstar := Ideal.over_under Pstar
    haveI : qstar.LiesOver pℤ := ⟨by rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := Pstar) (p := pℤ)⟩
    have hqstar_mem : qstar ∈ SK := (mem_primesFinset hℓ).mpr ⟨inferInstance, inferInstance⟩
    have hfilt : SK.filter (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1) = {qstar} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, h1⟩
        obtain ⟨P, hunder, hfix⟩ := (hfix_iff q hq).mp h1
        have hPeq := huniq_star P hfix
        rw [← hunder, hPeq]
      · rintro rfl
        exact ⟨hqstar_mem, (hfix_iff qstar hqstar_mem).mpr ⟨⟨Pstar, hPstar⟩, rfl, hfix_star⟩⟩
    rw [hfilt, Finset.card_singleton]
  -- Now finish with the 5 valid cases of (eL, fL, gL) with gL * (eL * fL) = 2 * p!
  dsimp only
  rw [hprodL, hprodk]
  have heL_pos : 0 < eL := by
    by_contra h
    have h0 : eL = 0 := by omega
    rw [h0, zero_mul, mul_zero] at hL_eq; have := hp.pos; omega
  have hfL_pos : 0 < fL := by
    by_contra h
    have h0 : fL = 0 := by omega
    rw [h0, mul_zero, mul_zero] at hL_eq; have := hp.pos; omega
  have hgk_pos : 0 < gk := by
    by_contra h
    have h0 : gk = 0 := by omega
    rw [h0, zero_mul] at hk_eq; omega
  have hek_pos : 0 < ek := by
    by_contra h
    have h0 : ek = 0 := by omega
    rw [h0, zero_mul, mul_zero] at hk_eq; omega
  have hfk_pos : 0 < fk := by
    by_contra h
    have h0 : fk = 0 := by omega
    rw [h0, mul_zero, mul_zero] at hk_eq; omega
  -- Enumerate divisors of 2 * p (where p is an odd prime)
  have hdiv2p : ∀ a : ℕ, a ∣ 2 * p → a = 1 ∨ a = 2 ∨ a = p ∨ a = 2 * p := by
    intro a ha
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp ha
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h1 <;>
      rcases (Nat.dvd_prime hp).mp hd2 with h2 | h2
    · exact Or.inl (by rw [h1, h2])
    · exact Or.inr (Or.inr (Or.inl (by rw [h1, h2, one_mul])))
    · exact Or.inr (Or.inl (by rw [h1, h2, mul_one]))
    · exact Or.inr (Or.inr (Or.inr (by rw [h1, h2])))
  have hfL_cases := hdiv2p fL ⟨gL * eL, by linarith⟩
  have heL_cases := hdiv2p eL ⟨gL * fL, by linarith⟩
  -- Case split on fL ∈ {1, 2, p} (since fL ≠ 2 * p)
  rcases hfL_cases with hfL1 | hfL2 | hfLp | hfL2p
  · -- Case fL = 1! Then fk = 1 and every q ∈ SK has inertiaDeg = 1!
    have hfk1 : fk = 1 := by
      have hle : fk ≤ 1 := Nat.le_of_dvd (by omega) (hfL1 ▸ hfk_dvd); omega
    have hq_f1 : ∀ q ∈ SK, q.inertiaDeg ℤ = 1 := by
      intro q hq
      obtain ⟨e', f', g', _, _, _, hf'⟩ := hq_tower q hq
      rw [hfL1] at hf'
      exact (mul_eq_one.mp hf').1
    have hprodK : ∏ q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ)) =
        (1 - (PowerSeries.X : PowerSeries ℤ)) ^ SK.card := by
      calc ∏ q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ))
          = ∏ _q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 1) := Finset.prod_congr rfl fun q hq => by rw [hq_f1 q hq]
        _ = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ SK.card := by simp
    rw [hfL1, hfk1, hprodK, pow_one, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    -- Need gL + 2 = gk + 2 * SK.card!
    rcases heL_cases with heL1 | heL2 | heLp | heL2p
    · -- eL = 1, fL = 1 => gL = 2*p, ek = 1, gk = 2, every q has g' = 2 => SK.card = p
      have hgL_val : gL = 2 * p := by rw [heL1, hfL1, mul_one, mul_one] at hL_eq; exact hL_eq
      have hek1 : ek = 1 := by have := Nat.le_of_dvd (by omega) (heL1 ▸ hek_dvd); omega
      have hgk2 : gk = 2 := by rw [hek1, hfk1, mul_one, mul_one] at hk_eq; exact hk_eq
      have hSK_card : SK.card = p := by
        have hall : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = 2 := by
          intro q hq
          obtain ⟨e', f', g', hg', hg2, he', hf'⟩ := hq_tower q hq
          have he'1 : e' = 1 := by
            have := Nat.le_of_dvd (by omega) (heL1 ▸ he')
            have hpos : 0 < e' := by
              by_contra h0
              have he0 : e' = 0 := by omega
              rw [he0, zero_mul, mul_zero] at hg2; omega
            omega
          have hf'1 : f' = 1 := (mul_eq_one.mp (hfL1 ▸ hf')).2
          rw [he'1, hf'1, one_mul, mul_one] at hg2
          rw [← hg', hg2]
        have := Finset.sum_congr rfl hall
        rw [hSK_sum_g, hgL_val, Finset.sum_const, smul_eq_mul] at this
        omega
      omega
    · -- eL = 2, fL = 1 => gL = p, gk = 1 (since gk ∣ p and gk ≤ 2), SK.card = (p + 1)/2 (via huniq_g1!)
      have hgL_val : gL = p := by
        have h := hL_eq; rw [heL2, hfL1, mul_one] at h; omega
      have hgk1 : gk = 1 := by
        have h1 : gk ∣ 2 := ⟨ek * fk, hk_eq.symm⟩
        have h2 : gk ∣ p := hgL_val ▸ hgk_dvd
        rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
        · exact h
        · exfalso; rw [h] at h2
          rcases (Nat.dvd_prime hp).mp h2 with h' | h' <;> omega
      have hu1 := huniq_g1 hgL_val
      have hall_g : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = 1 ∨ (q.primesOver (RingOfIntegers L)).ncard = 2 := by
        intro q hq
        obtain ⟨e', f', g', hg', hg2, _, _⟩ := hq_tower q hq
        have hdvd : g' ∣ 2 := ⟨e' * f', hg2.symm⟩
        rw [← hg']; exact (Nat.dvd_prime Nat.prime_two).mp hdvd
      let S1 := SK.filter (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1)
      let S2 := SK.filter (fun q => ¬ (q.primesOver (RingOfIntegers L)).ncard = 1)
      have hcard_add : S1.card + S2.card = SK.card := Finset.card_filter_add_card_filter_not _
      have hsum_split : ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = S1.card + 2 * S2.card := by
        rw [← Finset.sum_filter_add_sum_filter_not SK (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1)]
        have h1 : ∑ q ∈ S1, (q.primesOver (RingOfIntegers L)).ncard = S1.card := by
          calc ∑ q ∈ S1, (q.primesOver (RingOfIntegers L)).ncard = ∑ _q ∈ S1, 1 :=
                Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
            _ = S1.card := by simp
        have h2 : ∑ q ∈ S2, (q.primesOver (RingOfIntegers L)).ncard = 2 * S2.card := by
          calc ∑ q ∈ S2, (q.primesOver (RingOfIntegers L)).ncard = ∑ _q ∈ S2, 2 :=
                Finset.sum_congr rfl fun q hq => by
                  have h := Finset.mem_filter.mp hq
                  exact (hall_g q h.1).resolve_left h.2
            _ = 2 * S2.card := by simp [mul_comm]
        exact congrArg₂ (· + ·) h1 h2
      rw [hSK_sum_g, hgL_val, hu1] at hsum_split
      rw [hu1] at hcard_add
      omega
    · -- eL = p, fL = 1 => gL = 2, ek = 1 (ek ∣ p and ek ∣ 2), gk = 2, every q has g' = 2 => SK.card = 1
      have hgL_val : gL = 2 := by
        have h := hL_eq; rw [heLp, hfL1, mul_one] at h
        exact Nat.eq_of_mul_eq_mul_right hp.pos h
      have hek1 : ek = 1 := by
        have h1 : ek ∣ 2 := ⟨gk * fk, by rw [← hk_eq]; ring⟩
        have h2 : ek ∣ p := heLp ▸ hek_dvd
        rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
        · exact h
        · exfalso; rw [h] at h2
          rcases (Nat.dvd_prime hp).mp h2 with h' | h' <;> omega
      have hgk2 : gk = 2 := by rw [hek1, hfk1, mul_one, mul_one] at hk_eq; exact hk_eq
      have hSK_card : SK.card = 1 := by
        have hall : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = 2 := by
          intro q hq
          obtain ⟨e', f', g', hg', hg2, he', hf'⟩ := hq_tower q hq
          have he'_dvd : e' ∣ 2 := ⟨g' * f', by rw [← hg2]; ring⟩
          have he'_1 : e' = 1 := by
            rcases (Nat.dvd_prime Nat.prime_two).mp he'_dvd with h | h
            · exact h
            · exfalso; rw [h, heLp] at he'
              rcases (Nat.dvd_prime hp).mp he' with h' | h' <;> omega
          have hf'_1 : f' = 1 := (mul_eq_one.mp (hfL1 ▸ hf')).2
          rw [he'_1, hf'_1, one_mul, mul_one] at hg2
          rw [← hg', hg2]
        have := Finset.sum_congr rfl hall
        rw [hSK_sum_g, hgL_val, Finset.sum_const, smul_eq_mul] at this
        omega
      omega
    · -- eL = 2*p, fL = 1 => gL = 1, gk = 1, SK.card = 1
      have hgL_val : gL = 1 := by
        have h := hL_eq; rw [heL2p, hfL1, mul_one] at h
        exact Nat.eq_of_mul_eq_mul_right (by have := hp.pos; omega : 0 < 2 * p) (by rw [h, one_mul])
      have hgk1 : gk = 1 := by have := Nat.le_of_dvd (by omega) (hgL_val ▸ hgk_dvd); omega
      have hSK_card : SK.card = 1 := by
        have hge : ∀ q ∈ SK, 1 ≤ (q.primesOver (RingOfIntegers L)).ncard := by
          intro q hq
          obtain ⟨e', f', g', hg', hg2, _, _⟩ := hq_tower q hq
          rw [← hg']
          by_contra h0
          have hg0 : g' = 0 := by omega
          rw [hg0, zero_mul] at hg2; omega
        have hle : SK.card ≤ gL := by
          calc SK.card = ∑ _q ∈ SK, 1 := by simp
            _ ≤ ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard := Finset.sum_le_sum hge
            _ = gL := hSK_sum_g
        have hpos : 0 < SK.card := by
          by_contra h0
          have hempty : SK = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hempty, Finset.sum_empty] at hSK_sum; have := hp.pos; omega
        omega
      omega
  · -- Case fL = 2!
    rcases heL_cases with heL1 | heL2 | heLp | heL2p
    · -- eL = 1, fL = 2 => gL = p, ek = 1, gk = 1, fk = 2; in K: 1 prime of f=1 and (p-1)/2 primes of f=2!
      have hgL_val : gL = p := by
        have h := hL_eq; rw [heL1, hfL2, one_mul] at h; omega
      have hek1 : ek = 1 := by have := Nat.le_of_dvd (by omega) (heL1 ▸ hek_dvd); omega
      have hgk1 : gk = 1 := by
        have h1 : gk ∣ 2 := ⟨ek * fk, hk_eq.symm⟩
        have h2 : gk ∣ p := hgL_val ▸ hgk_dvd
        rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
        · exact h
        · exfalso; rw [h] at h2
          rcases (Nat.dvd_prime hp).mp h2 with h' | h' <;> omega
      have hfk2 : fk = 2 := by rw [hgk1, hek1, one_mul, one_mul] at hk_eq; exact hk_eq
      have hu1 := huniq_g1 hgL_val
      -- For every q ∈ SK: e(q) = 1, e' = 1, and f(q) = (q.primesOver (RingOfIntegers L)).ncard ∈ {1, 2}!
      have hq_fg : ∀ q ∈ SK, q.inertiaDeg ℤ = (q.primesOver (RingOfIntegers L)).ncard ∧
          ((q.primesOver (RingOfIntegers L)).ncard = 1 ∨ (q.primesOver (RingOfIntegers L)).ncard = 2) := by
        intro q hq
        obtain ⟨e', f', g', hg', hg2, he', hf'⟩ := hq_tower q hq
        have he'1 : e' = 1 := by
          have := Nat.le_of_dvd (by omega) (heL1 ▸ he')
          have hpos : 0 < e' := by
            by_contra h0
            have he0 : e' = 0 := by omega
            rw [he0, zero_mul, mul_zero] at hg2; omega
          omega
        rw [he'1, one_mul] at hg2
        rw [hfL2] at hf'
        have hdiv : g' ∣ 2 := ⟨f', hg2.symm⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with hg1 | hg2'
        · have hf'2 : f' = 2 := by rw [hg1, one_mul] at hg2; exact hg2
          have hf1 : q.inertiaDeg ℤ = 1 := by rw [hf'2] at hf'; omega
          rw [← hg', hg1, hf1]; exact ⟨rfl, Or.inl rfl⟩
        · have hf'1 : f' = 1 := by rw [hg2'] at hg2; omega
          have hf2 : q.inertiaDeg ℤ = 2 := by rw [hf'1, mul_one] at hf'; exact hf'
          rw [← hg', hg2', hf2]; exact ⟨rfl, Or.inr rfl⟩
      let S1 := SK.filter (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1)
      let S2 := SK.filter (fun q => ¬ (q.primesOver (RingOfIntegers L)).ncard = 1)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        exact (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hq1).2
      have hunion : SK = S1 ∪ S2 := by
        ext q
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        tauto
      have hprodK : ∏ q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ)) =
          (1 - (PowerSeries.X : PowerSeries ℤ)) ^ S1.card * (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ S2.card := by
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · calc ∏ q ∈ S1, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ))
              = ∏ _q ∈ S1, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 1) := Finset.prod_congr rfl fun q hq => by
                  have h := Finset.mem_filter.mp hq
                  rw [(hq_fg q h.1).1, h.2]
            _ = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ S1.card := by simp
        · calc ∏ q ∈ S2, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ))
              = ∏ _q ∈ S2, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) := Finset.prod_congr rfl fun q hq => by
                  have h := Finset.mem_filter.mp hq
                  rw [(hq_fg q h.1).1, (hq_fg q h.1).2.resolve_left h.2]
            _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ S2.card := by simp
      have hS2_card : 1 + 2 * S2.card = p := by
        have hsum_split : ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = S1.card + 2 * S2.card := by
          rw [← Finset.sum_filter_add_sum_filter_not SK (fun q => (q.primesOver (RingOfIntegers L)).ncard = 1)]
          have h1 : ∑ q ∈ S1, (q.primesOver (RingOfIntegers L)).ncard = S1.card := by
            calc ∑ q ∈ S1, (q.primesOver (RingOfIntegers L)).ncard = ∑ _q ∈ S1, 1 :=
                  Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
              _ = S1.card := by simp
          have h2 : ∑ q ∈ S2, (q.primesOver (RingOfIntegers L)).ncard = 2 * S2.card := by
            calc ∑ q ∈ S2, (q.primesOver (RingOfIntegers L)).ncard = ∑ _q ∈ S2, 2 :=
                  Finset.sum_congr rfl fun q hq => by
                    have h := Finset.mem_filter.mp hq
                    exact (hq_fg q h.1).2.resolve_left h.2
              _ = 2 * S2.card := by simp [mul_comm]
          exact congrArg₂ (· + ·) h1 h2
        rw [hSK_sum_g, hgL_val, hu1] at hsum_split
        exact hsum_split.symm
      rw [hfL2, hgL_val, hfk2, hgk1, hprodK, hu1, pow_one, pow_one, mul_pow, ← pow_mul]
      rw [← mul_assoc, mul_comm ((1 - PowerSeries.X ^ 2)) ((1 - PowerSeries.X) ^ 2), mul_assoc,
          ← pow_succ', show S2.card * 2 + 1 = p by omega]
      ring
    · -- eL = 2, fL = 2 => 4 ∣ 2*p, impossible for odd prime p!
      exfalso
      have h2p : 2 * p = gL * 4 := by rw [← hL_eq, heL2, hfL2]
      have h2dvd : 2 ∣ p := ⟨gL, by omega⟩
      rcases (Nat.dvd_prime hp).mp h2dvd with h | h <;> omega
    · -- eL = p, fL = 2 => gL = 1, gk = 1, ek = 1, fk = 2, SK.card = 1 with f = 1!
      have hgL_val : gL = 1 := by
        have h := hL_eq; rw [heLp, hfL2, mul_comm p 2] at h
        exact Nat.eq_of_mul_eq_mul_right (by have := hp.pos; omega : 0 < 2 * p) (by rw [h, one_mul])
      have hgk1 : gk = 1 := by have := Nat.le_of_dvd (by omega) (hgL_val ▸ hgk_dvd); omega
      have hek1 : ek = 1 := by
        have h1 : ek ∣ 2 := ⟨gk * fk, by rw [← hk_eq]; ring⟩
        have h2 : ek ∣ p := heLp ▸ hek_dvd
        rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
        · exact h
        · exfalso; rw [h] at h2
          rcases (Nat.dvd_prime hp).mp h2 with h' | h' <;> omega
      have hfk2 : fk = 2 := by rw [hgk1, hek1, one_mul, one_mul] at hk_eq; exact hk_eq
      have hSK_card : SK.card = 1 := by
        have hge : ∀ q ∈ SK, 1 ≤ (q.primesOver (RingOfIntegers L)).ncard := by
          intro q hq
          obtain ⟨e', f', g', hg', hg2, _, _⟩ := hq_tower q hq
          rw [← hg']
          by_contra h0
          have hg0 : g' = 0 := by omega
          rw [hg0, zero_mul] at hg2; omega
        have hle : SK.card ≤ gL := by
          calc SK.card = ∑ _q ∈ SK, 1 := by simp
            _ ≤ ∑ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard := Finset.sum_le_sum hge
            _ = gL := hSK_sum_g
        have hpos : 0 < SK.card := by
          by_contra h0
          have hempty : SK = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hempty, Finset.sum_empty] at hSK_sum; have := hp.pos; omega
        omega
      have hq_f1 : ∀ q ∈ SK, q.inertiaDeg ℤ = 1 := by
        intro q hq
        obtain ⟨_, f', _, _, _, _, hf'⟩ := hq_tower q hq
        have hfq_dvd_2 : q.inertiaDeg ℤ ∣ 2 := ⟨f', hfL2 ▸ hf'.symm⟩
        have hfq_dvd_p : q.inertiaDeg ℤ ∣ p := by
          obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hSK_card
          rw [hq0, Finset.mem_singleton] at hq
          rw [hq0, Finset.sum_singleton, ← hq] at hSK_sum
          exact ⟨q.ramificationIdx ℤ, by rw [← hSK_sum, mul_comm]⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hfq_dvd_2 with h | h
        · exact h
        · exfalso; rw [h] at hfq_dvd_p
          rcases (Nat.dvd_prime hp).mp hfq_dvd_p with h' | h' <;> omega
      have hprodK : ∏ q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ)) =
          1 - (PowerSeries.X : PowerSeries ℤ) := by
        obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hSK_card
        rw [hq0, Finset.prod_singleton, hq_f1 q0 (by rw [hq0]; simp), pow_one]
      rw [hfL2, hgL_val, hfk2, hgk1, hprodK]
    · -- eL = 2*p, fL = 2 => impossible!
      exfalso
      have h := hL_eq; rw [heL2p, hfL2] at h
      have hge1 : 1 ≤ gL := hgL_pos
      have hmul : 2 * p * 2 ≤ gL * (2 * p * 2) := Nat.le_mul_of_pos_left _ hge1
      have := hp.pos; omega
  · -- Case fL = p!
    rcases heL_cases with heL1 | heL2 | heLp | heL2p
    · -- eL = 1, fL = p => gL = 2, fk = 1, ek = 1, gk = 2, in K: 1 prime of f = p!
      have hgL_val : gL = 2 := by
        have h := hL_eq; rw [heL1, hfLp, one_mul] at h
        exact Nat.eq_of_mul_eq_mul_right hp.pos h
      have hek1 : ek = 1 := by have := Nat.le_of_dvd (by omega) (heL1 ▸ hek_dvd); omega
      have hfk1 : fk = 1 := by
        have h1 : fk ∣ 2 := ⟨gk * ek, by rw [← hk_eq]; ring⟩
        have h2 : fk ∣ p := hfLp ▸ hfk_dvd
        rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
        · exact h
        · exfalso; rw [h] at h2
          rcases (Nat.dvd_prime hp).mp h2 with h' | h' <;> omega
      have hgk2 : gk = 2 := by rw [hek1, hfk1, mul_one, mul_one] at hk_eq; exact hk_eq
      have hq_fp : ∀ q ∈ SK, q.inertiaDeg ℤ = p ∧ (q.primesOver (RingOfIntegers L)).ncard = 2 := by
        intro q hq
        obtain ⟨e', f', g', hg', hg2, he', hf'⟩ := hq_tower q hq
        have he'_1 : e' = 1 := by
          have := Nat.le_of_dvd (by omega) (heL1 ▸ he')
          have hpos : 0 < e' := by
            by_contra h0
            have he0 : e' = 0 := by omega
            rw [he0, zero_mul, mul_zero] at hg2; omega
          omega
        have hf'_dvd : f' ∣ 2 := ⟨g' * e', by rw [← hg2]; ring⟩
        have hf'_1 : f' = 1 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp hf'_dvd with h | h
          · exact h
          · exfalso; rw [h, hfLp] at hf'
            have : 2 ∣ p := ⟨q.inertiaDeg ℤ, by rw [← hf', mul_comm]⟩
            rcases (Nat.dvd_prime hp).mp this with h' | h' <;> omega
        rw [hf'_1, mul_one, hfLp] at hf'
        rw [he'_1, hf'_1, one_mul, mul_one] at hg2
        exact ⟨hf', hg' ▸ hg2⟩
      have hSK_card : SK.card = 1 := by
        have hall : ∀ q ∈ SK, (q.primesOver (RingOfIntegers L)).ncard = 2 := fun q hq => (hq_fp q hq).2
        have := Finset.sum_congr rfl hall
        rw [hSK_sum_g, hgL_val, Finset.sum_const, smul_eq_mul] at this
        omega
      have hprodK : ∏ q ∈ SK, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ)) =
          1 - (PowerSeries.X : PowerSeries ℤ) ^ p := by
        obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hSK_card
        rw [hq0, Finset.prod_singleton, (hq_fp q0 (by rw [hq0]; simp)).1]
      rw [hfLp, hgL_val, hfk1, hgk2, hprodK, pow_one]
      ring
    · -- eL = 2, fL = p => gL = 1, impossible by hno_2_p_1!
      exfalso
      have hgL1 : gL = 1 := by
        have h := hL_eq; rw [heL2, hfLp] at h
        exact Nat.eq_of_mul_eq_mul_right (by have := hp.pos; omega : 0 < 2 * p) (by rw [h, one_mul])
      exact hno_2_p_1 ⟨heL2, hfLp, hgL1⟩
    · -- eL = p, fL = p => p^2 ∣ 2*p => p ≤ 2, impossible!
      exfalso
      have h := hL_eq; rw [heLp, hfLp] at h
      have hge : p * p ≤ gL * (p * p) := Nat.le_mul_of_pos_left _ hgL_pos
      have hle : p * p ≤ 2 * p := h ▸ hge
      have hp_le : p ≤ 2 := Nat.le_of_mul_le_mul_right hle hp.pos
      have := hp.two_le; omega
    · -- eL = 2*p, fL = p => impossible!
      exfalso
      have h := hL_eq; rw [heL2p, hfLp] at h
      have hge : 2 * p * p ≤ gL * (2 * p * p) := Nat.le_mul_of_pos_left _ hgL_pos
      have hle : 2 * p * p ≤ 2 * p * 1 :=
        calc 2 * p * p ≤ gL * (2 * p * p) := hge
          _ = 2 * p * 1 := by rw [h, mul_one]
      have hp_le : p ≤ 1 := Nat.le_of_mul_le_mul_left hle (by have := hp.pos; omega)
      have := hp.two_le; omega
  · -- fL = 2 * p: impossible!
    exact absurd hfL2p hfL_ne_2p

/-! ### Section 6: Assemble the Arithmetic Function, Dedekind Zeta, and Residue Identities -/

private lemma convolution_prime_pow (f g : ArithmeticFunction ℂ) (ℓ : ℕ) (hℓ : ℓ.Prime) (m : ℕ) :
    (f * g) (ℓ ^ m) = ∑ i ∈ Finset.range (m + 1), f (ℓ ^ i) * g (ℓ ^ (m - i)) := by
  rw [ArithmeticFunction.mul_apply]
  symm
  refine Finset.sum_bij (fun i _ => (ℓ ^ i, ℓ ^ (m - i))) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, pow_ne_zero m hℓ.ne_zero⟩
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  · intro i1 hi1 i2 hi2 hEq
    exact Nat.pow_right_injective hℓ.two_le (congrArg Prod.fst hEq)
  · intro ⟨a, b⟩ hab
    rw [Nat.mem_divisorsAntidiagonal] at hab
    obtain ⟨i, hi, ha⟩ := (Nat.dvd_prime_pow hℓ).mp ⟨b, hab.1.symm⟩
    refine ⟨i, Finset.mem_range.mpr (by omega), Prod.ext ha.symm ?_⟩
    have hmul : ℓ ^ i * ℓ ^ (m - i) = ℓ ^ i * b := by
      rw [← pow_add, Nat.add_sub_cancel' hi, ← ha, hab.1]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos i) hmul
  · intro _ _; rfl

private lemma arithmetic_identity
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (e : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p) :
    let H_K : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
    let H_k : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
    let K := IntermediateField.fixedField H_K
    let k := IntermediateField.fixedField H_k
    idealCount L * (idealCount ℚ * idealCount ℚ) =
      idealCount k * (idealCount K * idealCount K) := by
  intro H_K H_k K k
  have hmultL : (idealCount L * (idealCount ℚ * idealCount ℚ)).IsMultiplicative :=
    (idealCount_isMultiplicative L).mul ((idealCount_isMultiplicative ℚ).mul (idealCount_isMultiplicative ℚ))
  have hmultR : (idealCount k * (idealCount K * idealCount K)).IsMultiplicative :=
    (idealCount_isMultiplicative k).mul ((idealCount_isMultiplicative K).mul (idealCount_isMultiplicative K))
  -- Two multiplicative arithmetic functions are equal iff they agree on all prime powers ℓ^m!
  ext n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow ℓ m hℓ =>
    -- Compare via PowerSeries ℤ generating functions at prime ℓ!
    let pℤ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
    let PL : PowerSeries ℤ := ∏ P ∈ primesFinset L ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (P.inertiaDeg ℤ))
    let Pk : PowerSeries ℤ := ∏ Q ∈ primesFinset k ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (Q.inertiaDeg ℤ))
    let PK : PowerSeries ℤ := ∏ q ∈ primesFinset K ℓ hℓ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (q.inertiaDeg ℤ))
    let genL : PowerSeries ℤ := PowerSeries.mk (fun j => (idealCountNat L (ℓ ^ j) : ℤ))
    let genℚ : PowerSeries ℤ := PowerSeries.mk (fun j => (idealCountNat ℚ (ℓ ^ j) : ℤ))
    let genk : PowerSeries ℤ := PowerSeries.mk (fun j => (idealCountNat k (ℓ ^ j) : ℤ))
    let genK : PowerSeries ℤ := PowerSeries.mk (fun j => (idealCountNat K (ℓ ^ j) : ℤ))
    have hGL : PL * genL = 1 := local_generating_series L ℓ hℓ
    have hGk : Pk * genk = 1 := local_generating_series k ℓ hℓ
    have hGK : PK * genK = 1 := local_generating_series K ℓ hℓ
    have hGℚ : (1 - (PowerSeries.X : PowerSeries ℤ)) * genℚ = 1 := by
      have h := local_generating_series ℚ ℓ hℓ
      -- In RingOfIntegers ℚ ≃+* ℤ, pℤ has a single prime over it of inertia degree 1!
      have hSℚ : primesFinset ℚ ℓ hℓ = {Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}} := by
        let eℚ : RingOfIntegers ℚ ≃+* ℤ := ringOfIntegersRatEquiv
        ext Q
        rw [mem_primesFinset hℓ, Finset.mem_singleton]
        constructor
        · intro hQ
          haveI := hQ.1; haveI := hQ.2
          have hle : Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)} ≤ Q := by
            rw [Ideal.span_singleton_le_iff_mem]
            have : (ℓ : ℤ) ∈ Q.comap (algebraMap ℤ (RingOfIntegers ℚ)) := by
              rw [← Ideal.under_def, ← Ideal.LiesOver.over (P := Q) (p := pℤ)]; exact Ideal.mem_span_singleton_self _
            simpa using this
          have hmax : (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).IsMaximal := by
            have h1 : (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).map eℚ.toRingHom = pℤ := by
              rw [Ideal.map_span, Set.image_singleton]; simp [pℤ]
            have h2 : Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)} = pℤ.comap eℚ.toRingHom := by
              rw [← h1, Ideal.comap_map_of_bijective eℚ.toRingHom eℚ.bijective]
            rw [h2]
            haveI : pℤ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
            exact Ideal.comap_isMaximal_of_surjective eℚ.toRingHom eℚ.surjective
          exact (hmax.eq_of_le hQ.1.ne_top hle).symm
        · rintro rfl
          have h1 : (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).map eℚ.toRingHom = pℤ := by
            rw [Ideal.map_span, Set.image_singleton]; simp [pℤ]
          have h2 : Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)} = pℤ.comap eℚ.toRingHom := by
            rw [← h1, Ideal.comap_map_of_bijective eℚ.toRingHom eℚ.bijective]
          haveI : pℤ.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.ne_zero)).mpr
            (Nat.prime_iff_prime_int.mp hℓ)
          refine ⟨by rw [h2]; exact Ideal.comap_isPrime eℚ.toRingHom pℤ, ?_⟩
          rw [Ideal.liesOver_iff, Ideal.under_def, h2, Ideal.comap_comap]
          have hcomp : eℚ.toRingHom.comp (algebraMap ℤ (RingOfIntegers ℚ)) = RingHom.id ℤ := by
            ext x; simp
          rw [hcomp, Ideal.comap_id]
      have hf1 : (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).inertiaDeg ℤ = 1 := by
        have hmem : Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)} ∈ pℤ.primesOver (RingOfIntegers ℚ) :=
          (mem_primesFinset hℓ).mp (by rw [hSℚ]; simp)
        have hnorm := (inertiaDeg_and_absNorm_of_liesOver_span ℚ hℓ hmem).2
        have hnorm' : Ideal.absNorm (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}) = ℓ := by
          rw [Ideal.absNorm_span_singleton]
          have halg : ((ℓ : ℤ) : RingOfIntegers ℚ) = algebraMap ℤ (RingOfIntegers ℚ) (ℓ : ℤ) := by simp
          rw [halg, Algebra.norm_algebraMap, RingOfIntegers.rank ℚ, Module.finrank_self,
              pow_one, Int.natAbs_natCast]
        have hpow : ℓ ^ 1 = ℓ ^ (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).inertiaDeg ℤ :=
          calc ℓ ^ 1 = ℓ := pow_one ℓ
            _ = Ideal.absNorm (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}) := hnorm'.symm
            _ = ℓ ^ (Ideal.span {((ℓ : ℤ) : RingOfIntegers ℚ)}).inertiaDeg ℤ := hnorm
        exact (Nat.pow_right_injective hℓ.two_le hpow).symm
      rw [hSℚ, Finset.prod_singleton, hf1, pow_one] at h
      exact h
    have hpoly : PL * (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2 = Pk * PK ^ 2 :=
      local_poly_identity p hp2 L e ℓ hℓ
    have hPS : genL * (genℚ * genℚ) = genk * (genK * genK) := by
      calc genL * (genℚ * genℚ)
          = (genL * (genℚ * genℚ)) * ((Pk * genk) * ((PK * genK) * (PK * genK))) := by
              rw [hGk, hGK, mul_one, mul_one, mul_one]
        _ = (Pk * PK ^ 2) * (genL * (genℚ * genℚ)) * (genk * (genK * genK)) := by ring
        _ = (PL * (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2) * (genL * (genℚ * genℚ)) * (genk * (genK * genK)) := by rw [← hpoly]
        _ = (PL * genL) * (((1 - (PowerSeries.X : PowerSeries ℤ)) * genℚ) * ((1 - (PowerSeries.X : PowerSeries ℤ)) * genℚ)) *
              (genk * (genK * genK)) := by ring
        _ = genk * (genK * genK) := by rw [hGL, hGℚ, mul_one, mul_one, one_mul]
    -- Compare coefficient of X^m in PowerSeries ℤ and match with Dirichlet convolution at ℓ^m!
    have hcoeff_conv : ∀ (F1 F2 F3 : Type) [Field F1] [NumberField F1] [Field F2] [NumberField F2]
        [Field F3] [NumberField F3],
        (idealCount F1 * (idealCount F2 * idealCount F3)) (ℓ ^ m) =
        ((PowerSeries.coeff m
          (PowerSeries.mk (fun j => (idealCountNat F1 (ℓ ^ j) : ℤ)) *
           (PowerSeries.mk (fun j => (idealCountNat F2 (ℓ ^ j) : ℤ)) *
            PowerSeries.mk (fun j => (idealCountNat F3 (ℓ ^ j) : ℤ)))) : ℤ) : ℂ) := by
      intro F1 F2 F3 _ _ _ _ _ _
      rw [convolution_prime_pow _ _ ℓ hℓ m, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        PowerSeries.coeff x (PowerSeries.mk (fun j => (idealCountNat F1 (ℓ ^ j) : ℤ))) *
        PowerSeries.coeff y (PowerSeries.mk (fun j => (idealCountNat F2 (ℓ ^ j) : ℤ)) *
          PowerSeries.mk (fun j => (idealCountNat F3 (ℓ ^ j) : ℤ)))), Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [convolution_prime_pow _ _ ℓ hℓ (m - i), PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        PowerSeries.coeff x (PowerSeries.mk (fun j => (idealCountNat F2 (ℓ ^ j) : ℤ))) *
        PowerSeries.coeff y (PowerSeries.mk (fun j => (idealCountNat F3 (ℓ ^ j) : ℤ)))),
          PowerSeries.coeff_mk, Int.cast_mul, Int.cast_sum]
      simp [idealCount, PowerSeries.coeff_mk]
    rw [hcoeff_conv L ℚ ℚ, hcoeff_conv k K K]
    exact congrArg (fun f : PowerSeries ℤ => ((PowerSeries.coeff m f : ℤ) : ℂ)) hPS
  | coprime a b ha hb hcop iha ihb =>
    rw [hmultL.map_mul_of_coprime hcop, hmultR.map_mul_of_coprime hcop, iha, ihb]

private lemma main_proof
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (e : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p) :
    let H_K : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
    let H_k : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
    let K := IntermediateField.fixedField H_K
    let k := IntermediateField.fixedField H_k
    Module.finrank ℚ L = 2 * p ∧
    Module.finrank ℚ K = p ∧
    Module.finrank ℚ k = 2 ∧
    ¬ IsGalois ℚ K ∧
    (∀ s : ℂ, 1 < s.re →
      dedekindZeta L s * (dedekindZeta ℚ s) ^ 2 =
      dedekindZeta k s * (dedekindZeta K s) ^ 2) ∧
    dedekindZeta_residue L = dedekindZeta_residue k * (dedekindZeta_residue K) ^ 2 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set G := (L ≃ₐ[ℚ] L)
  set H_K : Subgroup G := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
  set H_k : Subgroup G := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
  set K := IntermediateField.fixedField H_K
  set k := IntermediateField.fixedField H_k
  have hcardG : Nat.card G = 2 * p := by rw [Nat.card_congr e.toEquiv, card_dihedral p]
  have hcardHK : Nat.card H_K = 2 := by
    rw [Nat.card_zpowers, ← e.orderOf_eq, e.apply_symm_apply, orderOf_sr]
  have hcardHk : Nat.card H_k = p := by
    rw [Nat.card_zpowers, ← e.orderOf_eq, e.apply_symm_apply, orderOf_r1]
  have hrankL : Module.finrank ℚ L = 2 * p := by rw [← IsGalois.card_aut_eq_finrank ℚ L, hcardG]
  have hrankKL : Module.finrank K L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card H_K, hcardHK]
  have hrankkL : Module.finrank k L = p := by
    rw [IntermediateField.finrank_fixedField_eq_card H_k, hcardHk]
  have hrankK : Module.finrank ℚ K = p := by
    have h := Module.finrank_mul_finrank ℚ K L; rw [hrankKL, hrankL] at h; omega
  have hrankk : Module.finrank ℚ k = 2 := by
    have h := Module.finrank_mul_finrank ℚ k L; rw [hrankkL, hrankL] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
  have hnotGalK : ¬ IsGalois ℚ K := by
    intro hGalK
    haveI : Normal ℚ K := hGalK.to_normal
    -- Every σ ∈ G stabilizes K, hence H_K = fixingSubgroup K is normal in G!
    have hHK_norm : H_K.Normal := by
      constructor
      intro τ hτ σ
      have hmem : σ * τ * σ⁻¹ ∈ K.fixingSubgroup := by
        intro ⟨x, hx⟩
        have hx' : σ⁻¹ x ∈ K := by
          have hcomm := AlgHom.restrictNormal_commutes (σ⁻¹.toAlgHom) K ⟨x, hx⟩
          have hval : ((σ⁻¹.toAlgHom.restrictNormal K) ⟨x, hx⟩ : L) = σ⁻¹ x := hcomm
          rw [← hval]
          exact ((σ⁻¹.toAlgHom.restrictNormal K) ⟨x, hx⟩).property
        have hfix : τ (σ⁻¹ x) = σ⁻¹ x := hx' ⟨τ, hτ⟩
        change (σ * τ * σ⁻¹) x = x
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hfix]
        exact AlgEquiv.apply_symm_apply σ x
      rwa [IntermediateField.fixingSubgroup_fixedField H_K] at hmem
    have hD_norm : (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p))).Normal := by
      have heq : Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p)) = H_K.map e.toMonoidHom := by
        rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
      rw [heq]
      constructor
      intro n hn g
      rcases hn with ⟨x, hx, rfl⟩
      refine ⟨e.symm g * x * (e.symm g)⁻¹, hHK_norm.conj_mem x hx (e.symm g), ?_⟩
      simp [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    exact dihedral_zpowers_sr_not_normal hp2 hD_norm
  have hzeta : ∀ s : ℂ, 1 < s.re →
      dedekindZeta L s * (dedekindZeta ℚ s) ^ 2 =
      dedekindZeta k s * (dedekindZeta K s) ^ 2 := by
    intro s hs
    have hconv_eq : ∀ (f g : ArithmeticFunction ℂ),
        LSeries.convolution (fun n => f n) (fun n => g n) = (fun n => (f * g) n) := by
      intro f g
      ext n
      rw [LSeries.convolution_def, ArithmeticFunction.mul_apply]
    have habsL : LSeries.abscissaOfAbsConv (fun n => idealCount L n) < (s.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one L) (by exact_mod_cast hs)
    have habsℚ : LSeries.abscissaOfAbsConv (fun n => idealCount ℚ n) < (s.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one ℚ) (by exact_mod_cast hs)
    have habsk : LSeries.abscissaOfAbsConv (fun n => idealCount k n) < (s.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one k) (by exact_mod_cast hs)
    have habsK : LSeries.abscissaOfAbsConv (fun n => idealCount K n) < (s.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K) (by exact_mod_cast hs)
    have habsℚ2 : LSeries.abscissaOfAbsConv (LSeries.convolution (fun n => idealCount ℚ n) (fun n => idealCount ℚ n)) < (s.re : EReal) :=
      lt_of_le_of_lt (LSeries.abscissaOfAbsConv_convolution_le _ _) (max_lt habsℚ habsℚ)
    have habsK2 : LSeries.abscissaOfAbsConv (LSeries.convolution (fun n => idealCount K n) (fun n => idealCount K n)) < (s.re : EReal) :=
      lt_of_le_of_lt (LSeries.abscissaOfAbsConv_convolution_le _ _) (max_lt habsK habsK)
    rw [dedekindZeta_eq_LSeries_idealCount L, dedekindZeta_eq_LSeries_idealCount ℚ,
        dedekindZeta_eq_LSeries_idealCount k, dedekindZeta_eq_LSeries_idealCount K,
        sq, sq, ← LSeries_convolution habsℚ habsℚ, ← LSeries_convolution habsK habsK,
        ← LSeries_convolution habsL habsℚ2, ← LSeries_convolution habsk habsK2]
    rw [hconv_eq, hconv_eq, hconv_eq, hconv_eq, arithmetic_identity p hp2 L e]
  have hres : dedekindZeta_residue L = dedekindZeta_residue k * (dedekindZeta_residue K) ^ 2 := by
    have hL := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L
    have hℚ := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT ℚ
    have hk := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT k
    have hK := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    have hLHS : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta L s * (((s : ℂ) - 1) * dedekindZeta ℚ s) ^ 2)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 ((dedekindZeta_residue L : ℂ) * (dedekindZeta_residue ℚ : ℂ) ^ 2)) :=
      hL.mul (hℚ.pow 2)
    have hRHS : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta k s * (((s : ℂ) - 1) * dedekindZeta K s) ^ 2)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 ((dedekindZeta_residue k : ℂ) * (dedekindZeta_residue K : ℂ) ^ 2)) :=
      hk.mul (hK.pow 2)
    have hLHS_eq : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta L s * (((s : ℂ) - 1) * dedekindZeta ℚ s) ^ 2)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 ((dedekindZeta_residue k : ℂ) * (dedekindZeta_residue K : ℂ) ^ 2)) := by
      refine hRHS.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hre : 1 < (s : ℂ).re := by simpa using hs
      have hz := hzeta (s : ℂ) hre
      calc ((s : ℂ) - 1) * dedekindZeta k s * (((s : ℂ) - 1) * dedekindZeta K s) ^ 2
          = ((s : ℂ) - 1) ^ 3 * (dedekindZeta k s * dedekindZeta K s ^ 2) := by ring
        _ = ((s : ℂ) - 1) ^ 3 * (dedekindZeta L s * dedekindZeta ℚ s ^ 2) := by rw [← hz]
        _ = ((s : ℂ) - 1) * dedekindZeta L s * (((s : ℂ) - 1) * dedekindZeta ℚ s) ^ 2 := by ring
    have heqC : (dedekindZeta_residue L : ℂ) * (dedekindZeta_residue ℚ : ℂ) ^ 2 =
        (dedekindZeta_residue k : ℂ) * (dedekindZeta_residue K : ℂ) ^ 2 :=
      tendsto_nhds_unique hLHS hLHS_eq
    have heqR : dedekindZeta_residue L * (dedekindZeta_residue ℚ) ^ 2 =
        dedekindZeta_residue k * (dedekindZeta_residue K) ^ 2 := by
      exact_mod_cast heqC
    rw [dedekindZeta_residue_rat, one_pow, mul_one] at heqR
    exact heqR
  exact ⟨hrankL, hrankK, hrankk, hnotGalK, hzeta, hres⟩

end OMA.Proof_mo_250094_c2

theorem OMA.solution : type_of% @OMA.S_mo_250094_c2.main :=
  fun p _ hp2 L _ _ _ e => OMA.Proof_mo_250094_c2.main_proof p hp2 L e
