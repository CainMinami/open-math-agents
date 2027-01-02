import OMAStatements.S_mo_427464_c2
import Mathlib

/-
Route. The gauge group V → G acts on connections E → G by (h • A) e = h (s e) * A e * (h (t e))⁻¹; its
orbits are the gauge classes. Burnside's lemma counts them: a connection is fixed by h exactly when
h (s e) * A e = A e * h (t e) for every edge, so the fixed set of h has the product over edges of
N (h (s e)) (h (t e)) elements, where N x y counts the a with x * a = a * y. N x y is the order of the
centralizer of x when x and y are conjugate and 0 otherwise. On a connected graph the product is
therefore nonzero only when all h v are conjugate to h v0, and then it is |C(h v0)| ^ |E|. Summing over
h gives (classes) * |G| ^ |V| = sum over x of |C(x)| ^ |E| * |cl(x)| ^ (|V| - 1), and |cl(x)| * |C(x)| = |G|
turns this into item 1. With G of order 2 the same identity reads (classes) * 2 ^ |V| = 2 ^ (|E| + 1),
which gives item 2. Burnside's lemma for G acting on G ^ b by simultaneous conjugation gives
(orbits) * |G| = sum over g of |C(g)| ^ b, and comparing with item 1 gives item 3.
-/

open OMA.S_mo_427464_c2

namespace MO427464c2Proof

open Classical

variable {G : Type} [Group G] [Fintype G]

noncomputable def N (x y : G) : ℕ := (Finset.univ.filter (fun a : G => x * a = a * y)).card

lemma N_of_conj {x y : G} (h : IsConj x y) : N x y = N x x := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  unfold N
  apply Finset.card_equiv (Equiv.mulRight c)
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight]
  constructor
  · intro ha
    calc x * (a * c) = (x * a) * c := by group
      _ = a * (c * x * c⁻¹) * c := by rw [ha]
      _ = a * c * x := by group
  · intro ha
    calc x * a = x * (a * c) * c⁻¹ := by group
      _ = a * c * x * c⁻¹ := by rw [ha]
      _ = a * (c * x * c⁻¹) := by group

lemma N_of_not_conj {x y : G} (h : ¬ IsConj x y) : N x y = 0 := by
  unfold N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  apply h
  rw [isConj_iff]
  refine ⟨a⁻¹, ?_⟩
  calc a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * (x * a) := by group
    _ = a⁻¹ * (a * y) := by rw [ha]
    _ = y := by group

lemma N_comm (x y : G) : N x y = N y x := by
  unfold N
  apply Finset.card_equiv (Equiv.inv G)
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.inv_apply]
  constructor
  · intro ha
    calc y * a⁻¹ = a⁻¹ * (a * y) * a⁻¹ := by group
      _ = a⁻¹ * (x * a) * a⁻¹ := by rw [ha]
      _ = a⁻¹ * x := by group
  · intro ha
    calc x * a = a * (a⁻¹ * x) * a := by group
      _ = a * (y * a⁻¹) * a := by rw [ha]
      _ = a * y := by group

lemma N_class {x y : G} (h : IsConj x y) : N x x = N y y := by
  rw [← N_of_conj h, N_comm, N_of_conj h.symm]

lemma N_pos (x : G) : 0 < N x x := by
  unfold N
  apply Finset.card_pos.mpr
  exact ⟨1, by simp⟩

noncomputable def cl (x : G) : ℕ := (Finset.univ.filter (fun y : G => IsConj x y)).card

lemma cl_mul_N (x : G) : cl x * N x x = Fintype.card G := by
  have h1 : Fintype.card G = ∑ y : G, N x y := by
    rw [← Finset.card_univ]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a : G => a⁻¹ * x * a) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro y _
    unfold N
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · intro ha
      rw [← ha]; group
    · intro ha
      calc a⁻¹ * x * a = a⁻¹ * (x * a) := by group
        _ = a⁻¹ * (a * y) := by rw [ha]
        _ = y := by group
  rw [h1]
  have h2 : ∀ y : G, N x y = if IsConj x y then N x x else 0 := by
    intro y
    split_ifs with hy
    · exact N_of_conj hy
    · exact N_of_not_conj hy
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rfl



variable {V E : Type} [Fintype V] [Fintype E]

def gaugeAct (s t : E → V) : MulAction (V → G) (E → G) where
  smul h A := fun e => h (s e) * A e * (h (t e))⁻¹
  one_smul A := by funext e; show 1 * A e * 1⁻¹ = A e; group
  mul_smul h k A := by
    funext e
    show (h * k) (s e) * A e * ((h * k) (t e))⁻¹ = h (s e) * (k (s e) * A e * (k (t e))⁻¹) * (h (t e))⁻¹
    simp only [Pi.mul_apply]; group

lemma walk_conj (s t : E → V) (h : V → G) (hE : ∀ e, IsConj (h (s e)) (h (t e))) :
    ∀ {x y : V} (_ : Walk s t x y), IsConj (h x) (h y) := by
  intro x y p
  induction p with
  | nil v => exact IsConj.refl _
  | edge e => exact hE e
  | append p q ihp ihq => exact ihp.trans ihq
  | reverse p ih => exact ih.symm

lemma card_fixed (s t : E → V) (h : V → G) :
    letI := gaugeAct (G := G) s t
    Nat.card (MulAction.fixedBy (E → G) h) = ∏ e, N (h (s e)) (h (t e)) := by
  letI := gaugeAct (G := G) s t
  have hiff : ∀ A : E → G, A ∈ MulAction.fixedBy (E → G) h ↔ ∀ e, h (s e) * A e = A e * h (t e) := by
    intro A
    rw [MulAction.mem_fixedBy]
    constructor
    · intro hA e
      have := congrFun hA e
      change h (s e) * A e * (h (t e))⁻¹ = A e at this
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this
    · intro hA
      funext e
      change h (s e) * A e * (h (t e))⁻¹ = A e
      rw [mul_inv_eq_iff_eq_mul]
      exact hA e
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
    (Equiv.subtypePiEquivPi (p := fun e a => h (s e) * a = a * h (t e))))]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro e _
  unfold N
  rw [Fintype.card_subtype]

lemma prod_eq (s t : E → V) (v0 : V) (hconn : ∀ x y : V, Nonempty (Walk s t x y)) (h : V → G) :
    ∏ e, N (h (s e)) (h (t e)) =
      if (∀ v, IsConj (h v0) (h v)) then N (h v0) (h v0) ^ Fintype.card E else 0 := by
  by_cases hall : ∀ v, IsConj (h v0) (h v)
  · rw [if_pos hall]
    have : ∀ e, N (h (s e)) (h (t e)) = N (h v0) (h v0) := by
      intro e
      have hc : IsConj (h (s e)) (h (t e)) := (hall (s e)).symm.trans (hall (t e))
      rw [N_of_conj hc, N_class (hall (s e)).symm]
    rw [Finset.prod_congr rfl (fun e _ => this e), Finset.prod_const, Finset.card_univ]
  · rw [if_neg hall]
    have : ∃ e, ¬ IsConj (h (s e)) (h (t e)) := by
      by_contra hne
      push Not at hne
      apply hall
      intro v
      obtain ⟨p⟩ := hconn v0 v
      exact walk_conj s t h hne p
    obtain ⟨e, he⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ e) (N_of_not_conj he)

lemma count_fun (v0 : V) (x : G) :
    Fintype.card {h : V → G // h v0 = x ∧ ∀ v, IsConj x (h v)} = cl x ^ (Fintype.card V - 1) := by
  have e : {h : V → G // h v0 = x ∧ ∀ v, IsConj x (h v)} ≃ ({v : V // v ≠ v0} → {y : G // IsConj x y}) :=
    { toFun := fun h v => ⟨h.1 v.1, h.2.2 v.1⟩
      invFun := fun k => ⟨fun v => if hv : v = v0 then x else (k ⟨v, hv⟩).1, by simp, by
        intro v
        by_cases hv : v = v0
        · show IsConj x (if hv : v = v0 then x else (k ⟨v, hv⟩).1)
          rw [dif_pos hv]
        · show IsConj x (if hv : v = v0 then x else (k ⟨v, hv⟩).1)
          rw [dif_neg hv]; exact (k ⟨v, hv⟩).2⟩
      left_inv := by
        intro h
        apply Subtype.ext
        funext v
        by_cases hv : v = v0
        · subst hv; simp [h.2.1]
        · simp [hv]
      right_inv := by
        intro k
        funext v
        apply Subtype.ext
        simp [v.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  rfl


lemma gauge_iff (s t : E → V) (A B : E → G) :
    letI := gaugeAct (G := G) s t
    gaugeRel V E G s t A B ↔ MulAction.orbitRel (V → G) (E → G) A B := by
  letI := gaugeAct (G := G) s t
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext e
    change g (s e) * B e * (g (t e))⁻¹ = A e
    rw [hg e]; group
  · rintro ⟨g, hg⟩
    refine ⟨g, fun e => ?_⟩
    have := congrFun hg e
    change g (s e) * B e * (g (t e))⁻¹ = A e at this
    rw [← this]; group

lemma sum_regroup (v0 : V) (f : G → ℕ) :
    ∑ h : V → G, (if ∀ v, IsConj (h v0) (h v) then f (h v0) else 0) =
      ∑ x : G, f x * cl x ^ (Fintype.card V - 1) := by
  have h1 : ∀ h : V → G, (if ∀ v, IsConj (h v0) (h v) then f (h v0) else 0) =
      ∑ x : G, (if h v0 = x ∧ ∀ v, IsConj x (h v) then f x else 0) := by
    intro h
    simp_rw [ite_and]
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← count_fun v0 x, Fintype.card_subtype]

lemma nat_formula (s t : E → V) (v0 : V) (hconn : ∀ x y : V, Nonempty (Walk s t x y)) :
    Nat.card (Quot (gaugeRel V E G s t)) * Fintype.card G ^ Fintype.card V =
      ∑ x : G, N x x ^ Fintype.card E * cl x ^ (Fintype.card V - 1) := by
  letI := gaugeAct (G := G) s t
  have hq : Nat.card (Quot (gaugeRel V E G s t)) =
      Nat.card (Quotient (MulAction.orbitRel (V → G) (E → G))) :=
    Nat.card_congr (Quot.congr (Equiv.refl _) (fun A B => gauge_iff s t A B))
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (V → G) (E → G)
  rw [Fintype.card_fun] at hB
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := V)] at hB
  rw [hq, ← hB, ← sum_regroup v0 (fun x => N x x ^ Fintype.card E)]
  apply Finset.sum_congr rfl
  intro h _
  rw [card_fixed s t h, prod_eq s t v0 hconn h]

lemma N_eq_card (x : G) : N x x = Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  have : Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card {a : G // x * a = a * x} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun a => by
      rw [Subgroup.mem_centralizer_singleton_iff]; exact eq_comm))
  rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma q_formula (s t : E → V) (hV : Nonempty V) (hconn : ∀ x y : V, Nonempty (Walk s t x y)) :
    (Nat.card (Quot (gaugeRel V E G s t)) : ℚ) * Fintype.card G =
      ∑ x : G, (N x x : ℚ) ^ ((Fintype.card E : ℤ) - Fintype.card V + 1) := by
  obtain ⟨v0⟩ := hV
  have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hn := nat_formula (G := G) s t v0 hconn
  rw [hk, Nat.add_sub_cancel] at hn
  have hnq : (Nat.card (Quot (gaugeRel V E G s t)) : ℚ) * (Fintype.card G : ℚ) ^ (k + 1) =
      ∑ x : G, (N x x : ℚ) ^ Fintype.card E * (cl x : ℚ) ^ k := by
    exact_mod_cast hn
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hcl : ∀ x : G, (cl x : ℚ) = Fintype.card G / N x x := by
    intro x
    have h0 : (N x x : ℚ) ≠ 0 := by have := N_pos x; positivity
    rw [eq_div_iff h0]
    exact_mod_cast cl_mul_N x
  have hterm : ∀ x : G, (N x x : ℚ) ^ Fintype.card E * (cl x : ℚ) ^ k =
      (Fintype.card G : ℚ) ^ k * (N x x : ℚ) ^ ((Fintype.card E : ℤ) - Fintype.card V + 1) := by
    intro x
    have h0 : (N x x : ℚ) ≠ 0 := by have := N_pos x; positivity
    rw [hcl x, hk]
    have : ((Fintype.card E : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = (Fintype.card E : ℤ) - (k : ℤ) := by
      push_cast; ring
    rw [this, zpow_sub₀ h0, zpow_natCast, zpow_natCast, div_pow]
    field_simp
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, pow_succ] at hnq
  have hGk : (Fintype.card G : ℚ) ^ k ≠ 0 := pow_ne_zero _ hG
  apply mul_left_cancel₀ hGk
  rw [← hnq]
  ring

lemma card_le (s t : E → V) (hV : Nonempty V) (hconn : ∀ x y : V, Nonempty (Walk s t x y)) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  obtain ⟨v0⟩ := hV
  have hn := nat_formula (G := Multiplicative (ZMod 2)) s t v0 hconn
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl
  have hN : ∀ x : Multiplicative (ZMod 2), N x x = 2 := by
    intro x
    unfold N
    have hc : ∀ a : Multiplicative (ZMod 2), x * a = a * x := fun a => mul_comm x a
    simp only [hc, Finset.filter_true, Finset.card_univ]
    exact h2
  have hcl : ∀ x : Multiplicative (ZMod 2), cl x = 1 := by
    intro x
    have := cl_mul_N x
    rw [hN x, h2] at this
    omega
  simp only [hN, hcl, one_pow, mul_one, Finset.sum_const, Finset.card_univ, h2, smul_eq_mul] at hn
  have hpos : 0 < Nat.card (Quot (gaugeRel V E (Multiplicative (ZMod 2)) s t)) := Nat.card_pos
  have hle : 2 ^ Fintype.card V ≤ 2 ^ (Fintype.card E + 1) := by
    calc 2 ^ Fintype.card V ≤ Nat.card (Quot (gaugeRel V E (Multiplicative (ZMod 2)) s t)) *
          2 ^ Fintype.card V := Nat.le_mul_of_pos_left _ hpos
      _ = 2 * 2 ^ Fintype.card E := hn
      _ = 2 ^ (Fintype.card E + 1) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

lemma conj_iff (b : ℕ) (x y : Fin b → G) :
    simConj G b x y ↔ MulAction.orbitRel (ConjAct G) (Fin b → G) x y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨ConjAct.toConjAct c, ?_⟩
    funext i
    rw [Pi.smul_apply, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hc i]
    group
  · rintro ⟨c, hc⟩
    refine ⟨ConjAct.ofConjAct c, fun i => ?_⟩
    have := congrFun hc i
    rw [Pi.smul_apply, ConjAct.smul_def] at this
    rw [← this]; group

lemma conj_count (b : ℕ) :
    Nat.card (Quot (simConj G b)) * Fintype.card G = ∑ g : G, N g g ^ b := by
  have hq : Nat.card (Quot (simConj G b)) =
      Nat.card (Quotient (MulAction.orbitRel (ConjAct G) (Fin b → G))) :=
    Nat.card_congr (Quot.congr (Equiv.refl _) (fun x y => conj_iff b x y))
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (ConjAct G) (Fin b → G)
  rw [ConjAct.card] at hB
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [Nat.card_eq_fintype_card (α := G)] at hB
  rw [hq, ← hB]
  refine Fintype.sum_equiv ConjAct.ofConjAct.toEquiv _ _ (fun c => ?_)
  have hiff : ∀ x : Fin b → G, x ∈ MulAction.fixedBy (Fin b → G) c ↔
      ∀ i, ConjAct.ofConjAct c * x i = x i * ConjAct.ofConjAct c := by
    intro x
    rw [MulAction.mem_fixedBy]
    constructor
    · intro hx i
      have := congrFun hx i
      rw [Pi.smul_apply, ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at this
      exact this
    · intro hx
      funext i
      rw [Pi.smul_apply, ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
      exact hx i
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
    (Equiv.subtypePiEquivPi (p := fun _ a => ConjAct.ofConjAct c * a = a * ConjAct.ofConjAct c)))]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold N
  rw [Fintype.card_subtype]
  rfl

theorem final (V E G : Type) [Fintype V] [Fintype E] [Fintype G] [Group G] (s t : E → V)
    (hV : Nonempty V) (hconn : ∀ x y : V, Nonempty (Walk s t x y)) :
    (Nat.card (Quot (gaugeRel V E G s t)) : ℚ) * Fintype.card G =
        ∑ g : G, (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℚ) ^
          ((Fintype.card E : ℤ) - Fintype.card V + 1) ∧
      Fintype.card V ≤ Fintype.card E + 1 ∧
      Nat.card (Quot (gaugeRel V E G s t)) =
        Nat.card (Quot (simConj G (Fintype.card E + 1 - Fintype.card V))) := by
  have h1 := q_formula (G := G) s t hV hconn
  have h2 := card_le s t hV hconn
  refine ⟨?_, h2, ?_⟩
  · rw [h1]
    apply Finset.sum_congr rfl
    intro g _
    rw [N_eq_card g]
  · have h3 := conj_count (G := G) (Fintype.card E + 1 - Fintype.card V)
    have h3q : (Nat.card (Quot (simConj G (Fintype.card E + 1 - Fintype.card V))) : ℚ) *
        Fintype.card G = ∑ g : G, (N g g : ℚ) ^ (Fintype.card E + 1 - Fintype.card V) := by
      exact_mod_cast h3
    have hexp : ((Fintype.card E : ℤ) - Fintype.card V + 1) =
        ((Fintype.card E + 1 - Fintype.card V : ℕ) : ℤ) := by
      push_cast [h2]; ring
    have hG : (Fintype.card G : ℚ) ≠ 0 := by
      have : 0 < Fintype.card G := Fintype.card_pos
      positivity
    rw [hexp] at h1
    simp only [zpow_natCast] at h1
    have := h1.trans h3q.symm
    exact_mod_cast mul_right_cancel₀ hG this

end MO427464c2Proof

theorem OMA.solution : type_of% @OMA.S_mo_427464_c2.main :=
  fun V E G _ _ _ _ s t hV hconn => MO427464c2Proof.final V E G s t hV hconn
