import OMAStatements.S_mo_125844_c2
import Mathlib

namespace W6g

variable {α : Type} [DecidableEq α]

/-- integer functions on words -/
abbrev M (α : Type) := List α → ℤ
abbrev R (α : Type) := Module.End ℤ (M α)

/-- left multiplication by the letter `x`, killing words with a repeated adjacent letter -/
def Nf (x : α) (f : M α) : M α
  | [] => 0
  | y :: t => if y = x ∧ t.head? ≠ some x then f t else 0

def N (x : α) : R α where
  toFun := Nf x
  map_add' f g := by ext w; cases w <;> simp only [Nf, Pi.add_apply]
                     · simp
                     · split_ifs <;> simp
  map_smul' c f := by ext w; cases w <;> simp [Nf]

lemma N_cons (x y : α) (t : List α) (f : M α) :
    N x f (y :: t) = if y = x ∧ t.head? ≠ some x then f t else 0 := rfl

lemma N_sq (x : α) : N x * N x = 0 := by
  ext f w
  cases w with
  | nil => rfl
  | cons y t =>
    change N x (N x f) (y :: t) = 0
    rw [N_cons]
    split_ifs with h
    · cases t with
      | nil => rfl
      | cons z s =>
        rw [N_cons, if_neg]
        rintro ⟨rfl, -⟩
        exact h.2 rfl
    · rfl

def unitN (x : α) : (R α)ˣ where
  val := 1 + N x
  inv := 1 - N x
  val_inv := by have := N_sq x; noncomm_ring; rw [this]; simp
  inv_val := by have := N_sq x; noncomm_ring; rw [this]; simp

def rho : FreeGroup α →* (R α)ˣ := FreeGroup.lift unitN

def dl : M α := fun w => if w = [] then 1 else 0

lemma rho_cons (x : α) (b : Bool) (L : List (α × Bool)) (f : M α) (w : List α) :
    (rho (FreeGroup.mk ((x, b) :: L)) : R α) f w =
      (rho (FreeGroup.mk L) : R α) f w +
        (if b then 1 else -1) * N x ((rho (FreeGroup.mk L) : R α) f) w := by
  have h : FreeGroup.mk ((x, b) :: L) = FreeGroup.mk [(x, b)] * FreeGroup.mk L := rfl
  rw [h, map_mul, Units.val_mul]
  cases b
  · have : rho (FreeGroup.mk [(x, false)]) = (unitN x)⁻¹ := by simp [rho, FreeGroup.lift_mk]
    rw [this]
    change ((1 - N x : R α) _) w = _
    simp [sub_eq_add_neg]
  · have : rho (FreeGroup.mk [(x, true)]) = unitN x := by simp [rho, FreeGroup.lift_mk]
    rw [this]
    change ((1 + N x : R α) _) w = _
    simp

lemma N_head {x : α} {t : List α} (h : t.head? ≠ some x) (f : M α) : N x f t = 0 := by
  cases t with
  | nil => rfl
  | cons y s =>
    rw [N_cons, if_neg]
    rintro ⟨rfl, -⟩
    exact h rfl

lemma N_long {x : α} {f : M α} {n : ℕ} (h : ∀ w : List α, n < w.length → f w = 0) (w : List α)
    (hw : n + 1 < w.length) : N x f w = 0 := by
  cases w with
  | nil => rfl
  | cons y s =>
    rw [N_cons]; split_ifs
    · exact h s (by simpa using hw)
    · rfl

lemma invar (L : List (α × Bool)) : ∀ (x : α) (b : Bool), FreeGroup.IsReduced ((x, b) :: L) →
    ∃ (t : List α) (e : ℤ), t.head? ≠ some x ∧
      (rho (FreeGroup.mk ((x, b) :: L)) : R α) dl t ≠ 0 ∧
      (rho (FreeGroup.mk ((x, b) :: L)) : R α) dl (x :: t)
        = e * (rho (FreeGroup.mk ((x, b) :: L)) : R α) dl t ∧
      0 < (if b then 1 else -1) * e ∧
      (∀ w : List α, t.length + 1 < w.length → (rho (FreeGroup.mk ((x, b) :: L)) : R α) dl w = 0) ∧
      ∀ w : List α, t.length < w.length → w.head? ≠ some x →
        (rho (FreeGroup.mk ((x, b) :: L)) : R α) dl w = 0 := by
  induction L with
  | nil =>
    intro x b _
    have h1 : (rho (FreeGroup.mk ([] : List (α × Bool))) : R α) = 1 := by
      rw [← FreeGroup.one_eq_mk, map_one]; rfl
    refine ⟨[], if b then 1 else -1, by simp, ?_, ?_, by cases b <;> simp, ?_, ?_⟩
    · rw [rho_cons, h1, N_head (by simp)]; simp [dl]
    · rw [rho_cons, rho_cons, h1, N_head (t := []) (by simp), N_cons]; simp [dl]
    · intro w hw
      rw [rho_cons, h1, N_long (n := 0) _ w hw]
      · have : w ≠ [] := by rintro rfl; simp at hw
        simp [dl, this]
      · intro v hv
        have : v ≠ [] := by rintro rfl; simp at hv
        simp [dl, this]
    · intro w hw hx
      have : w ≠ [] := by rintro rfl; simp at hw
      rw [rho_cons, h1, N_head hx]
      simp [dl, this]
  | cons p L ih =>
    obtain ⟨y, c⟩ := p
    intro x b hred
    unfold FreeGroup.IsReduced at hred
    rw [List.isChain_cons_cons] at hred
    obtain ⟨t, e, ht, h0, h1, h2, h3, h4⟩ := ih y c hred.2
    by_cases hxy : x = y
    · subst hxy
      have hbc : b = c := hred.1 rfl
      subst hbc
      refine ⟨t, e + if b then 1 else -1, ht, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rho_cons, N_head ht]; simpa using h0
      · rw [rho_cons, rho_cons x b _ _ t, N_head ht, N_cons, if_pos (And.intro rfl ht), h1]; ring
      · cases b <;> simp at h2 ⊢ <;> omega
      · intro w hw
        rw [rho_cons, h3 w hw]
        cases w with
        | nil => simp at hw
        | cons z s =>
          rw [N_cons]
          by_cases h5 : z = x ∧ s.head? ≠ some x
          · rw [if_pos h5, h4 s (by simpa using hw) h5.2]; simp
          · rw [if_neg h5]; simp
      · intro w hw hx
        rw [rho_cons, h4 w hw hx, N_head hx]; simp
    · have hh : (y :: t).head? ≠ some x := by simpa using fun h => hxy h.symm
      have hne : (rho (FreeGroup.mk ((y, c) :: L)) : R α) dl (y :: t) ≠ 0 := by
        rw [h1]
        refine mul_ne_zero ?_ h0
        rintro rfl; simp at h2
      refine ⟨y :: t, if b then 1 else -1, hh, ?_, ?_, by cases b <;> simp, ?_, ?_⟩
      · rw [rho_cons, N_head hh]; simpa using hne
      · rw [rho_cons, rho_cons x b _ _ (y :: t), N_head hh, N_cons, if_pos (And.intro rfl hh),
          h3 _ (by simp)]; ring
      · intro w hw
        rw [rho_cons, h3 w (by simp at hw; omega), N_long h3 w (by simpa using hw)]; simp
      · intro w hw hx
        rw [rho_cons, h3 w (by simpa using hw), N_head hx]; simp

/-- a nontrivial element moves `dl` -/
lemma faithful (g : FreeGroup α) (hg : g ≠ 1) : ∃ w, ((rho g : R α) - 1) dl w ≠ 0 := by
  have hm : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  have hr : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  cases h : g.toWord with
  | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.1 h) hg
  | cons p L =>
    obtain ⟨x, b⟩ := p
    rw [h] at hm hr
    obtain ⟨t, e, -, h0, h1, h2, -, -⟩ := invar L x b hr
    rw [hm] at h0 h1
    refine ⟨x :: t, ?_⟩
    change (rho g : R α) dl (x :: t) - dl (x :: t) ≠ 0
    rw [h1]
    have : e ≠ 0 := by rintro rfl; simp at h2
    simpa [dl] using And.intro this h0

/-- operators that raise the vanishing order by at least `m` -/
def J (α : Type) (m : ℕ) : Submodule ℤ (R α) where
  carrier := {T | ∀ (j : ℕ) (f : M α), (∀ w, w.length < j → f w = 0) →
    ∀ w, w.length < j + m → T f w = 0}
  add_mem' := by
    intro S T hS hT j f hf w hw
    change S f w + T f w = 0
    rw [hS j f hf w hw, hT j f hf w hw, add_zero]
  zero_mem' := by intro j f _ w _; rfl
  smul_mem' := by
    intro c T hT j f hf w hw
    change c • T f w = 0
    rw [hT j f hf w hw, smul_zero]

omit [DecidableEq α] in
lemma J_mul {m n : ℕ} {S T : R α} (hS : S ∈ J α m) (hT : T ∈ J α n) : S * T ∈ J α (n + m) := by
  intro j f hf w hw
  exact hS (j + n) (T f) (hT j f hf) w (by omega)

omit [DecidableEq α] in
lemma J_anti {m n : ℕ} (h : m ≤ n) : J α n ≤ J α m :=
  fun _ hT j f hf w hw => hT j f hf w (by omega)

omit [DecidableEq α] in
lemma one_mem : (1 : R α) ∈ J α 0 := fun _ _ hf w hw => hf w (by simpa using hw)

omit [DecidableEq α] in
lemma J_div {m : ℕ} {T : R α} {d : ℤ} (hd : d ≠ 0) (h : d • T ∈ J α m) : T ∈ J α m := by
  intro j f hf w hw
  have : d • T f w = 0 := h j f hf w hw
  simpa [hd] using this

lemma N_mem (x : α) : N x ∈ J α 1 := by
  intro j f hf w hw
  cases w with
  | nil => rfl
  | cons y t =>
    rw [N_cons]; split_ifs
    · exact hf t (by simp at hw; omega)
    · rfl

lemma rho_mem (g : FreeGroup α) : (rho g : R α) - 1 ∈ J α 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    have : (rho (FreeGroup.of x) : R α) - 1 = N x := by
      simp [rho, unitN]
    rw [this]; exact N_mem x
  | inv_of x _ =>
    have : (rho (FreeGroup.of x)⁻¹ : R α) - 1 = - N x := by
      simp [rho, unitN]
    rw [this]; exact neg_mem (N_mem x)
  | mul a b ha hb =>
    have : (rho (a * b) : R α) - 1
        = ((rho a : R α) - 1) * ((rho b : R α) - 1) + ((rho a : R α) - 1) + ((rho b : R α) - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [this]
    exact add_mem (add_mem (J_anti (by omega) (J_mul ha hb)) ha) hb

/-- `ρ g = 1 + c U` up to order `m + 1` -/
def C (U : R α) (m : ℕ) (g : FreeGroup α) (c : ℤ) : Prop :=
  (rho g : R α) - 1 - c • U ∈ J α (m + 1)

section
variable {U : R α} {m : ℕ} (hU : U ∈ J α m) (hm : 1 ≤ m)
include hU hm

lemma C_mem {g : FreeGroup α} {c : ℤ} (h : C U m g c) : (rho g : R α) - 1 ∈ J α m := by
  have := add_mem (J_anti (Nat.le_succ m) h) ((J α m).smul_mem c hU)
  simpa using this

lemma C_mul {g h : FreeGroup α} {c d : ℤ} (hg : C U m g c) (hh : C U m h d) :
    C U m (g * h) (c + d) := by
  have e : (rho (g * h) : R α) - 1 - (c + d) • U
      = ((rho g : R α) - 1) * ((rho h : R α) - 1) + ((rho g : R α) - 1 - c • U)
        + ((rho h : R α) - 1 - d • U) := by
    rw [map_mul, Units.val_mul, add_smul]; noncomm_ring
  unfold C
  rw [e]
  exact add_mem (add_mem (J_anti (by omega) (J_mul (C_mem hU hm hg) (C_mem hU hm hh))) hg) hh

lemma C_inv {g : FreeGroup α} {c : ℤ} (hg : C U m g c) : C U m g⁻¹ (-c) := by
  have e : (rho g⁻¹ : R α) - 1 - (-c) • U
      = -(((rho g : R α) - 1) * ((rho g⁻¹ : R α) - 1)) - ((rho g : R α) - 1 - c • U) := by
    have h1 : (rho g : R α) * (rho g⁻¹ : R α) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [sub_mul, mul_sub, h1, neg_smul]; noncomm_ring
  unfold C
  rw [e]
  exact sub_mem (neg_mem (J_anti (by omega) (J_mul (C_mem hU hm hg) (rho_mem g⁻¹)))) hg

omit hU hm in
lemma C_one : C U m 1 0 := by simp [C]

lemma C_zpow {g : FreeGroup α} {c : ℤ} (hg : C U m g c) (k : ℤ) : C U m (g ^ k) (k * c) := by
  induction k using Int.induction_on with
  | zero => simpa using C_one
  | succ k ih =>
    rw [zpow_add_one, add_mul, one_mul]; exact C_mul hU hm ih hg
  | pred k ih =>
    rw [zpow_sub_one, sub_mul, one_mul, sub_eq_add_neg]; exact C_mul hU hm ih (C_inv hU hm hg)

lemma C_conj {g : FreeGroup α} {c : ℤ} (hg : C U m g c) (x : FreeGroup α) :
    C U m (x * g * x⁻¹) c := by
  have e : (rho (x * g * x⁻¹) : R α) - 1 - c • U
      = (((rho x : R α) - 1) * ((rho g : R α) - 1)) * (rho x⁻¹ : R α)
        + ((rho g : R α) - 1) * ((rho x⁻¹ : R α) - 1) + ((rho g : R α) - 1 - c • U) := by
    have h1 : (rho x : R α) * (rho x⁻¹ : R α) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
    have h2 : (rho (x * g * x⁻¹) : R α) = rho x * rho g * (rho x⁻¹ : R α) := by
      simp only [map_mul, Units.val_mul]
    have h3 : (rho x : R α) * rho g * (rho x⁻¹ : R α) - 1
        = (rho x : R α) * ((rho g : R α) - 1) * (rho x⁻¹ : R α) := by
      rw [mul_sub, sub_mul, mul_one, h1]
    rw [h2, h3]; noncomm_ring
  have h0 : (rho x⁻¹ : R α) ∈ J α 0 := by
    have := add_mem (J_anti (Nat.zero_le 1) (rho_mem x⁻¹)) one_mem
    simpa using this
  have hm' := C_mem hU hm hg
  unfold C
  rw [e]
  refine add_mem (add_mem ?_ (J_anti (by omega) (J_mul hm' (rho_mem x⁻¹)))) hg
  exact J_anti (by omega) (J_mul (J_mul (rho_mem x) hm') h0)

lemma C_list {u : FreeGroup α} (hu : C U m u 1) (X : FreeGroup α) (L : List (FreeGroup α × ℤ)) :
    C U m ((L.map fun p => p.1 * (X⁻¹ * u ^ p.2 * X)).prod * ((L.map Prod.fst).prod)⁻¹)
      (L.map Prod.snd).sum := by
  induction L with
  | nil => simpa using C_one
  | cons p L ih =>
    have h1 := C_conj hU hm (C_zpow hU hm hu p.2) X⁻¹
    rw [inv_inv, mul_one] at h1
    have h2 := C_conj hU hm (C_mul hU hm h1 ih) p.1
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    convert h2 using 1
    group

end

/-- the lowest order term of a nontrivial element -/
lemma order (u : FreeGroup α) (hu : u ≠ 1) :
    ∃ m, 1 ≤ m ∧ (rho u : R α) - 1 ∈ J α m ∧ (rho u : R α) - 1 ∉ J α (m + 1) := by
  classical
  have hex : ∃ m, (rho u : R α) - 1 ∉ J α m := by
    obtain ⟨w, hw⟩ := faithful u hu
    exact ⟨w.length + 1, fun h => hw (h 0 dl (by simp) w (by omega))⟩
  have h1 := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra h
    exact h1 (J_anti (by omega) (rho_mem u))
  refine ⟨Nat.find hex - 1, by omega, not_not.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

lemma same_exp (u : FreeGroup α) (hu : u ≠ 1) (L : List (FreeGroup α × ℤ)) (b V T : FreeGroup α)
    (l k : ℤ) (h1 : (L.map fun p => p.1 * (V⁻¹ * u ^ p.2 * V)).prod * b = u ^ l)
    (h2 : (L.map fun p => p.1 * (T⁻¹ * u ^ p.2 * T)).prod * b = u ^ k) : l = k := by
  obtain ⟨m, hm, hU, hU'⟩ := order u hu
  have hu1 : C ((rho u : R α) - 1) m u 1 := by simp [C]
  have c1 := C_mul hU hm (C_list hU hm hu1 V L) (C_inv hU hm (C_list hU hm hu1 T L))
  have c2 := C_zpow hU hm hu1 (l - k)
  have e : (L.map fun p => p.1 * (V⁻¹ * u ^ p.2 * V)).prod * ((L.map Prod.fst).prod)⁻¹ *
      ((L.map fun p => p.1 * (T⁻¹ * u ^ p.2 * T)).prod * ((L.map Prod.fst).prod)⁻¹)⁻¹ = u ^ (l - k) := by
    rw [zpow_sub, ← h1, ← h2]; group
  rw [e, add_neg_cancel] at c1
  have c3 := sub_mem c1 c2
  by_contra hne
  refine hU' (J_div (sub_ne_zero.2 hne) ?_)
  convert c3 using 1
  simp

end W6g

open OMA.S_mo_125844_c2 in
lemma W6g.W_eq {r n : ℕ} (a : Fin (n + 1) → FreeGroup (Fin r)) (k : Fin n → ℤ)
    (u X : FreeGroup (Fin r)) :
    W a k u X = ((List.ofFn fun i : Fin n => (a i.castSucc, k i)).map
      fun p => p.1 * (X⁻¹ * u ^ p.2 * X)).prod * a (Fin.last n) := by
  rw [List.map_ofFn]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_125844_c2.main := by
  have key : ∀ (r n : ℕ) (a : Fin (n + 1) → FreeGroup (Fin r)) (k : Fin n → ℤ)
      (u : FreeGroup (Fin r)), u ≠ 1 → ∀ (V T : FreeGroup (Fin r)) (l m : ℤ),
      OMA.S_mo_125844_c2.W a k u V = u ^ l → OMA.S_mo_125844_c2.W a k u T = u ^ m → l = m := by
    intro r n a k u hu V T l m h1 h2
    rw [W6g.W_eq] at h1 h2
    exact W6g.same_exp u hu _ _ V T l m h1 h2
  refine ⟨key, ?_, ?_⟩
  · rintro r a k u hu hk V T ⟨l, h1⟩ ⟨m, h2⟩
    have hlm := key r 1 a k u hu V T l m h1 h2
    subst hlm
    have h3 := h1.trans h2.symm
    simp only [OMA.S_mo_125844_c2.W, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one] at h3
    have h4 := mul_left_cancel (mul_right_cancel h3)
    refine zpow_left_injective hk ?_
    have hc : ∀ X : FreeGroup (Fin r), (X⁻¹ * u * X) ^ k 0 = X⁻¹ * u ^ k 0 * X := fun X => by
      have := conj_zpow (i := k 0) (a := X⁻¹) (b := u)
      rwa [inv_inv] at this
    change (V⁻¹ * u * V) ^ k 0 = (T⁻¹ * u * T) ^ k 0
    rw [hc, hc]; exact h4
  · have hx : (FreeGroup.of 0 : FreeGroup (Fin 2)) ≠ 1 := FreeGroup.of_ne_one 0
    refine ⟨fun _ => FreeGroup.of 0, fun _ => 0, FreeGroup.of 0, fun _ => hx, hx, rfl,
      fun X => ⟨2, ?_⟩, ?_⟩
    · simp [OMA.S_mo_125844_c2.W, zpow_ofNat, pow_two]
    · refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => (FreeGroup.of 1 ^ n)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ^ n) ?_
        fun n => ⟨FreeGroup.of 1 ^ n, rfl⟩
      intro n m h
      let φ : FreeGroup (Fin 2) →* Equiv.Perm ℚ :=
        FreeGroup.lift ![Equiv.addRight 1, Equiv.mulLeft₀ 2 two_ne_zero]
      have h0 : ∀ q, φ (FreeGroup.of 0) q = q + 1 := fun q => by simp [φ]
      have h1 : ∀ q, φ (FreeGroup.of 1) q = 2 * q := fun q => by simp [φ]
      have hp : ∀ (k : ℕ) (q : ℚ), (φ (FreeGroup.of 1) ^ k) q = 2 ^ k * q := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => intro q; rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]; ring
      have hc : ∀ k : ℕ, 2 ^ k * φ ((FreeGroup.of 1 ^ k)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ^ k) 0
          = 1 := by
        intro k
        rw [← hp, ← Equiv.Perm.mul_apply, ← map_pow, ← map_mul, mul_assoc, mul_inv_cancel_left,
          map_mul, map_pow, Equiv.Perm.mul_apply, hp, h0]
        simp
      have e1 := hc n
      have e2 := hc m
      simp only at h
      rw [h] at e1
      have hne : φ ((FreeGroup.of 1 ^ m)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ^ m) 0 ≠ 0 := by
        intro h3; rw [h3, mul_zero] at e2; exact zero_ne_one e2
      have h4 : (2 : ℚ) ^ n = 2 ^ m := mul_right_cancel₀ hne (e1.trans e2.symm)
      exact pow_right_injective₀ (by norm_num) (by norm_num) h4
