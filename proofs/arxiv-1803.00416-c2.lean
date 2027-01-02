import OMAStatements.S_arxiv_1803_00416_c2
import Mathlib

namespace OMAProof.S_arxiv_1803_00416_c2

open OMA.S_arxiv_1803_00416_c2

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev ev (G : SimpleGraph V) (l : List (V × Bool)) : PCGroup G :=
  PresentedGroup.mk (relations G) (FreeGroup.mk l)

lemma len_ne (g : PCGroup G) : {n | ∃ l : List (V × Bool), l.length = n ∧ ev G l = g}.Nonempty := by
  classical
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective (relations G) g
  exact ⟨_, x.toWord, rfl, by simp [ev, FreeGroup.mk_toWord]⟩

lemma exists_word (g : PCGroup G) : ∃ l, l.length = wordLength g ∧ ev G l = g :=
  Nat.sInf_mem (len_ne g)

lemma len_ev (l : List (V × Bool)) : wordLength (ev G l) ≤ l.length := Nat.sInf_le ⟨l, rfl, rfl⟩

lemma ev_append (l m : List (V × Bool)) : ev G (l ++ m) = ev G l * ev G m := by
  simp [ev, ← FreeGroup.mul_mk]

lemma len_mul (g h : PCGroup G) : wordLength (g * h) ≤ wordLength g + wordLength h := by
  obtain ⟨l, hl, rfl⟩ := exists_word g
  obtain ⟨m, hm, rfl⟩ := exists_word h
  rw [← ev_append, ← hl, ← hm, ← List.length_append]
  exact len_ev _

lemma len_inv_le (g : PCGroup G) : wordLength g⁻¹ ≤ wordLength g := by
  obtain ⟨l, hl, rfl⟩ := exists_word g
  have : (ev G l)⁻¹ = ev G (FreeGroup.invRev l) := by simp [ev, ← FreeGroup.inv_mk]
  rw [this, ← hl, ← FreeGroup.invRev_length (L₁ := l)]
  exact len_ev _

lemma len_one : wordLength (1 : PCGroup G) = 0 := by
  have := len_ev (G := G) []
  have h : ev G [] = 1 := by simp [ev, ← FreeGroup.one_eq_mk]
  rw [h] at this; simpa using this

lemma gen_eq (v : V) : generator G v = ev G [(v, true)] := rfl

lemma len_gen (v : V) : wordLength (generator G v) ≤ 1 := len_ev [(v, true)]

lemma len_pow (v : V) (n : ℕ) : wordLength (generator G v ^ n) ≤ n := by
  induction n with
  | zero => simp [len_one]
  | succ n ih =>
    rw [pow_succ]; exact (len_mul _ _).trans (add_le_add ih (len_gen v))

lemma ball_finite [Finite V] (G : SimpleGraph V) (r : ℕ) : {g : PCGroup G | wordLength g ≤ r}.Finite := by
  refine ((List.finite_length_le (V × Bool) r).image (ev G)).subset ?_
  intro g hg
  obtain ⟨l, hl, rfl⟩ := exists_word g
  exact ⟨l, by simpa [hl] using hg, rfl⟩

noncomputable def ball [Finite V] (G : SimpleGraph V) (r : ℕ) : Finset (PCGroup G) :=
  (ball_finite G r).toFinset

@[simp] lemma mem_ball [Finite V] (r : ℕ) (g : PCGroup G) : g ∈ ball G r ↔ wordLength g ≤ r := by
  simp [ball]

def Dom [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ c M : ℕ, ∀ r, (ball G r).card ≤ M * (ball H (c * r + c)).card

lemma dom_of_map [Finite V] [Finite W] (g : PCGroup G → PCGroup H) (k : PCGroup H) (c D : ℕ)
    (h1 : ∀ r x, wordLength x ≤ r → wordLength (k * g x) ≤ c * r + c)
    (h2 : ∀ y z, g y = g z → wordLength (y⁻¹ * z) ≤ D) : Dom G H := by
  classical
  refine ⟨c, (ball G D).card, fun r => ?_⟩
  refine (Finset.card_le_mul_card_image (f := fun x => k * g x) _ (ball G D).card ?_).trans ?_
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.card_le_card_of_injOn (fun z => y⁻¹ * z) ?_ ?_
    · intro z hz
      have hz2 := (Finset.mem_filter.1 hz).2
      simp only [Finset.mem_coe, mem_ball]
      exact h2 y z (mul_left_cancel hz2).symm
    · intro a _ b _ hab
      exact mul_left_cancel hab
  · refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    simp only [mem_ball] at hy ⊢
    exact h1 r y hy

lemma dom_of_qi [Finite V] [Finite W] (h : QuasiIsometric G H) : Dom G H ∧ Dom H G := by
  obtain ⟨f, A, B, h1, h2⟩ := h
  constructor
  · refine dom_of_map f (f 1)⁻¹ (A + B) B ?_ ?_
    · intro r x hx
      have := (h1 1 x).1
      simp only [wordDist, inv_one, one_mul] at this
      have h3 : A * wordLength x ≤ A * r := Nat.mul_le_mul_left _ hx
      nlinarith [Nat.zero_le (B * r)]
    · intro y z hyz
      have := (h1 y z).2
      simpa [wordDist, hyz, len_one] using this
  · choose g hg using h2
    refine dom_of_map g 1 (A * (wordLength (f 1)⁻¹ + 1 + B) + B) (B + B) ?_ ?_
    · intro r x hx
      have e1 := (h1 1 (g x)).2
      have e2 := hg x
      simp only [wordDist, inv_one, one_mul] at e1 e2 ⊢
      have e3 : wordLength ((f 1)⁻¹ * f (g x)) ≤ wordLength (f 1)⁻¹ + (r + B) := by
        have : (f 1)⁻¹ * f (g x) = (f 1)⁻¹ * (x * ((f (g x))⁻¹ * x)⁻¹) := by group
        rw [this]
        refine (len_mul _ _).trans (add_le_add le_rfl ((len_mul _ _).trans (add_le_add hx ?_)))
        exact (len_inv_le _).trans e2
      have e4 := Nat.mul_le_mul_left A e3
      refine e1.trans ?_
      have : A * r ≤ A * (wordLength (f 1)⁻¹ + 1 + B) * r := by
        apply Nat.mul_le_mul_right; nlinarith
      nlinarith [Nat.zero_le (B * r)]
    · intro y z hyz
      have a1 := hg y
      have a2 := hg z
      rw [← hyz] at a2
      simp only [wordDist] at a1 a2
      have : y⁻¹ * z = ((f (g y))⁻¹ * y)⁻¹ * ((f (g y))⁻¹ * z) := by group
      rw [this]
      exact (len_mul _ _).trans (add_le_add ((len_inv_le _).trans a1) a2)

/-- homomorphisms out of the group -/
def lift {K : Type} [Group K] (f : V → K) (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u) :
    PCGroup G →* K :=
  PresentedGroup.toGroup (f := f) (rels := relations G) (by
    rintro r ⟨u, v, huv, rfl⟩
    simp [hf u v huv])

lemma lift_gen {K : Type} [Group K] (f : V → K) (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u)
    (v : V) : lift f hf (generator G v) = f v := PresentedGroup.toGroup.of _

open Classical in
noncomputable def expo (G : SimpleGraph V) (v : V) : PCGroup G →* Multiplicative ℤ :=
  lift (fun u => if u = v then Multiplicative.ofAdd 1 else 1) (fun _ _ _ => mul_comm _ _)

lemma expo_gen (u v : V) [Decidable (u = v)] :
    expo G v (generator G u) = if u = v then Multiplicative.ofAdd 1 else 1 := by
  unfold expo; rw [lift_gen]; congr

lemma gen_inj : Function.Injective (generator G) := by
  classical
  intro u v h
  by_contra hne
  have := congrArg (expo G v) h
  rw [expo_gen, expo_gen] at this
  simp only [if_true, if_neg hne] at this
  exact absurd (Multiplicative.ofAdd.injective (this : Multiplicative.ofAdd (0:ℤ) = _)) (by norm_num)

/-- the exponent box gives many elements -/
lemma box_le [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    (s + 1) ^ Fintype.card V ≤ (ball G (Fintype.card V * s)).card := by
  classical
  let p : (V → Fin (s + 1)) → PCGroup G := fun e =>
    ((Finset.univ.toList : List V).map (fun v => generator G v ^ (e v : ℕ))).prod
  have hp : Function.Injective p := by
    intro e e' h
    funext v
    have key : ∀ e : V → Fin (s + 1), expo G v (p e) = Multiplicative.ofAdd ((e v : ℕ) : ℤ) := by
      intro e
      simp only [p, map_list_prod, List.map_map]
      have : ((Finset.univ.toList : List V).map
          ((expo G v) ∘ fun v => generator G v ^ (e v : ℕ))).prod
          = ∏ u : V, expo G v (generator G u ^ (e u : ℕ)) := Finset.prod_map_toList _ _
      rw [this, Finset.prod_eq_single v]
      · rw [map_pow, expo_gen]; simp [← ofAdd_nsmul]
      · intro b _ hb; rw [map_pow, expo_gen]; simp [hb]
      · simp
    have := congrArg (expo G v) h
    rw [key, key] at this
    have := Multiplicative.ofAdd.injective this
    exact Fin.ext (by exact_mod_cast this)
  have hlen : ∀ e, wordLength (p e) ≤ Fintype.card V * s := by
    intro e
    have : ∀ l : List V, wordLength (l.map (fun v => generator G v ^ (e v : ℕ))).prod
        ≤ l.length * s := by
      intro l
      induction l with
      | nil => simp [len_one]
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        refine (len_mul _ _).trans ?_
        have h1 := len_pow (G := G) a (e a)
        have h2 := (e a).is_lt
        nlinarith
    simpa [p] using this Finset.univ.toList
  calc (s + 1) ^ Fintype.card V = (Finset.univ : Finset (V → Fin (s + 1))).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn p (by intro e _; simpa using hlen e) hp.injOn

lemma comm_of_top (hG : ∀ u v, u ≠ v → G.Adj u v) (x y : PCGroup G) : x * y = y * x := by
  have h0 : ∀ u v, Commute (generator G u) (generator G v) := by
    intro u v
    by_cases h : u = v
    · subst h; exact Commute.refl _
    · have : (PresentedGroup.mk (relations G)) (FreeGroup.of u * FreeGroup.of v *
        (FreeGroup.of v * FreeGroup.of u)⁻¹) = 1 :=
        PresentedGroup.one_of_mem ⟨u, v, hG u v h, rfl⟩
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this
  have hcl : Subgroup.closure (Set.range (generator G)) = ⊤ :=
    PresentedGroup.closure_range_of (relations G)
  have h1 : ∀ u, ∀ y, Commute (generator G u) y := by
    intro u y
    have : y ∈ Subgroup.centralizer {generator G u} := by
      have h : Subgroup.closure (Set.range (generator G)) ≤ Subgroup.centralizer {generator G u} := by
        rw [Subgroup.closure_le]; rintro _ ⟨v, rfl⟩
        simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
        exact (h0 v u)
      exact h (hcl ▸ Subgroup.mem_top y)
    exact (Subgroup.mem_centralizer_singleton_iff.1 this).symm
  have : x ∈ Subgroup.centralizer {y} := by
    have h : Subgroup.closure (Set.range (generator G)) ≤ Subgroup.centralizer {y} := by
      rw [Subgroup.closure_le]; rintro _ ⟨v, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact h1 v y
    exact h (hcl ▸ Subgroup.mem_top x)
  exact Subgroup.mem_centralizer_singleton_iff.1 this

lemma ball_le_of_top [Fintype V] (hG : ∀ u v, u ≠ v → G.Adj u v) (r : ℕ) :
    (ball G r).card ≤ (2 * r + 1) ^ Fintype.card V := by
  classical
  let _ : CommGroup (PCGroup G) := { (inferInstance : Group (PCGroup G)) with
    mul_comm := comm_of_top hG }
  have key : ∀ l : List (V × Bool), ∃ e : V → ℤ, (∀ v, |e v| ≤ l.length) ∧
      ev G l = ∏ v, generator G v ^ e v := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp, by simp [ev, ← FreeGroup.one_eq_mk]⟩
    | cons a l ih =>
      obtain ⟨e, he, hl⟩ := ih
      obtain ⟨v, b⟩ := a
      refine ⟨fun u => (if u = v then (if b then 1 else -1) else 0) + e u, ?_, ?_⟩
      · intro u
        refine (abs_add_le _ _).trans ?_
        have h2 := he u
        have h1 : |(if u = v then (if b then (1:ℤ) else -1) else 0)| ≤ 1 := by
          split_ifs <;> simp
        push_cast [List.length_cons]; linarith
      · have h1 : ev G ((v, b) :: l) = ev G [(v, b)] * ev G l := ev_append [(v, b)] l
        rw [h1, hl]
        simp only [zpow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single v]
        · cases b
          · have : ev G [(v, false)] = (ev G [(v, true)])⁻¹ := by
              simp [ev, ← map_inv, FreeGroup.inv_mk, FreeGroup.invRev]
            simp [this, gen_eq]
          · simp [gen_eq]
        · intro b _ hb; simp [hb]
        · simp
  have hsub : ball G r ⊆ (Fintype.piFinset (fun _ : V => Finset.Icc (-(r:ℤ)) r)).image
      (fun e => ∏ v, generator G v ^ e v) := by
    intro g hg
    rw [mem_ball] at hg
    obtain ⟨l, hl, rfl⟩ := exists_word g
    obtain ⟨e, he, h⟩ := key l
    refine Finset.mem_image.2 ⟨e, ?_, h.symm⟩
    rw [Fintype.mem_piFinset]
    intro v
    rw [Finset.mem_Icc, ← abs_le]
    exact (he v).trans (by exact_mod_cast hl ▸ hg)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
  apply Nat.pow_le_pow_left; omega

/-- two different non-adjacent vertices: retraction to a free group of rank 2 -/
lemma exists_free {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ ψ : PCGroup G →* FreeGroup Bool, ψ (generator G u) = FreeGroup.of true ∧
      ψ (generator G v) = FreeGroup.of false := by
  classical
  have hn' : ¬ G.Adj v u := fun h => hn h.symm
  refine ⟨lift (fun w => if w = u then FreeGroup.of true else
    if w = v then FreeGroup.of false else 1) ?_, ?_, ?_⟩
  · intro a b hab
    have := hab.ne
    by_cases h1 : a = u <;> by_cases h2 : b = u <;> by_cases h3 : a = v <;> by_cases h4 : b = v <;>
      simp_all
  · rw [lift_gen]; simp
  · rw [lift_gen]; simp [huv.symm]

lemma not_comm {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ¬ Commute (generator G u) (generator G v) := by
  obtain ⟨ψ, h1, h2⟩ := exists_free huv hn
  intro h
  have := h.map ψ
  rw [h1, h2] at this
  exact absurd this.eq (by decide)

lemma mk_pos_inj {l m : List Bool}
    (h : FreeGroup.mk (l.map (fun b => (b, true))) = FreeGroup.mk (m.map (fun b => (b, true)))) :
    l = m := by
  have hr : ∀ l : List Bool, FreeGroup.IsReduced (l.map (fun b => (b, true))) := by
    intro l
    unfold FreeGroup.IsReduced
    rw [List.isChain_map]
    induction l with
    | nil => exact List.isChain_nil
    | cons a l ih => cases l with
      | nil => exact List.isChain_singleton a
      | cons b l => exact List.isChain_cons_cons.2 ⟨fun _ => rfl, ih⟩
  have h2 := congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hr l).reduce_eq, (hr m).reduce_eq] at h2
  exact List.map_injective_iff.2 (fun a b hab => (Prod.ext_iff.1 hab).1) h2

lemma two_pow_le [Finite V] {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) (s : ℕ) :
    2 ^ s ≤ (ball G s).card := by
  classical
  obtain ⟨ψ, h1, h2⟩ := exists_free huv hn
  let p : List Bool → PCGroup G := fun l =>
    (l.map (fun b => generator G (if b then u else v))).prod
  have hψ : ∀ l, ψ (p l) = FreeGroup.mk (l.map (fun b => (b, true))) := by
    intro l
    induction l with
    | nil => simp [p, ← FreeGroup.one_eq_mk]
    | cons a l ih =>
      have e1 : p (a :: l) = generator G (if a then u else v) * p l := by simp [p]
      have e2 : ψ (generator G (if a then u else v)) = FreeGroup.mk [(a, true)] := by
        cases a
        · exact h2
        · exact h1
      rw [e1, map_mul, ih, e2, FreeGroup.mul_mk]; rfl
  have hlen : ∀ l, wordLength (p l) ≤ l.length := by
    intro l
    induction l with
    | nil => simp [p, len_one]
    | cons a l ih =>
      have e1 : p (a :: l) = generator G (if a then u else v) * p l := by simp [p]
      rw [e1, List.length_cons]
      have := len_gen (G := G) (if a then u else v)
      have := len_mul (generator G (if a then u else v)) (p l)
      omega
  calc 2 ^ s = (Finset.univ : Finset (Fin s → Bool)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (fun w => p (List.ofFn w))
        (by intro w _; simpa using hlen (List.ofFn w))
        (by
          intro w _ w' _ h
          have := congrArg ψ h
          simp only [hψ] at this
          exact List.ofFn_injective (mk_pos_inj this))

lemma exp_poly (M K n : ℕ) : ∃ s : ℕ, M * (K * (s + 1)) ^ n < 2 ^ s := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt n (r := (2:ℝ)) (by norm_num)
  have h' := (h.comp (Filter.tendsto_add_atTop_nat 1)).const_mul ((M:ℝ) * K ^ n * 2)
  rw [mul_zero] at h'
  obtain ⟨s, hs⟩ := (h'.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨s, ?_⟩
  have hp : (0:ℝ) < 2 ^ (s + 1) := by positivity
  simp only [Function.comp] at hs
  rw [← mul_div_assoc, div_lt_one hp, pow_succ] at hs
  have : (M:ℝ) * (K * (s + 1)) ^ n < 2 ^ s := by
    rw [mul_pow]; push_cast at hs; nlinarith
  exact_mod_cast this

lemma deg_le {M K m n : ℕ} (h : ∀ s : ℕ, (s + 1) ^ m ≤ M * (K * (s + 1)) ^ n) : m ≤ n := by
  by_contra hlt
  push Not at hlt
  have := h (M * K ^ n)
  rw [mul_pow, ← mul_assoc] at this
  have h2 : (M * K ^ n + 1) ^ (n + 1) ≤ (M * K ^ n + 1) ^ m := Nat.pow_le_pow_right (by omega) hlt
  have h3 : 0 < (M * K ^ n + 1) ^ n := by positivity
  rw [pow_succ] at h2
  nlinarith

lemma dom_top [Fintype V] [Fintype W] (hH : ∀ u v, u ≠ v → H.Adj u v) (h : Dom G H) :
    (∀ u v, u ≠ v → G.Adj u v) ∧ Fintype.card V ≤ Fintype.card W := by
  obtain ⟨c, M, h⟩ := h
  have hb : ∀ r, (ball G r).card ≤ M * ((2 * c + 1) * (r + 1)) ^ Fintype.card W := by
    intro r
    refine (h r).trans (Nat.mul_le_mul_left _ ((ball_le_of_top hH _).trans ?_))
    apply Nat.pow_le_pow_left; nlinarith
  constructor
  · intro u v huv
    by_contra hn
    obtain ⟨s, hs⟩ := exp_poly M (2 * c + 1) (Fintype.card W)
    exact absurd ((two_pow_le huv hn s).trans (hb s)) (by omega)
  · refine deg_le (M := M) (K := (2 * c + 1) * (Fintype.card V + 1)) (fun s => ?_)
    refine (box_le G s).trans ((hb _).trans (Nat.mul_le_mul_left _ ?_))
    apply Nat.pow_le_pow_left
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith

lemma top_of_comm (h : ∀ x y : PCGroup G, x * y = y * x) : ∀ u v, u ≠ v → G.Adj u v := by
  intro u v huv
  by_contra hn
  exact not_comm huv hn (h _ _)

def toExt (G : SimpleGraph V) : G ↪g extensionGraph G where
  toFun v := ⟨generator G v, v, 1, by simp⟩
  inj' u v h := gen_inj (congrArg Subtype.val h)
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hn
      exact not_comm (fun h => h1 (by subst h; rfl)) hn h2
    · intro h
      refine ⟨fun he => h.ne (gen_inj (congrArg Subtype.val he)), ?_⟩
      have : (PresentedGroup.mk (relations G)) (FreeGroup.of u * FreeGroup.of v *
        (FreeGroup.of v * FreeGroup.of u)⁻¹) = 1 := PresentedGroup.one_of_mem ⟨u, v, h, rfl⟩
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this

theorem final : ∀ (V W : Type) [Finite V] [Finite W] (Δ : SimpleGraph V) (Γ : SimpleGraph W),
    QuasiIsometric Δ Γ →
    ((∀ x y : PCGroup Δ, x * y = y * x) ∨ (∀ x y : PCGroup Γ, x * y = y * x)) →
    Nonempty (Δ ≃g Γ) ∧ Nonempty (PCGroup Δ ≃* PCGroup Γ) ∧
      Nonempty (Δ ↪g extensionGraph Γ) ∧ Nonempty (Γ ↪g extensionGraph Δ) := by
  intro V W _ _ Δ Γ hq hc
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨d1, d2⟩ := dom_of_qi hq
  have hboth : (∀ u v, u ≠ v → Δ.Adj u v) ∧ (∀ u v, u ≠ v → Γ.Adj u v) := by
    rcases hc with h | h
    · exact ⟨top_of_comm h, (dom_top (top_of_comm h) d2).1⟩
    · exact ⟨(dom_top (top_of_comm h) d1).1, top_of_comm h⟩
  have hcard : Fintype.card V = Fintype.card W :=
    le_antisymm (dom_top hboth.2 d1).2 (dom_top hboth.1 d2).2
  let e : V ≃ W := Fintype.equivOfCardEq hcard
  let i : Δ ≃g Γ := ⟨e, by
    intro a b
    exact ⟨fun h => hboth.1 _ _ (fun hab => h.ne (congrArg e hab)),
      fun h => hboth.2 _ _ (fun hab => h.ne (e.injective hab))⟩⟩
  refine ⟨⟨i⟩, ⟨?_⟩, ⟨(toExt Γ).comp i.toEmbedding⟩, ⟨(toExt Δ).comp i.symm.toEmbedding⟩⟩
  have c1 : ∀ u v, Δ.Adj u v → generator Γ (e u) * generator Γ (e v)
      = generator Γ (e v) * generator Γ (e u) := fun _ _ _ => comm_of_top hboth.2 _ _
  have c2 : ∀ u v, Γ.Adj u v → generator Δ (e.symm u) * generator Δ (e.symm v)
      = generator Δ (e.symm v) * generator Δ (e.symm u) := fun _ _ _ => comm_of_top hboth.1 _ _
  refine MonoidHom.toMulEquiv (lift (fun v => generator Γ (e v)) c1)
    (lift (fun v => generator Δ (e.symm v)) c2) ?_ ?_
  · apply PresentedGroup.ext
    intro x
    change lift _ c2 (lift _ c1 (generator Δ x)) = generator Δ x
    rw [lift_gen, lift_gen]; simp
  · apply PresentedGroup.ext
    intro x
    change lift _ c1 (lift _ c2 (generator Γ x)) = generator Γ x
    rw [lift_gen, lift_gen]; simp

end OMAProof.S_arxiv_1803_00416_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416_c2.main := @OMAProof.S_arxiv_1803_00416_c2.final
