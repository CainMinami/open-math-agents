import OMAStatements.S_oeis_a135909_c2

open Equiv Equiv.Perm Finset PowerSeries
open OMA.S_oeis_a135909_c2

namespace CliqueBound

/-- 计入恒等置换的最优大小。 -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 9
  | 7 => 12
  | 8 => 16
  | n + 9 => 3 * b (n + 6)

lemma step (m : ℕ) (h : 6 ≤ m) : b (m + 3) = 3 * b m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show n + 6 + 3 = n + 9 by omega, b]

lemma grow (m : ℕ) : 3 * b m ≤ b (m + 3) := by
  by_cases h : 6 ≤ m
  · exact (step m h).ge
  interval_cases m <;> decide

lemma pos (m : ℕ) : 1 ≤ b m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 6 ≤ m
    · have := ih (m - 3) (by omega)
      have h := grow (m - 3)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ m)] at h
      omega
    interval_cases m <;> decide

lemma small_mul (k m : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 5) : k * b m ≤ b (k + m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 9 ≤ m
    · have h := ih (m - 3) (by omega)
      have e := step (m - 3) (by omega)
      have f := step (k + (m - 3)) (by omega)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ m)] at e
      rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 3 ≤ m)] at f
      rw [e, f, mul_left_comm]
      exact Nat.mul_le_mul_left _ h
    interval_cases k <;> interval_cases m <;> decide

lemma mul_bound (k m : ℕ) (hk : 3 ≤ k) : k * b m ≤ b (k + m) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk' : k ≤ 5
    · exact small_mul k m hk hk'
    have h := ih (k - 3) (by omega) (by omega)
    calc
      k * b m ≤ (3 * (k - 3)) * b m := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((k - 3) * b m) := mul_assoc ..
      _ ≤ 3 * b (k - 3 + m) := Nat.mul_le_mul_left _ h
      _ ≤ b (k - 3 + m + 3) := grow _
      _ = b (k + m) := by congr 1; omega

/-- 每一点至多有两个像时，最后两个点不能单独支撑非平凡偶置换。 -/
def d : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | m + 3 => 2 * d (m + 1)

lemma d_le (n : ℕ) : d n ≤ b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 7 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h := ih (m + 1) (by omega)
      have h₁ := grow (m + 1)
      have h₂ := grow (m + 4)
      change 3 * b (m + 1) ≤ b (m + 4) at h₁
      change 3 * b (m + 4) ≤ b (m + 7) at h₂
      change 2 * (2 * (2 * d (m + 1))) ≤ b (m + 7)
      omega
    interval_cases n <;> decide

lemma d_pos (n : ℕ) : 1 ≤ d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 3 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have := ih (m + 1) (by omega)
      rw [d]
      omega
    interval_cases n <;> decide

section Upper
variable {α : Type} [Fintype α] [DecidableEq α]

lemma three_points (p q : Perm α) (hp : sign p = 1) (hq : sign q = 1)
    (hne : p ≠ q) (U : Finset α) (hU : ∀ x, x ∉ U → p x = q x) : 3 ≤ U.card := by
  have hn : p⁻¹ * q ≠ 1 := by
    simpa only [Ne, inv_mul_eq_one] using hne
  have ht := two_le_card_support_of_ne_one hn
  have hs : (p⁻¹ * q).support ⊆ U := by
    intro x hx
    by_contra h
    exact (mem_support.mp hx) (by rw [mul_apply, ← hU x h]; exact p.symm_apply_apply x)
  have he : (p⁻¹ * q).support.card ≠ 2 := by
    intro e
    have := (card_support_eq_two.mp e).sign_eq
    rw [Perm.sign_mul, Perm.sign_inv, hp, hq, one_mul] at this
    exact (by decide : (1 : ℤˣ) ≠ -1) this
  have := card_le_card hs
  omega

def binary (S : Finset (Perm α)) : Prop :=
  ∀ x : α, (S.image fun p => p x).card ≤ 2

/-- 在 U 外全体置换取值相同。选取像集最大的点 x，
同一纤维中的置换在 x 的整个像集上都相同，故可同时删掉这些点。 -/
lemma upper (n : ℕ) (U : Finset α) (S : Finset (Perm α)) (hu : U.card = n)
    (he : ∀ p ∈ S, sign p = 1) (hc : ∀ p ∈ S, ∀ q ∈ S, p * q = q * p)
    (ha : ∀ p ∈ S, ∀ q ∈ S, ∀ x, x ∉ U → p x = q x) :
    S.card ≤ b n ∧ (binary S → S.card ≤ d n) := by
  classical
  induction n using Nat.strong_induction_on generalizing U S with
  | h n ih =>
    by_cases ht : S.card ≤ 1
    · exact ⟨ht.trans (pos n), fun _ => ht.trans (d_pos n)⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (lt_of_not_ge ht)
    have hn := three_points p q (he _ hp) (he _ hq) hpq U (ha _ hp _ hq)
    obtain ⟨z, hz⟩ : ∃ z, p z ≠ q z := by
      by_contra! h
      exact hpq (Equiv.ext h)
    let vals := fun x : α => S.image fun r => r x
    obtain ⟨x, _, hmax⟩ := univ.exists_max_image (fun x => (vals x).card) ⟨z, mem_univ _⟩
    let V := vals x
    have hk : 2 ≤ V.card := by
      apply le_trans _ (hmax z (mem_univ _))
      exact one_lt_card.mpr ⟨p z, mem_image_of_mem _ hp, q z, mem_image_of_mem _ hq, hz⟩
    have commute_at (f) (hf : f ∈ S) (g) (hg : g ∈ S) : f (g x) = g (f x) :=
      Equiv.congr_fun (hc f hf g hg) x
    have hv : V ⊆ U := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
      by_contra h
      have hle : V.card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha' c hc'
        obtain ⟨f, hf, rfl⟩ := mem_image.mp ha'
        obtain ⟨g, hg, rfl⟩ := mem_image.mp hc'
        apply r.injective
        rw [commute_at r hr f hf, commute_at r hr g hg]
        exact ha f hf g hg _ h
      omega
    let m := n - V.card
    have hvn := card_le_card hv
    have hm : m < n := by unfold m; omega
    have hsum : V.card + m = n := by unfold m; omega
    have hsplit (B : ℕ) (hb : binary S → d m ≤ B)
        (hb' : ¬binary S → b m ≤ B) : S.card ≤ V.card * B := by
      rw [card_eq_sum_card_image (fun r : Perm α => r x) S]
      refine le_trans (sum_le_sum (g := fun _ => B) ?_) (by simp [V, vals])
      intro y _
      let T := S.filter fun r => r x = y
      have hsub : T ⊆ S := filter_subset _ _
      have hT : ∀ f ∈ T, ∀ g ∈ T, ∀ a, a ∉ U \ V → f a = g a := by
        intro f hf g hg a ha'
        by_cases hav : a ∈ V
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp hav
          rw [commute_at f (hsub hf) r hr, commute_at g (hsub hg) r hr,
            (mem_filter.mp hf).2, (mem_filter.mp hg).2]
        exact ha f (hsub hf) g (hsub hg) a (fun h => ha' (mem_sdiff.mpr ⟨h, hav⟩))
      have hi := ih m hm (U \ V) T (by rw [card_sdiff_of_subset hv, hu])
        (fun f hf => he f (hsub hf)) (fun f hf g hg => hc f (hsub hf) g (hsub hg)) hT
      by_cases hbin : binary S
      · exact (hi.2 (fun a => (card_le_card (image_mono _ hsub)).trans (hbin a))).trans (hb hbin)
      exact hi.1.trans (hb' hbin)
    by_cases hbin : binary S
    · have hk' : V.card = 2 := le_antisymm (hbin x) hk
      have hd := hsplit (d m) (fun _ => le_rfl) (fun h => (h hbin).elim)
      have e : d n = V.card * d m := by
        rw [hk'] at hsum ⊢
        obtain ⟨t, ht⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
        rw [ht, d, show m = t + 1 by omega]
      rw [← e] at hd
      exact ⟨hd.trans (d_le n), fun _ => hd⟩
    have hk' : 3 ≤ V.card := by
      by_contra! h
      exact hbin (fun a => (hmax a (mem_univ _)).trans (Nat.le_of_lt_succ h))
    have h := mul_bound V.card m hk'
    rw [hsum] at h
    exact ⟨(hsplit (b m) (fun _ => d_le m) (fun _ => le_rfl)).trans h,
      fun h => (hbin h).elim⟩

end Upper

/-- 在 n 个点上构造 k 个两两交换的偶置换，允许恒等置换。 -/
def Realizes (n k : ℕ) : Prop :=
  ∃ f : Fin k → Perm (Fin n), Function.Injective f ∧
    (∀ i, sign (f i) = 1) ∧ ∀ i j, f i * f j = f j * f i

lemma transport {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {n k : ℕ}
    (hα : Fintype.card α = n) (hι : Fintype.card ι = k)
    (f : ι → Perm α) (hi : Function.Injective f) (he : ∀ i, sign (f i) = 1)
    (hc : ∀ i j, f i * f j = f j * f i) : Realizes n k := by
  let e := Fintype.equivFinOfCardEq hα
  let g := (Fintype.equivFinOfCardEq hι).symm
  refine ⟨fun i => e.permCongr (f (g i)), e.permCongr.injective.comp (hi.comp g.injective),
    fun i => (sign_permCongr _ _).trans (he _), ?_⟩
  intro i j
  rw [← permCongr_mul, ← permCongr_mul, hc]

lemma joinBlocks {n k m l : ℕ} (a : Realizes n k) (c : Realizes m l) :
    Realizes (n + m) (k * l) := by
  obtain ⟨f, hf, ef, cf⟩ := a
  obtain ⟨g, hg, eg, cg⟩ := c
  apply transport (α := Fin n ⊕ Fin m) (ι := Fin k × Fin l) (by simp) (by simp)
    (fun i => Equiv.sumCongr (f i.1) (g i.2))
  · intro i j h
    have h' : (f i.1, g i.2) = (f j.1, g j.2) := sumCongrHom_injective h
    exact Prod.ext (hf (congrArg Prod.fst h')) (hg (congrArg Prod.snd h'))
  · intro i
    rw [sign_sumCongr, ef, eg, one_mul]
  · intro i j
    rw [sumCongr_mul, sumCongr_mul, cf, cg]

lemma translations (α : Type) [AddCommGroup α] [Fintype α] [DecidableEq α]
    (n : ℕ) (h : Fintype.card α = n) (he : ∀ i : α, sign (Equiv.addLeft i) = 1) :
    Realizes n n := by
  refine transport h h Equiv.addLeft ?_ he ?_
  · intro i j hij
    have ht : i + 0 = j + 0 := Equiv.congr_fun hij 0
    simpa using ht
  · intro i j
    ext x
    change i + (j + x) = j + (i + x)
    exact add_left_comm ..

lemma oddBlock (n : ℕ) [NeZero n] (h : ∀ x : Fin n, ∃ y, y + y = x) :
    Realizes n n := by
  apply translations (Fin n) n (Fintype.card_fin n)
  intro x
  obtain ⟨y, rfl⟩ := h x
  have e : Equiv.addLeft (y + y) = Equiv.addLeft y * Equiv.addLeft y := by
    apply Equiv.ext
    intro z
    exact add_assoc y y z
  rw [e, Perm.sign_mul, Int.units_mul_self]

lemma block3 : Realizes 3 3 := oddBlock 3 (by decide)

lemma block4 : Realizes 4 4 := by
  apply translations (Fin 2 × Fin 2) 4 (by simp)
  rintro ⟨x, y⟩
  have e : Equiv.addLeft (x, y) =
      Equiv.prodCongrLeft (fun _ : Fin 2 => Equiv.addLeft x) *
      Equiv.prodCongrRight (fun _ : Fin 2 => Equiv.addLeft y) := by
    exact Equiv.ext fun z => rfl
  rw [e, Perm.sign_mul, sign_prodCongrLeft, sign_prodCongrRight]
  simp only [prod_const, card_univ, Fintype.card_fin, sq, Int.units_mul_self, one_mul]

lemma single (n : ℕ) : Realizes n 1 :=
  ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _, fun _ => Perm.sign_one, fun _ _ => rfl⟩

lemma realize_b (n : ℕ) : Realizes n (b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 9 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h := joinBlocks block3 (ih (m + 6) (by omega))
      rw [show 3 + (m + 6) = m + 9 by omega] at h
      rw [b]
      exact h
    interval_cases n
    · exact single 0
    · exact single 1
    · exact single 2
    · exact block3
    · exact block4
    · exact oddBlock 5 (by decide)
    · exact joinBlocks block3 block3
    · exact joinBlocks block3 block4
    · exact joinBlocks block4 block4

lemma clique_upper (n k : ℕ) (h : IsCliqueSize n k) : k ≤ b n - 1 := by
  classical
  classical
  obtain ⟨S, rfl, hid, hc⟩ := h
  let T := insert (1 : alternatingGroup (Fin n)) S
  have hT : ∀ p ∈ T, ∀ q ∈ T, p * q = q * p := by
    intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hq with rfl | hq
    · simp
    exact hc _ hp _ hq
  let V : Finset (Perm (Fin n)) := T.image Subtype.val
  have hE : ∀ p ∈ V, sign p = 1 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact x.property
  have hC : ∀ p ∈ V, ∀ q ∈ V, p * q = q * p := by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    exact congrArg Subtype.val (hT x hx y hy)
  have hu := (upper n univ V (by simp) hE hC (by simp)).1
  have hv : V.card = S.card + 1 :=
    (card_image_of_injective T Subtype.val_injective).trans (card_insert_of_notMem hid)
  omega

lemma value (n : ℕ) : a n = b n - 1 := by
  classical
  obtain ⟨f, hi, he, hc⟩ := realize_b n
  let g : Fin (b n) → alternatingGroup (Fin n) := fun i => ⟨f i, he i⟩
  have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  let S := univ.image g
  have hs : S.card = b n := by simp [S, card_image_of_injective _ hg]
  have h : IsCliqueSize n (S.erase 1).card := by
    refine ⟨S.erase 1, rfl, notMem_erase _ _, ?_⟩
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_of_mem_erase hp : p ∈ S)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_of_mem_erase hq : q ∈ S)
    exact Subtype.ext (hc i j)
  have hb : BddAbove {k | IsCliqueSize n k} := ⟨b n - 1, fun k hk => clique_upper n k hk⟩
  apply le_antisymm
  · exact csSup_le ⟨_, h⟩ (fun k hk => clique_upper n k hk)
  refine le_trans ?_ (le_csSup hb h)
  by_cases h1 : (1 : alternatingGroup (Fin n)) ∈ S
  · rw [card_erase_of_mem h1, hs]
  rw [erase_eq_of_notMem h1, hs]
  omega

lemma recurrence (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  have h := step (n - 3) (by omega)
  have h' := step (n - 4) (by omega)
  rw [show n - 3 + 3 = n by omega] at h
  rw [show n - 4 + 3 = n - 1 by omega] at h'
  have h₁ := pos (n - 3)
  have h₂ := pos (n - 4)
  simp only [value]
  omega

/-- 分母乘法化成系数平移，保留分子在 8 和 9 次的修正项。 -/
lemma series :
    mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (- X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : PowerSeries ℤ) := by
  let F := mk (fun n => (a n : ℤ))
  calc
    _ = F - F * X ^ 1 - (F * X ^ 3 + F * X ^ 3 + F * X ^ 3) +
        (F * X ^ 4 + F * X ^ 4 + F * X ^ 4) := by unfold F; ring
    _ = X ^ 3 + X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 - X ^ 6 + X ^ 8 - X ^ 9 := by
      ext n
      simp only [F, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
      by_cases hn : 10 ≤ n
      · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega),
          if_pos (show 4 ≤ n by omega), if_neg (show n ≠ 3 by omega),
          if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
          if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 8 by omega),
          if_neg (show n ≠ 9 by omega)]
        linarith only [recurrence n hn]
      simp only [value]
      interval_cases n <;> decide
    _ = _ := by ring

end CliqueBound

theorem OMA.solution : type_of% @OMA.S_oeis_a135909_c2.main :=
  ⟨CliqueBound.recurrence, CliqueBound.series⟩
