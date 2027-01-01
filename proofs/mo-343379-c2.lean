import OMAStatements.S_mo_343379_c2

open Finset OMA.S_mo_343379_c2
namespace BoundedMapping
noncomputable section
open scoped Classical
variable {n m : ℕ}

private def target (n k : ℕ) : Finset (Fin n) :=
  if h : k ≤ n then univ.map (Fin.castLEEmb h) else ∅

private theorem perm_exists (s : Finset (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), s.map e.toEmbedding = target n s.card := by
  apply Equiv.Perm.exists_map_finset_eq
  have h : s.card ≤ n := by simpa using card_le_univ s
  simp [target, h]

private def perm (s : Finset (Fin n)) := (perm_exists s).choose

private def block (f : Fin n → Fin n) (a : Finset (Quotient (components f))) :=
  univ.filter fun x => Quotient.mk (components f) x ∈ a

private def code (f : Fin n → Fin n) (a : Finset (Quotient (components f))) :=
  ((block f a).card, fun x => perm (block f a) (f x))

private theorem recover (f : Fin n → Fin n) (a : Finset (Quotient (components f))) :
    block f a = univ.filter fun x => (code f a).2 x ∈ target n (code f a).1 := by
  ext x
  have he : Quotient.mk (components f) x = Quotient.mk (components f) (f x) :=
    Quotient.sound (Relation.EqvGen.rel x (f x) rfl)
  unfold code
  dsimp only
  rw [← (show (block f a).map (perm (block f a)).toEmbedding = _ from
    (perm_exists (block f a)).choose_spec)]
  simp [block, he]

private theorem unique_code {f g : Fin n → Fin n}
    {a : Finset (Quotient (components f))} {b : Finset (Quotient (components g))}
    (h : code f a = code g b) :
    (⟨f,a⟩ : Σ u : Fin n → Fin n, Finset (Quotient (components u))) = ⟨g,b⟩ := by
  have hs : block f a = block g b := by rw [recover f a, h, ← recover g b]
  have hf : f = g := by
    funext x
    have hx := congrFun (congrArg Prod.snd h) x
    change perm (block f a) (f x) = perm (block g b) (g x) at hx
    rw [hs] at hx
    exact (perm _).injective hx
  subst g
  have ha : a = b := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    simpa [block] using (show x ∈ block f a ↔ x ∈ block f b by rw [hs])
  rw [ha]

private theorem moment (n m : ℕ) :
    ∑ f ∈ maps n m, 2 ^ countC f ≤ (n+1) * (maps n m).card := by
  let s := (maps n m).sigma fun f => (univ : Finset (Quotient (components f))).powerset
  have h : s.card ≤ ((range (n+1)) ×ˢ maps n m).card := by
    apply card_le_card_of_injOn (fun p => code p.1 p.2)
    · rintro ⟨f,a⟩ hp
      have hf := (mem_sigma.mp hp).1
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
      · simpa [code] using card_le_univ (block f a)
      · refine mem_filter.mpr ⟨mem_univ _, fun y => ?_⟩
        let e := perm (block f a)
        change (univ.filter fun x => e (f x) = y).card ≤ m
        simp only [← Equiv.eq_symm_apply]
        exact (mem_filter.mp hf).2 (e.symm y)
    · rintro ⟨f,a⟩ _ ⟨g,b⟩ _ h
      exact unique_code h
  simpa [s, card_sigma, countC] using h

private theorem cover (f : Fin n → Fin n) : n ≤ countC f * largest f := by
  let q := Quotient.mk (components f)
  calc
    n = ∑ y, (univ.filter fun x => q x = y).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _y : Quotient (components f), largest f :=
      sum_le_sum fun y hy => le_sup (f := fun z => (univ.filter fun x => q x = z).card) hy
    _ = _ := by simp [countC]

private theorem excess (k c : ℕ) : 2^k * (c-k) ≤ 2^c := by
  by_cases h : k ≤ c
  · calc
      _ ≤ 2^k * 2^(c-k) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private theorem count_sum (n m : ℕ) :
    ∑ f ∈ maps n m, countC f ≤ (Nat.clog 2 (n+1) + 1) * (maps n m).card := by
  let k := Nat.clog 2 (n+1)
  have he : ∑ f ∈ maps n m, (countC f - k) ≤ (maps n m).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
    rw [mul_sum]
    exact (sum_le_sum fun f _ => excess k (countC f)).trans
      ((moment n m).trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)))
  calc
    _ ≤ ∑ f ∈ maps n m, (k + (countC f - k)) := sum_le_sum fun f _ => by omega
    _ ≤ (maps n m).card * k + (maps n m).card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left he _
    _ = _ := by unfold k; ring

end
end BoundedMapping

open BoundedMapping

private theorem bounds : ∀ n m : ℕ, 1 ≤ m →
    (maps n m).Nonempty ∧
    mean n m (fun f => (2 : ℝ) ^ countC f) ≤ (n : ℝ) + 1 ∧
    mean n m (fun f => countC f) ≤ (Nat.clog 2 (n+1) : ℝ) + 1 ∧
    ∀ t : ℕ, mean n m (fun f => if t * largest f < n then 1 else 0) ≤
      ((n : ℝ) + 1) / 2 ^ t := by
  classical
  intro n m hm
  have hn : (maps n m).Nonempty := by
    refine ⟨id, mem_filter.mpr ⟨mem_univ _, fun y => ?_⟩⟩
    have h : (univ.filter fun x => id x = y) = {y} := by ext; simp
    rw [h, card_singleton]
    exact hm
  have hp : (0 : ℝ) < (maps n m).card := by exact_mod_cast card_pos.mpr hn
  refine ⟨hn, ?_, ?_, fun t => ?_⟩
  · unfold mean
    apply (div_le_iff₀ hp).mpr
    dsimp only
    exact_mod_cast moment n m
  · unfold mean
    apply (div_le_iff₀ hp).mpr
    dsimp only
    exact_mod_cast count_sum n m
  · unfold mean
    apply (div_le_div_iff₀ hp (by positivity : (0 : ℝ) < 2^t)).mpr
    rw [sum_mul]
    refine le_trans (b := ∑ f ∈ maps n m, (2 : ℝ) ^ countC f) ?_ ?_
    · apply sum_le_sum
      intro f _
      split_ifs with h
      · rw [one_mul]
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        by_contra! hc
        exact (not_lt_of_ge ((cover f).trans (Nat.mul_le_mul_right _ hc.le))) h
      · rw [zero_mul]
        positivity
    · exact_mod_cast moment n m

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_343379_c2.main := by
  refine ⟨bounds, fun m hm => ?_⟩
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · unfold mean
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  · refine ((bounds n (m n) (hm n)).2.2.2 (2 * Nat.clog 2 (n+1))).trans ?_
    have h : (n : ℝ) + 1 ≤ 2 ^ Nat.clog 2 (n+1) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    rw [mul_comm 2, pow_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, sq]
    exact mul_self_le_mul_self (by positivity) h
