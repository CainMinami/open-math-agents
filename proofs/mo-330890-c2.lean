import OMAStatements.S_mo_330890_c2

open Finset OMA.S_mo_330890_c2

private theorem upper {k n r q : ℕ} (h : RamseyAt k n r)
    (bound : r.choose k ≤ q) : OnlineAt k n q := by
  suffices aux : ∀ (T E : Finset (Finset ℕ)) (c : Finset ℕ → Bool) (m : ℕ),
      (∀ e ∈ T, e.card = k ∧ e ∉ E) →
      (range r).powersetCard k ⊆ T ∪ E → T.card ≤ m → Force k n m E c by
    apply aux ((range r).powersetCard k) ∅ _ q
    · intro e he
      exact ⟨(mem_powersetCard.mp he).2, notMem_empty _⟩
    · simp
    · simpa using bound
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro E c m _ cover _
    obtain ⟨s, hs, hn, b, hb⟩ := h c
    refine Force.done s hn b fun e he => ⟨?_, hb e he⟩
    simpa using cover (powersetCard_mono hs he)
  | @insert e T he ih =>
    intro E c m good cover budget
    rw [card_insert_of_notMem he] at budget
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨size, fresh⟩ := good e (mem_insert_self _ _)
      refine Force.query e size fresh fun b => ih _ _ _ ?_ ?_ (by omega)
      · intro a ha
        obtain ⟨sz, out⟩ := good a (mem_insert_of_mem ha)
        exact ⟨sz, by simp [show a ≠ e from fun eq => he (eq ▸ ha), out]⟩
      · simpa [union_insert, insert_union] using cover

private theorem extendLabels (V D : Finset ℕ) (r : ℕ) (f : ℕ → ℕ)
    (inj : Set.InjOn f ↑V) (small : ∀ x ∈ V, f x < r)
    (room : (D ∪ V).card ≤ r) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑(D ∪ V : Finset ℕ) ∧
      (∀ x ∈ D ∪ V, g x < r) ∧ ∀ x ∈ V, g x = f x := by
  induction D using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact ⟨f, inj, small, fun _ _ => rfl⟩
  | @insert a D _ ih =>
    rw [insert_union] at room ⊢
    by_cases ha : a ∈ D ∪ V
    · rw [insert_eq_of_mem ha] at room ⊢
      exact ih room
    rw [card_insert_of_notMem ha] at room
    obtain ⟨g, gi, gs, ge⟩ := ih (by omega)
    obtain ⟨z, hz, out⟩ := exists_mem_notMem_of_card_lt_card
      (s := (D ∪ V).image g) (t := range r) (by
        rw [card_image_of_injOn gi, card_range]
        omega)
    have keep : ∀ x ∈ D ∪ V, Function.update g a z x = g x := by
      intro x hx
      exact Function.update_of_ne (show x ≠ a from fun eq => ha (eq ▸ hx)) _ _
    refine ⟨Function.update g a z, ?_, ?_, fun x hx =>
      (keep x (mem_union_right _ hx)).trans (ge x hx)⟩
    · intro x h₁ y h₂ eq
      rcases mem_insert.mp h₁ with rfl | hx <;> rcases mem_insert.mp h₂ with rfl | hy
      · rfl
      · rw [Function.update_self, keep y hy] at eq
        exact (out (mem_image.mpr ⟨y, hy, eq.symm⟩)).elim
      · rw [keep x hx, Function.update_self] at eq
        exact (out (mem_image.mpr ⟨x, hx, eq⟩)).elim
      · rw [keep x hx, keep y hy] at eq
        exact gi hx hy eq
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa using mem_range.mp hz
      · rw [keep x hx]
        exact gs x hx

private theorem lower {k n r q : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (bad : ¬ RamseyAt k n r) (budget : k * q ≤ r) : ¬ OnlineAt k n q := by
  unfold RamseyAt at bad
  push Not at bad
  obtain ⟨d, hd⟩ := bad
  suffices aux : ∀ {m E c}, Force k n m E c → ∀ (V : Finset ℕ) (f : ℕ → ℕ),
      Set.InjOn f ↑V → (∀ x ∈ V, f x < r) →
      V.card + k * m ≤ r → (∀ e ∈ E, e ⊆ V ∧ c e = d (e.image f)) → False by
    intro h
    exact aux h ∅ id (by simp) (by simp) (by simpa) (by simp)
  intro m E c h
  induction h with
  | done s hs b win =>
    intro V f inj _small _ known
    have sub : s ⊆ V := by
      intro x hx
      obtain ⟨e, xe, es, ek⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
        (n := k) (by simp; omega) (by omega)
      exact (known e (win e (mem_powersetCard.mpr ⟨es, ek⟩)).1).1
        (xe (mem_singleton_self x))
    have size : (s.image f).card = n :=
      (card_image_of_injOn (inj.mono (by exact_mod_cast sub))).trans hs
    have inside : s.image f ⊆ range r := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (_small x (sub hx))
    obtain ⟨t, ht, diff⟩ := hd _ inside size b
    obtain ⟨ts, tk⟩ := mem_powersetCard.mp ht
    obtain ⟨e, es, rfl⟩ := subset_image_iff.mp ts
    rw [card_image_of_injOn (inj.mono (by exact_mod_cast es.trans sub))] at tk
    obtain ⟨he, col⟩ := win e (mem_powersetCard.mpr ⟨es, tk⟩)
    exact diff ((known e he).2.symm.trans col)
  | @query m E c e size fresh _ ih =>
    intro V f inj small room known
    rw [Nat.mul_succ] at room
    have bound := card_union_le e V
    obtain ⟨g, gi, gs, ge⟩ := extendLabels V e r f inj small (by omega)
    apply ih (d (e.image g)) (e ∪ V) g gi gs (by omega)
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨subset_union_left, by simp⟩
    obtain ⟨tv, col⟩ := known t ht
    have eq : t.image g = t.image f := image_congr (fun x hx => ge x (tv hx))
    refine ⟨tv.trans subset_union_right, ?_⟩
    rw [Function.update_of_ne (show t ≠ e from fun h => fresh (h ▸ ht)), eq, col]

theorem OMA.solution : type_of% @OMA.S_mo_330890_c2.main := by
  constructor
  · intro k n r hk hn
    exact ⟨fun h => upper h le_rfl, fun h => lower hk hn h (Nat.mul_div_le r k)⟩
  intro C _
  constructor
  · intro h
    filter_upwards [h] with n hn
    apply upper hn
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← pow_mul, show C * n ^ 2 * 3 = 3 * C * n ^ 2 by ring]
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop 3] with n hn hn3
    exact lower le_rfl hn3 hn (Nat.mul_div_le _ _)
