import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R5

/-
Proof of `MeynielConjecture.meyniel_conjecture.R5.H1` (Aigner-Fromme 1984):
every connected 2-regular graph `G` on `Fin n` (`4 ≤ n`) has `copNumber G ≤ 2`,
hence `(copNumber G : ℝ) ≤ 2 * Real.sqrt n`.

Proof outline:
1. Using 2-regularity, define `otherNbr x y` as the unique neighbor of `x` distinct
   from `y` (for `G.Adj x y`), and iterate `f 0 = 0`, `f 1 = a`, `f (k + 2) = otherNbr (f (k+1)) (f k)`.
2. By pigeonhole and backward stepping via `otherNbr`, the minimal return time `L ≥ 3`
   with `f L = f 0` gives a closed-under-adjacency set `{f 0, ..., f (L-1)}`, which by
   connectedness equals all of `Fin n`, so `L = n` and `f` is a bijection on `Fin n`.
3. Two-cop pursuit strategy: Cop 0 remains permanently at `f 0`, while Cop 1 sweeps
   `f 0 → f 1 → ... → f (n - 1)`. By backward induction on `n - k`, any robber at
   `f j` with `k ≤ j < n` is caught within `n - k` rounds.
4. Hence `copNumber G ≤ 2 ≤ 2 * Real.sqrt n`.
-/

open SimpleGraph Finset MeynielConjecture
open OMA.R_MeynielConjecture_meyniel_conjecture_R5

private lemma copNumber_le_two_of_two_regular {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn4 : 4 ≤ n) (hconn : G.Connected)
    (hreg : ∀ v : Fin n, G.degree v = 2) :
    copNumber G ≤ 2 := by
  classical
  have hother_ex : ∀ x y : Fin n, G.Adj x y →
      ∃ z : Fin n, G.Adj x z ∧ z ≠ y ∧ ∀ w : Fin n, G.Adj x w → w = y ∨ w = z := by
    intro x y hxy
    have hy_in : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hcard : ((G.neighborFinset x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy_in]
      have h2 := hreg x
      change (G.neighborFinset x).card = 2 at h2
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard
    have hz_mem : z ∈ (G.neighborFinset x).erase y := hz_eq.symm ▸ Finset.mem_singleton_self z
    have ⟨hzy, hz_nbr⟩ := Finset.mem_erase.mp hz_mem
    refine ⟨z, (G.mem_neighborFinset x z).mp hz_nbr, hzy, fun w hxw => ?_⟩
    by_cases hwy : w = y
    · exact Or.inl hwy
    · right
      have hw_mem : w ∈ (G.neighborFinset x).erase y :=
        Finset.mem_erase.mpr ⟨hwy, (G.mem_neighborFinset x w).mpr hxw⟩
      rw [hz_eq, Finset.mem_singleton] at hw_mem
      exact hw_mem
  let otherNbr : Fin n → Fin n → Fin n := fun x y =>
    if h : G.Adj x y then Classical.choose (hother_ex x y h) else x
  have hother_spec : ∀ x y : Fin n, G.Adj x y →
      G.Adj x (otherNbr x y) ∧ otherNbr x y ≠ y ∧
      ∀ w : Fin n, G.Adj x w → w = y ∨ w = otherNbr x y := by
    intro x y hxy
    rw [show otherNbr x y = Classical.choose (hother_ex x y hxy) from dif_pos hxy]
    exact Classical.choose_spec (hother_ex x y hxy)
  have hother_inv : ∀ x y : Fin n, G.Adj x y → otherNbr x (otherNbr x y) = y := by
    intro x y hxy
    have h1 := hother_spec x y hxy
    have h2 := hother_spec x (otherNbr x y) h1.1
    rcases h2.2.2 y hxy with heq | heq
    · exact (h1.2.1 heq.symm).elim
    · exact heq.symm
  let v₀ : Fin n := ⟨0, by omega⟩
  have hv₀_pos : 0 < (G.neighborFinset v₀).card := by
    have h2 := hreg v₀; change (G.neighborFinset v₀).card = 2 at h2; omega
  obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp hv₀_pos
  have hv₀a₀ : G.Adj v₀ a₀ := (G.mem_neighborFinset v₀ a₀).mp ha₀_mem
  -- Define the cycle walk `f : ℕ → Fin n` via pairs `(f k, f (k + 1))`
  let stepPair : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, otherNbr p.2 p.1)
  let pairSeq : ℕ → Fin n × Fin n := fun k => stepPair^[k] (v₀, a₀)
  let f : ℕ → Fin n := fun k => (pairSeq k).1
  have hpair_zero : pairSeq 0 = (v₀, a₀) := rfl
  have hf_snd : ∀ k : ℕ, (pairSeq k).2 = f (k + 1) := by
    intro k
    dsimp only [f, pairSeq]
    rw [Function.iterate_succ_apply']
  have hf_step : ∀ k : ℕ, G.Adj (f k) (f (k + 1)) ∧ f (k + 2) = otherNbr (f (k + 1)) (f k) := by
    intro k
    have hadj : ∀ m : ℕ, G.Adj (pairSeq m).1 (pairSeq m).2 := by
      intro m
      induction m with
      | zero => exact hv₀a₀
      | succ m ih =>
        dsimp only [pairSeq] at ih ⊢
        rw [Function.iterate_succ_apply']
        dsimp only [stepPair]
        exact (hother_spec _ _ ih.symm).1
    refine ⟨?_, ?_⟩
    · rw [← hf_snd k]; exact hadj k
    · change (pairSeq (k + 2)).1 = otherNbr (f (k + 1)) (f k)
      rw [show (pairSeq (k + 2)).1 = (pairSeq (k + 1)).2 from (hf_snd (k + 1)).symm]
      dsimp only [pairSeq]
      rw [Function.iterate_succ_apply']
      dsimp only [stepPair, f]
      rw [hf_snd k]
  have hf_ne_two : ∀ k : ℕ, f (k + 2) ≠ f k := by
    intro k
    rw [(hf_step k).2]
    exact (hother_spec (f (k + 1)) (f k) (hf_step k).1.symm).2.1
  have hpair_inj_step : ∀ i j : ℕ, pairSeq (i + 1) = pairSeq (j + 1) → pairSeq i = pairSeq j := by
    intro i j h
    have hfst : (pairSeq (i + 1)).1 = (pairSeq (j + 1)).1 := congrArg Prod.fst h
    have hsnd : (pairSeq (i + 1)).2 = (pairSeq (j + 1)).2 := congrArg Prod.snd h
    have h2 : (pairSeq i).2 = (pairSeq j).2 := by
      simpa [f, hf_snd] using hfst
    have hother_eq : otherNbr (pairSeq i).2 (pairSeq i).1 = otherNbr (pairSeq j).2 (pairSeq j).1 := by
      simpa [pairSeq, Function.iterate_succ_apply', stepPair] using hsnd
    rw [h2] at hother_eq
    have hadj_i : G.Adj (pairSeq i).2 (pairSeq i).1 := by
      rw [hf_snd i]; exact (hf_step i).1.symm
    have hadj_j : G.Adj (pairSeq j).2 (pairSeq j).1 := by
      rw [hf_snd j]; exact (hf_step j).1.symm
    rw [h2] at hadj_i
    have h1 : (pairSeq i).1 = (pairSeq j).1 := by
      have := congrArg (otherNbr (pairSeq j).2) hother_eq
      rw [hother_inv _ _ hadj_i, hother_inv _ _ hadj_j] at this
      exact this
    exact Prod.ext h1 h2
  -- Existence of a positive return time to `v₀`
  have hex_return : ∃ k : ℕ, 0 < k ∧ f k = v₀ := by
    have hcard_lt : Fintype.card (Fin n × Fin n) < Fintype.card (Fin (n * n + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n * n + 1) => pairSeq k.1) hcard_lt
    have hpair_back : ∀ d a b : ℕ, pairSeq (a + d) = pairSeq (b + d) → pairSeq a = pairSeq b := by
      intro d
      induction d with
      | zero => intro a b h; simpa using h
      | succ d ih =>
        intro a b h
        exact ih a b (hpair_inj_step (a + d) (b + d) h)
    by_cases hlt : i.1 < j.1
    · have h0 : pairSeq 0 = pairSeq (j.1 - i.1) :=
        hpair_back i.1 0 (j.1 - i.1) (by simpa [Nat.sub_add_cancel hlt.le] using heq)
      exact ⟨j.1 - i.1, by omega, (congrArg Prod.fst h0).symm⟩
    · have hgt : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm))
      have h0 : pairSeq 0 = pairSeq (i.1 - j.1) :=
        hpair_back j.1 0 (i.1 - j.1) (by simpa [Nat.sub_add_cancel hgt.le] using heq.symm)
      exact ⟨i.1 - j.1, by omega, (congrArg Prod.fst h0).symm⟩
  let L : ℕ := Nat.find hex_return
  have hL_spec : 0 < L ∧ f L = v₀ := Nat.find_spec hex_return
  have hL_min : ∀ k : ℕ, 0 < k → k < L → f k ≠ v₀ := fun k hk hlt =>
    fun heq => Nat.find_min hex_return hlt ⟨hk, heq⟩
  have hL_ge3 : 3 ≤ L := by
    have hne1 : L ≠ 1 := by
      intro h1
      have hadj : G.Adj (f 0) (f 1) := (hf_step 0).1
      rw [show f 0 = v₀ from rfl, show f 1 = v₀ from h1 ▸ hL_spec.2] at hadj
      exact G.loopless.irrefl v₀ hadj
    have hne2 : L ≠ 2 := by
      intro h2
      have h2eq : f (0 + 2) = f 0 := by
        rw [zero_add, ← h2]
        exact hL_spec.2
      exact hf_ne_two 0 h2eq
    omega
  -- Show `f` is injective on `Fin L`
  have hf_inj : ∀ i j : ℕ, i < L → j < L → f i = f j → i = j := by
    have hback_f : ∀ i j : ℕ, i < j → j < L → f i = f j → False := by
      intro i
      induction i with
      | zero =>
        intro j hjpos hjL h0j
        exact hL_min j hjpos hjL h0j.symm
      | succ i ih =>
        intro j hij hjL heq
        have hj1 : 0 < j := by omega
        -- `f (i + 1) = f j`, so neighbors of `f (i + 1)` are `{f i, f (i + 2)}` and `{f (j - 1), f (j + 1)}`
        have hnbr_j : G.Adj (f (i + 1)) (f (j - 1)) := by
          rw [heq]
          have := (hf_step (j - 1)).1.symm
          rwa [Nat.sub_add_cancel hj1] at this
        have hcases := (hother_spec (f (i + 1)) (f i) (hf_step i).1.symm).2.2 (f (j - 1)) hnbr_j
        rw [← (hf_step i).2] at hcases
        rcases hcases with hprev | hnext
        · exact ih (j - 1) (by omega) (by omega) hprev.symm
        · -- `f (j - 1) = f (i + 2)`: walk inward until meeting
          have hmeet : ∀ d a b : ℕ, a < b → b - a = d → f a = f b → G.Adj (f a) (f (a + 1)) →
              f (a + 1) = f (b - 1) → False := by
            intro d
            induction d using Nat.strong_induction_on with
            | h d ihd =>
              intro a b hab hd hfab _ hfab1
              by_cases h0 : d = 0
              · omega
              by_cases h1 : d = 1
              · have hb_eq : b = a + 1 := by omega
                subst hb_eq
                exact (hf_step a).1.ne hfab
              by_cases h2 : d = 2
              · have hb_eq : b = a + 2 := by omega
                subst hb_eq
                exact hf_ne_two a hfab.symm
              by_cases h3 : d = 3
              · have hb_eq : b = a + 3 := by omega
                subst hb_eq
                rw [show a + 3 - 1 = a + 2 by omega] at hfab1
                exact (hf_step (a + 1)).1.ne hfab1
              · have hge4 : 4 ≤ d := by omega
                have hnb : G.Adj (f (a + 1)) (f (b - 2)) := by
                  rw [hfab1]
                  have := (hf_step (b - 2)).1.symm
                  rwa [show b - 2 + 1 = b - 1 by omega] at this
                have hc := (hother_spec (f (a + 1)) (f a) (hf_step a).1.symm).2.2 (f (b - 2)) hnb
                rw [← (hf_step a).2] at hc
                rcases hc with hfa | hfa2
                · -- `f (b - 2) = f a = f b`: contradicts `hf_ne_two (b - 2)`!
                  have hb2 : b - 2 + 2 = b := by omega
                  exact hf_ne_two (b - 2) (hb2.symm ▸ (hfab.symm.trans hfa.symm))
                · exact ihd (d - 2) (by omega) (a + 1) (b - 1) (by omega) (by omega)
                    hfab1 (hf_step (a + 1)).1 (by rw [show b - 1 - 1 = b - 2 by omega]; exact hfa2.symm)
          -- Here `a = i + 1 < j = b`, `f (i + 1) = f j`, `f (i + 2) = f (j - 1)`!
          exact hmeet (j - (i + 1)) (i + 1) j (by omega) rfl heq (hf_step (i + 1)).1 hnext.symm
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hback_f i j hlt hj heq
    · exact hback_f j i hgt hi heq.symm
  -- Show `{f k | k < L}` is closed under `G.Adj` and therefore equals `Finset.univ`
  let S : Finset (Fin n) := (Finset.range L).image f
  have hS_closed : ∀ x ∈ S, ∀ y : Fin n, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    obtain ⟨k, hkL, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hkL
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : G.Adj (f 0) (f 1) := (hf_step 0).1
      have hadjL : G.Adj (f 0) (f (L - 1)) := by
        rw [show f 0 = f L from hL_spec.2.symm]
        have := (hf_step (L - 1)).1.symm
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
      have hne_1L : f (L - 1) ≠ f 1 := fun h => by
        have := hf_inj (L - 1) 1 (by omega) (by omega) h
        omega
      have hc := (hother_spec (f 0) (f 1) hadj1).2.2 (f (L - 1)) hadjL
      have hoth_eq : otherNbr (f 0) (f 1) = f (L - 1) := by
        rcases hc with h1 | h2
        · exact (hne_1L h1).elim
        · exact h2.symm
      have hyc := (hother_spec (f 0) (f 1) hadj1).2.2 y hxy
      rw [hoth_eq] at hyc
      rcases hyc with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hkpos : 1 ≤ k := by omega
      have hadj_prev : G.Adj (f k) (f (k - 1)) := by
        have := (hf_step (k - 1)).1.symm
        rwa [Nat.sub_add_cancel hkpos] at this
      have hc := (hother_spec (f k) (f (k - 1)) hadj_prev).2.2 y hxy
      have hoth : otherNbr (f k) (f (k - 1)) = f (k + 1) := by
        have := (hf_step (k - 1)).2
        rw [Nat.sub_add_cancel hkpos, show k - 1 + 2 = k + 1 by omega] at this
        exact this.symm
      rw [hoth] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkl : k + 1 < L
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkl, rfl⟩
        · have hkeq : k + 1 = L := by omega
          rw [hkeq, hL_spec.2]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : S = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨p⟩ := hconn.preconnected v₀ x
    have hv₀S : v₀ ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b w
      induction w with
      | nil => intro ha; exact ha
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ ha _ hadj)
    exact hwalk p hv₀S
  have hLn : L = n := by
    have hcard : S.card = L := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range L
      · intro i hi j hj heq
        exact hf_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    rw [hS_univ, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  -- Two-cop sweep strategy: Cop 0 stays at `f 0`, Cop 1 sweeps `f 0 → f 1 → ... → f (n - 1)`
  have hnbr_cycle : ∀ j : ℕ, 0 < j → j < n → ∀ w : Fin n, Step G (f j) w →
      w = f j ∨ w = f (j - 1) ∨ (j + 1 < n ∧ w = f (j + 1)) ∨ (j + 1 = n ∧ w = f 0) := by
    intro j hjpos hjn w hw
    rcases hw with rfl | hadj
    · exact Or.inl rfl
    · right
      have hadj_prev : G.Adj (f j) (f (j - 1)) := by
        have := (hf_step (j - 1)).1.symm
        rwa [Nat.sub_add_cancel hjpos] at this
      have hc := (hother_spec (f j) (f (j - 1)) hadj_prev).2.2 w hadj
      have hoth : otherNbr (f j) (f (j - 1)) = f (j + 1) := by
        have := (hf_step (j - 1)).2
        rw [Nat.sub_add_cancel hjpos, show j - 1 + 2 = j + 1 by omega] at this
        exact this.symm
      rw [hoth] at hc
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · by_cases hlt : j + 1 < n
        · exact Or.inr (Or.inl ⟨hlt, rfl⟩)
        · have heq : j + 1 = n := by omega
          exact Or.inr (Or.inr ⟨heq, by rw [show j + 1 = L by omega]; exact hL_spec.2⟩)
  have hsweep : ∀ d : ℕ, ∀ k : ℕ, k < n → n - k = d →
      ∀ j : ℕ, k ≤ j → j < n →
      CopsCatchWithin G 2 d (fun i => if i = 0 then f 0 else f k) (f j) := by
    intro d
    induction d with
    | zero => intro k hkn hd; omega
    | succ d ih =>
      intro k hkn hd j hkj hjn
      by_cases hjk : j = k
      · subst hjk
        exact Or.inl ⟨1, by simp⟩
      · have hkj1 : k + 1 ≤ j := by omega
        have hk1n : k + 1 < n := by omega
        refine Or.inr ⟨fun i => if i = 0 then f 0 else f (k + 1), ?_, ?_⟩
        · intro i
          fin_cases i
          · simp [Step]
          · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
            exact Or.inr (hf_step k).1
        · by_cases hj1 : j = k + 1
          · subst hj1
            exact Or.inl ⟨1, by simp⟩
          · right
            intro r' hr'
            rcases hnbr_cycle j (by omega) hjn r' hr' with rfl | rfl | ⟨hj1n, rfl⟩ | ⟨_, rfl⟩
            · exact ih (k + 1) hk1n (by omega) j hkj1 hjn
            · exact ih (k + 1) hk1n (by omega) (j - 1) (by omega) (by omega)
            · exact ih (k + 1) hk1n (by omega) (j + 1) (by omega) hj1n
            · cases d with
              | zero => exact ⟨0, by simp⟩
              | succ _ => exact Or.inl ⟨0, by simp⟩
  refine copNumber_le_of_copsWin G ⟨fun _ => f 0, fun r => ?_⟩
  have hrS : r ∈ S := hS_univ ▸ Finset.mem_univ r
  obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hrS
  rw [Finset.mem_range, hLn] at hjL
  refine ⟨n, ?_⟩
  have h0 := hsweep n 0 (by omega) (by omega) j (Nat.zero_le j) hjL
  have hfun : (fun i : Fin 2 => if i = 0 then f 0 else f 0) = (fun _ : Fin 2 => f 0) := by
    funext i; split_ifs <;> rfl
  rwa [hfun] at h0

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R5.H1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro n G _ hn4 hconn hreg
  have hcop : copNumber G ≤ 2 := copNumber_le_two_of_two_regular G hn4 hconn hreg
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1n
  calc (copNumber G : ℝ) ≤ 2 := Nat.cast_le.mpr hcop
    _ = 2 * 1 := (mul_one 2).symm
    _ ≤ 2 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
