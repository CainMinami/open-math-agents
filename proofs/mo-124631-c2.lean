import OMAStatements.S_mo_124631_c2

open OMA.S_mo_124631_c2 Finset

private theorem decode {Q : Type} [Fintype Q] [DecidableEq Q]
    (x : Q → ℝ) (hx : ∀ q, x q = 0 ∨ x q = 1) (hs : ∑ q, x q = 1) :
    ∃ a : Q, ∀ q, x q = if a = q then 1 else 0 := by
  classical
  let S := univ.filter fun q => x q = 1
  have h : ∀ q, x q = if q ∈ S then (1 : ℝ) else 0 := by
    intro q
    rcases hx q with e | e <;> simp [S, e]
  have hc : (S.card : ℝ) = 1 := by
    rw [← hs, sum_congr rfl (fun q _ => h q)]
    simp
  obtain ⟨a, ha⟩ := card_eq_one.mp (show S.card = 1 by exact_mod_cast hc)
  exact ⟨a, fun q => by rw [h q, ha]; simp [eq_comm]⟩

theorem OMA.solution : type_of% @OMA.S_mo_124631_c2.main := by
  classical
  intro n p hp w W B hw hW
  constructor
  · rintro ⟨m, a, cap, budget⟩
    let A := Set.range fun j => (a j).1
    let r : Fin n → A := fun j => ⟨(a j).1, j, rfl⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (Fintype.card_range_le (fun j => (a j).1))
    let b : Fin n → Fin n × Fin p := fun j => (e (r j), (a j).2)
    let t : Fin n → ℝ := fun s =>
      if h : s ∈ Set.range e then duration w a h.choose.val else 0
    have te (u : A) : t (e u) = duration w a u.val := by
      have h : e u ∈ Set.range e := ⟨u, rfl⟩
      simp only [t, dif_pos h, e.injective h.choose_spec]
    have pos (s : Fin m) : 0 ≤ duration w a s := by
      let k : Fin p := 0
      apply le_trans (b := load w a s k) _ (le_sup' _ (mem_univ k))
      exact sum_nonneg fun j _ => by split <;> simp [hw]
    refine ⟨fun j q => if b j = q then 1 else 0, t, ?_, ?_, ?_, ?_, ?_⟩
    · intro j q
      by_cases h : b j = q <;> simp [h]
    · intro j
      simp
    · intro s k
      by_cases h : s ∈ Set.range e
      · obtain ⟨u, rfl⟩ := h
        rw [te]
        apply le_trans (b := load w a u.val k) _ (le_sup' _ (mem_univ k))
        apply le_of_eq
        apply sum_congr rfl
        intro j _
        have he : e (r j) = e u ↔ (a j).1 = u.val :=
          e.injective.eq_iff.trans Subtype.ext_iff
        simp [b, Prod.ext_iff, he]
      · have hn (j : Fin n) : b j ≠ (s, k) :=
          fun eq => h ⟨r j, congrArg Prod.fst eq⟩
        simp only [t, dif_neg h]; simp [hn]
    · intro s
      by_cases h : s ∈ Set.range e
      · obtain ⟨u, rfl⟩ := h
        rw [te]
        exact ⟨pos _, sup'_le _ _ fun k _ => cap _ k⟩
      · simp only [t, dif_neg h]; exact ⟨le_rfl, hW⟩
    · have ht := Fintype.sum_of_injective e e.injective
        (fun u : A => duration w a u.val) t (fun s h => by simp only [t, dif_neg h])
        (fun u => (te u).symm)
      rw [← ht]
      apply le_trans _ budget
      rw [← sum_image (f := duration w a) (g := fun u : A => u.val)
        (Subtype.val_injective.injOn)]
      exact sum_le_univ_sum_of_nonneg pos
  · rintro ⟨x, t, binary, rows, bounds, cap, budget⟩
    choose a ha using fun j => decode (x j) (binary j) (rows j)
    have h (s : Fin n) (k : Fin p) : load w a s k ≤ t s := by
      simpa [load, ha] using bounds s k
    refine ⟨n, a, fun s k => (h s k).trans (cap s).2, ?_⟩
    exact le_trans (sum_le_sum fun s _ => sup'_le _ _ fun k _ => h s k) budget
