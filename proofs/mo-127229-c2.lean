import OMAStatements.S_mo_127229_c2

section

open OMA.S_mo_127229_c2

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Node n)}

lemma full_labels {V : Type} {T : Finset V} {k : ℕ} {label : V → Fin k}
    (hc : T.card = k) (hi : Set.InjOn label T) : Set.BijOn label T Set.univ :=
  ⟨fun _ _ => trivial, hi, by
    simpa using Finset.surjOn_of_injOn_of_card_le (t := .univ) label (by simp) hi (by simp [hc])⟩

lemma heavy_iff : (2 < ∑ v ∈ S, weight v) ↔ ∀ a, Sum.inl a ∈ S := by
  have h : ∑ v ∈ S, weight v = S.toLeft.card * (2 / (3 * (n : ℚ) + 4)) := by
    simp [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, weight]
  have := S.toLeft.card_le_univ
  simp_rw [← Finset.mem_toLeft, ← Finset.eq_univ_iff_forall, ← Finset.card_eq_iff_eq_univ]
  rw [h, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  norm_cast
  simp at this ⊢
  omega

def chosen (f : Fin n → Fin 3) : Finset (Node n) :=
  Finset.univ.disjSum (Finset.univ.image fun i => (i, f i))

lemma encode {f : Fin n → Fin 3} (hf : Proper G f) : Violates (target G) weight (chosen f) := by
  refine ⟨heavy_iff.2 (by simp [chosen]), 4 * n + 5, by omega, ⟨2 * n + 2, by omega⟩, pos,
    full_labels ?_ ?_, fun u hu v hv hne => ?_⟩
  · rw [chosen, Finset.card_disjSum, Finset.card_image_of_injective _ fun _ _ => congr_arg Prod.fst]
    simp
    omega
  · rintro (a | ⟨i, c⟩) ha (b | ⟨j, d⟩) hb he <;> simp only [pos, Fin.mk.injEq] at he <;> try omega
    · exact congrArg _ (Fin.ext (by omega))
    · obtain rfl : i = j := Fin.ext (by omega)
      simp [chosen] at ha hb
      rw [← ha, ← hb]
  · have hc : ¬ Conflict G u v := by
      rcases u with a | ⟨i, c⟩ <;> rcases v with b | ⟨j, d⟩ <;> simp [Conflict, chosen] at hu hv ⊢
      rintro rfl h
      exact hf i j h (hu.trans hv.symm)
    simp [target, Link, hne, hc]

lemma two_labels {k : ℕ} (hk : 5 ≤ k) (x : Fin k) :
    ∃ a b : Fin k, a ≠ b ∧ ∀ y, Consecutive x y ↔ y = a ∨ y = b := by
  refine ⟨⟨if x.1 = 0 then k - 1 else x.1 - 1, by split <;> omega⟩,
    ⟨if x.1 + 1 = k then 0 else x.1 + 1, by split <;> omega⟩, ?_, fun y => ?_⟩
  all_goals simp only [Consecutive, ne_eq, Fin.ext_iff]; split_ifs <;> omega

lemma two_neighbors (h : Violates (target G) weight S) {u : Node n} (hu : u ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ v ∈ S, Link G u v ↔ v = a ∨ v = b := by
  obtain ⟨_, k, hk, _, label, bij, cycle⟩ := h
  obtain ⟨x, y, hxy, hn⟩ := two_labels hk (label u)
  obtain ⟨a, ha, rfl⟩ := bij.2.2 (Set.mem_univ x)
  obtain ⟨b, hb, rfl⟩ := bij.2.2 (Set.mem_univ y)
  refine ⟨a, ha, b, hb, mt (congrArg _) hxy, fun v hv => ?_⟩
  rw [← bij.2.1.eq_iff hv ha, ← bij.2.1.eq_iff hv hb, ← hn]
  rcases eq_or_ne u v with rfl | he
  · cases u <;> simp only [Link, Conflict, Consecutive, G.irrefl, and_false, or_false] <;> omega
  · simpa [target, he] using cycle u hu v hv he

lemma decoded_mem (h : Violates (target G) weight S) (i : Fin n) :
    Sum.inr (i, decode S i) ∈ S := by
  obtain ⟨a, ha, b, hb, hab, hn⟩ := two_neighbors h (heavy_iff.1 h.1 ⟨3 * i.1 + 1, by omega⟩)
  by_contra hc
  have H (v) (hv : v ∈ S) (hl : Link G (.inl ⟨3 * i.1 + 1, by omega⟩) v) :
      v = .inl ⟨3 * i.1, by omega⟩ := by
    rcases v with x | ⟨j, c⟩ <;> simp only [Link, Conflict, Consecutive, pos, or_false] at hl
    · exact congrArg _ (Fin.ext (by dsimp; omega))
    · obtain rfl : j = i := Fin.ext (by omega)
      refine (hc ?_).elim
      unfold decode
      split_ifs <;> fin_cases c <;> simp_all
  exact hab ((H a ha ((hn a ha).2 (.inl rfl))).trans (H b hb ((hn b hb).2 (.inr rfl))).symm)

lemma decode_proper (h : Violates (target G) weight S) : Proper G (decode S) := by
  intro i j hij he
  obtain ⟨a, -, b, -, -, hn⟩ := two_neighbors h (decoded_mem h i)
  have el := (hn _ (heavy_iff.1 h.1 ⟨3 * i.1 + 1, by omega⟩)).1 (.inl (by
    simp only [Consecutive, pos]; omega))
  have er := (hn _ (heavy_iff.1 h.1 ⟨3 * i.1 + 2, by omega⟩)).1 (.inl (by
    simp only [Consecutive, pos]; omega))
  have ej := (hn _ (decoded_mem h j)).1 (.inr ⟨he, hij⟩)
  rcases el with rfl | rfl <;> rcases er with e | e <;> subst_vars <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_127229_c2.main := by
  refine ⟨fun V _ H _ x T => ?_, fun n => ⟨by simp; omega, fun v => ?_, fun G => ⟨fun u v => ?_,
    ⟨fun ⟨f, hf⟩ => ⟨_, encode hf⟩, fun ⟨S, hS⟩ => ⟨_, decode_proper hS⟩⟩, fun _ => decode_proper⟩⟩⟩
  · simp only [checkCertificate, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, k, hk, hodd, label, bij, cycle⟩
      obtain rfl : T.card = k := by simpa using bij.ncard_eq
      exact ⟨label, hk, Nat.odd_iff.1 hodd, hw, fun u hu v hv huv =>
        ⟨mt (bij.2.1 hu hv) huv, cycle u hu v hv huv⟩⟩
    · rintro ⟨label, hk, ho, hw, hp⟩
      exact ⟨hw, _, hk, Nat.odd_iff.2 ho, label,
        full_labels rfl fun u hu v hv he => by_contra fun hne => (hp u hu v hv hne).1 he,
        fun u hu v hv hne => (hp u hu v hv hne).2⟩
  · cases v
    · exact ⟨by unfold weight; positivity, (div_le_one (by positivity)).2 (by norm_cast; omega)⟩
    · simp [weight]
  · change u ≠ v ∧ ¬ (_ ∨ _) ↔ _
    unfold wire
    split
    · simp [readWire]; tauto
    · rcases u with a | ⟨i, c⟩ <;> rcases v with b | ⟨j, d⟩ <;> simp_all [Conflict, readWire]
      split_ifs <;> simp_all

end
