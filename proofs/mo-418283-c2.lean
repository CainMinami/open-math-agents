import OMAStatements.S_mo_418283_c2

open Finset OMA.S_mo_418283_c2
namespace EdgeCalc
variable {n : ℕ}
abbrev E (n : ℕ) := Sym2 (Fin n)

lemma natBool {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then 1 else 0 : ℕ) = (s.filter P).card := by
  rw [← sum_filter]
  simp

lemma splitSum (S : Finset (E n)) (e : E n) (h : e ∉ S)
    (f : Finset (E n) → ℕ) :
    ∑ G ∈ (insert e S).powerset, f G =
    ∑ G ∈ S.powerset, f G + ∑ G ∈ S.powerset, f (insert e G) := by
  have hn : ∀ G ∈ S.powerset, e ∉ G :=
    fun G hg he => h (mem_powerset.mp hg he)
  rw [powerset_insert, sum_union, sum_image]
  · intro A ha B hb he
    have hh := congrArg (fun X : Finset (E n) => X.erase e) he
    simpa [hn A ha, hn B hb] using hh
  · rw [disjoint_left]
    intro G hg hi
    obtain ⟨A, _, rfl⟩ := mem_image.mp hi
    exact hn _ hg (mem_insert_self ..)

lemma dp (d : Fin n → ℕ) (L : List (E n)) (hl : L.Nodup) (a : Fin n → ℕ) :
    countDeg d L a =
      ∑ G ∈ L.toFinset.powerset, if a + (∑ e ∈ G, inc e) = d then 1 else 0 := by
  induction L generalizing a with
  | nil => simp only [countDeg, List.toFinset_nil, powerset_empty, sum_singleton, sum_empty, add_zero]
  | cons e L ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
    rw [countDeg, ih hl, ih hl, List.toFinset_cons, splitSum _ _ (by simpa using hn)]
    congr 1
    apply sum_congr rfl
    intro G hg
    have he : e ∉ G := fun h => hn (List.mem_toFinset.mp (mem_powerset.mp hg h))
    rw [sum_insert he, add_assoc]

lemma exactCount (d : Fin n → ℕ) (u v : Fin n) (hu : u ≠ v)
    (L : List (E n)) (hl : L.Nodup) (hs : L.toFinset = (edges n).erase s(u,v)) :
    prob d u v = (countDeg d L (inc s(u,v)) : ℚ) /
        (countDeg d L 0 + (countDeg d L (inc s(u,v)) : ℚ)) := by
  have he : s(u,v) ∈ edges n := by simp [edges, hu]
  have ho : s(u,v) ∉ L.toFinset := by simp [hs]
  have hi : insert s(u,v) L.toFinset = edges n := by rw [hs, insert_erase he]
  have hn : ∀ G ∈ L.toFinset.powerset, s(u,v) ∉ G :=
    fun G hg h => ho (mem_powerset.mp hg h)
  have den : (graphs (edges n) d).card = countDeg d L 0 + countDeg d L (inc s(u,v)) := by
    rw [graphs, ← hi, ← natBool, splitSum _ _ ho, dp d L hl, dp d L hl]
    simp only [zero_add]
    congr 1
    apply sum_congr rfl
    intro G hg
    rw [sum_insert (hn G hg)]
  have num : ((graphs (edges n) d).filter fun G => s(u,v) ∈ G).card =
      countDeg d L (inc s(u,v)) := by
    rw [graphs, ← hi, filter_filter, ← natBool, splitSum _ _ ho, dp d L hl]
    rw [sum_eq_zero (fun G hg => by simp [hn G hg]), zero_add]
    apply sum_congr rfl
    intro G hg
    simp only [sum_insert (hn G hg), mem_insert_self, and_true]
  rw [prob, num, den, Nat.cast_add]

def hits (d : Fin n → ℕ) (u v : Fin n) :=
  (graphs (edges n) d).filter fun G => s(u,v) ∈ G

lemma symmetryCount (d : Fin n → ℕ) (u v w : Fin n) (hv : u ≠ v) (hw : u ≠ w)
    (hd : d v = d w) : (hits d u v).card = (hits d u w).card := by
  let p := Equiv.swap v w
  let f := Sym2.map p
  have hp : ∀ x, p (p x) = x := by simp [p]
  have hf : Function.Involutive f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b => simp [f, hp]
  have hdeg : ∀ x, d (p x) = d x := by
    intro x
    by_cases h : x = v
    · simp [h, p, hd]
    by_cases k : x = w
    · simp [k, p, hd]
    rw [show p x = x from Equiv.swap_apply_of_ne_of_ne h k]
  have move : ∀ G ∈ graphs (edges n) d, G.image f ∈ graphs (edges n) d := by
    intro G hg
    obtain ⟨hs, hdg⟩ := mem_filter.mp hg
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      have hh := mem_powerset.mp hs ha
      clear ha
      revert hh
      induction a using Sym2.inductionOn with
      | _ x y => simp [edges, f]
    · rw [sum_image hf.injective.injOn]
      funext x
      obtain ⟨y, rfl⟩ := p.surjective x
      rw [hdeg, ← hdg]
      simp [Finset.sum_apply, inc, f, Sym2.mem_map, p.injective.eq_iff]
  have fixu : p u = u := Equiv.swap_apply_of_ne_of_ne hv hw
  have act : ∀ a G, G ∈ hits d u a → G.image f ∈ hits d u (p a) := by
    intro a G hg
    obtain ⟨h, k⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨move G h, mem_image.mpr ⟨_, k, by simp [f, fixu]⟩⟩
  have inv : Function.Involutive (fun G : Finset (E n) => G.image f) := by
    intro G
    change (G.image f).image f = G
    rw [image_image, show f ∘ f = id from funext hf, image_id]
  apply card_bij (fun G _ => G.image f)
  · intro G h
    simpa [p] using act v G h
  · exact fun _ _ _ _ h => inv.injective h
  · intro G h
    exact ⟨_, by simpa [p] using act w G h, inv G⟩

lemma row (d : Fin n → ℕ) (u : Fin n) :
    ∑ w ∈ univ.erase u, (hits d u w).card = (graphs (edges n) d).card * d u := by
  unfold hits
  simp_rw [← natBool]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g := fun _ => d u) ?_) (by simp)
  intro G hg
  obtain ⟨hs, hd⟩ := mem_filter.mp hg
  rw [← hd, Finset.sum_apply]
  simp only [inc, natBool]
  apply card_bij (fun w _ => s(u,w))
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩
  · intro a _ b _ h
    simp only [Sym2.eq_iff] at h
    grind
  · intro e he
    obtain ⟨h, k⟩ := mem_filter.mp he
    have hn := mem_powerset.mp hs h
    revert h k hn
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h k hn
      simp [edges] at hn
      simp at k
      rcases k with rfl | rfl
      · exact ⟨y, mem_filter.mpr ⟨by simp [Ne.symm hn], h⟩, rfl⟩
      · exact ⟨x, mem_filter.mpr ⟨by simp [hn], by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩

end EdgeCalc
open EdgeCalc

theorem OMA.solution : type_of% @OMA.S_mo_418283_c2.main := by
  intro n d u v huv hg
  refine ⟨exactCount d u v huv, ?_, ?_⟩
  · intro ε _
    let S := (univ.erase u).filter fun w =>
      1 - (d u : ℚ) * d w / (∑ x, (d x : ℚ)) - prob d u w < 1 - ε
    have hs : S ⊆ univ.erase u := filter_subset _ _
    have hp : ((graphs (edges n) d).card : ℚ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr hg).ne'
    have pr : ∑ w ∈ univ.erase u, prob d u w = (d u : ℚ) := by
      change (∑ w ∈ univ.erase u, ((hits d u w).card : ℚ) /
        (graphs (edges n) d).card) = _
      rw [← sum_div, ← Nat.cast_sum, row, Nat.cast_mul, mul_div_cancel_left₀ _ hp]
    have dr : (∑ w, (d u : ℚ) * d w / (∑ x, (d x : ℚ))) ≤ d u := by
      rw [← sum_div, ← mul_sum]
      by_cases h : (∑ x, (d x : ℚ)) = 0
      · simp [h]
      rw [mul_div_cancel_right₀ _ h]
    calc
      _ = ∑ _w ∈ S, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ S, ((d u : ℚ) * d w / (∑ x, (d x : ℚ)) + prob d u w) := by
        apply sum_le_sum
        intro w hw
        have h := (mem_filter.mp hw).2
        linarith
      _ ≤ (d u : ℚ) + d u := by
        rw [sum_add_distrib]
        apply add_le_add
        · exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
            (by intros; positivity)) dr
        · exact le_trans (sum_le_sum_of_subset_of_nonneg hs
            (by intros; unfold prob; positivity)) pr.le
      _ = _ := (two_mul _).symm
  intro hd
  have hn : 1 < n := by
    have h := u.isLt
    have k := v.isLt
    have hm : u.val ≠ v.val := fun e => huv (Fin.ext e)
    omega
  have h := row d u
  rw [sum_congr (s₂ := univ.erase u) (g := fun _ => (hits d u v).card) rfl
    (fun w hw => symmetryCount d u w v (mem_erase.mp hw).1.symm huv
      (hd w (mem_erase.mp hw).1)), sum_const, smul_eq_mul, card_erase_of_mem
        (mem_univ u), card_univ, Fintype.card_fin] at h
  have hp : (graphs (edges n) d).card ≠ 0 := (card_pos.mpr hg).ne'
  have hq : (n : ℚ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  change ((hits d u v).card : ℚ) / _ = _
  apply (div_eq_div_iff (by exact_mod_cast hp) hq).mpr
  rw [mul_comm, mul_comm (d u : ℚ)]
  have hh := congrArg (fun k : ℕ => (k : ℚ)) h
  simpa [Nat.cast_sub hn.le] using hh

