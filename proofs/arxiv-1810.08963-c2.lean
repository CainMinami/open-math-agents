import OMAStatements.S_arxiv_1810_08963_c2
import Mathlib

namespace SemiMetric
open OMA.S_arxiv_1810_08963_c2

variable {L : Type} [LinearOrder L] {op : L → L → L}

lemma mono2 (h : IsPOSemigroup op) {a b c d : L} (h1 : a ≤ b) (h2 : c ≤ d) : op a c ≤ op b d := by
  calc op a c ≤ op a d := h.mono _ _ _ h2
    _ = op d a := h.comm _ _
    _ ≤ op d b := h.mono _ _ _ h1
    _ = op b d := h.comm _ _

lemma le_op' (h : IsPOSemigroup op) (a b : L) : b ≤ op a b := by rw [h.comm]; exact h.le_op _ _

section Amalgam
variable {V : Type} [Finite V] {B₁ B₂ : Set V} {d₁ d₂ : V → V → L}

/-- shortest path distance, the largest label when there is no path -/
noncomputable def sp (op : L → L → L) (B₁ B₂ : Set V) (d₁ d₂ : V → V → L) (top : L) (x y : V) : L :=
  open Classical in
  if h : (B₁ ∩ B₂).Nonempty then
    op (d₁ x (Set.exists_min_image (B₁ ∩ B₂) (fun a => op (d₁ x a) (d₂ a y)) (Set.toFinite _) h).choose)
        (d₂ (Set.exists_min_image (B₁ ∩ B₂) (fun a => op (d₁ x a) (d₂ a y)) (Set.toFinite _) h).choose y)
  else top

lemma sp_spec (top : L) (x y : V) :
    (∀ a ∈ B₁ ∩ B₂, sp op B₁ B₂ d₁ d₂ top x y ≤ op (d₁ x a) (d₂ a y)) ∧
    ((∃ a ∈ B₁ ∩ B₂, sp op B₁ B₂ d₁ d₂ top x y = op (d₁ x a) (d₂ a y)) ∨
      (B₁ ∩ B₂ = ∅ ∧ sp op B₁ B₂ d₁ d₂ top x y = top)) := by
  unfold sp
  by_cases h : (B₁ ∩ B₂).Nonempty
  · rw [dif_pos h]
    have hs := (Set.exists_min_image (B₁ ∩ B₂) (fun a => op (d₁ x a) (d₂ a y)) (Set.toFinite _) h).choose_spec
    exact ⟨hs.2, Or.inl ⟨_, hs.1, rfl⟩⟩
  · rw [dif_neg h]
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact ⟨fun a ha => by rw [h] at ha; exact ha.elim, Or.inr ⟨h, rfl⟩⟩

lemma amalgam [Finite L] [Nonempty L] (h : IsPOSemigroup op) : StrongAmalgamation op := by
  classical
  intro V _ B₁ B₂ d₁ d₂ hU h1 h2 hag
  obtain ⟨top, htop⟩ : ∃ t : L, ∀ a, a ≤ t := by
    obtain ⟨t, ht⟩ := Finite.exists_max (fun a : L => a)
    exact ⟨t, ht⟩
  set s := sp op B₁ B₂ d₁ d₂ top with hs
  have s1 : ∀ x y, ∀ a ∈ B₁ ∩ B₂, s x y ≤ op (d₁ x a) (d₂ a y) := fun x y => (sp_spec top x y).1
  have s2 : ∀ x y, (∃ a ∈ B₁ ∩ B₂, s x y = op (d₁ x a) (d₂ a y)) ∨ (B₁ ∩ B₂ = ∅ ∧ s x y = top) :=
    fun x y => (sp_spec top x y).2
  have hor : ∀ x, x ∉ B₁ → x ∈ B₂ := fun x hx => by
    have : x ∈ B₁ ∪ B₂ := by rw [hU]; trivial
    exact this.resolve_left hx
  let d : V → V → L := fun x y =>
    if x ∈ B₁ ∧ y ∈ B₁ then d₁ x y else if x ∈ B₂ ∧ y ∈ B₂ then d₂ x y
    else if x ∈ B₁ then s x y else s y x
  have e1 : ∀ x ∈ B₁, ∀ y ∈ B₁, d x y = d₁ x y := fun x hx y hy => if_pos ⟨hx, hy⟩
  have e2 : ∀ x ∈ B₂, ∀ y ∈ B₂, x ≠ y → d x y = d₂ x y := by
    intro x hx y hy hne
    by_cases hh : x ∈ B₁ ∧ y ∈ B₁
    · rw [e1 x hh.1 y hh.2]; exact hag x ⟨hh.1, hx⟩ y ⟨hh.2, hy⟩ hne
    · simp only [d]; rw [if_neg hh, if_pos ⟨hx, hy⟩]
  have e3 : ∀ x ∈ B₁, x ∉ B₂ → ∀ y ∉ B₁, d x y = s x y := by
    intro x hx hx' y hy
    simp only [d]; rw [if_neg (fun h => hy h.2), if_neg (fun h => hx' h.1), if_pos hx]
  have e4 : ∀ x ∈ B₁, x ∉ B₂ → ∀ y ∉ B₁, d y x = s x y := by
    intro x hx hx' y hy
    simp only [d]; rw [if_neg (fun h => hy h.1), if_neg (fun h => hx' h.2), if_neg hy]
  have hsym : ∀ x y, x ≠ y → d x y = d y x := by
    intro x y hne
    by_cases hx : x ∈ B₁ <;> by_cases hy : y ∈ B₁
    · rw [e1 x hx y hy, e1 y hy x hx]; exact h1.1 x hx y hy hne
    · by_cases hx' : x ∈ B₂
      · rw [e2 x hx' y (hor y hy) hne, e2 y (hor y hy) x hx' hne.symm]; exact h2.1 x hx' y (hor y hy) hne
      · rw [e3 x hx hx' y hy, e4 x hx hx' y hy]
    · by_cases hy' : y ∈ B₂
      · rw [e2 x (hor x hx) y hy' hne, e2 y hy' x (hor x hx) hne.symm]; exact h2.1 x (hor x hx) y hy' hne
      · rw [e3 y hy hy' x hx, e4 y hy hy' x hx]
    · rw [e2 x (hor x hx) y (hor y hy) hne, e2 y (hor y hy) x (hor x hx) hne.symm]
      exact h2.1 x (hor x hx) y (hor y hy) hne
  have t1 : ∀ x ∈ B₁, ∀ y ∈ B₁, ∀ z ∈ B₁, x ≠ y → y ≠ z → x ≠ z → d x z ≤ op (d x y) (d y z) := by
    intro x hx y hy z hz a b c
    rw [e1 x hx y hy, e1 y hy z hz, e1 x hx z hz]; exact h1.2 x hx y hy z hz a b c
  have t2 : ∀ x ∈ B₂, ∀ y ∈ B₂, ∀ z ∈ B₂, x ≠ y → y ≠ z → x ≠ z → d x z ≤ op (d x y) (d y z) := by
    intro x hx y hy z hz a b c
    rw [e2 x hx y hy a, e2 y hy z hz b, e2 x hx z hz c]; exact h2.2 x hx y hy z hz a b c
  -- mixed distances in terms of `d`
  have m1 : ∀ x ∈ B₁, x ∉ B₂ → ∀ y ∉ B₁, ∀ a ∈ B₁ ∩ B₂, d x y ≤ op (d x a) (d a y) := by
    intro x hx hx' y hy a ha
    rw [e3 x hx hx' y hy, e1 x hx a ha.1, e2 a ha.2 y (hor y hy) (by rintro rfl; exact hy ha.1)]
    exact s1 x y a ha
  have m2 : ∀ x ∈ B₁, x ∉ B₂ → ∀ y ∉ B₁,
      (∃ a ∈ B₁ ∩ B₂, d x y = op (d x a) (d a y)) ∨ (B₁ ∩ B₂ = ∅ ∧ d x y = top) := by
    intro x hx hx' y hy
    rw [e3 x hx hx' y hy]
    rcases s2 x y with ⟨a, ha, he⟩ | he
    · refine Or.inl ⟨a, ha, ?_⟩
      rw [e1 x hx a ha.1, e2 a ha.2 y (hor y hy) (by rintro rfl; exact hy ha.1)]; exact he
    · exact Or.inr he
  -- triangles with two vertices on the left and one on the right
  have key1 : ∀ x ∈ B₁, ∀ z ∈ B₁, ∀ y ∉ B₁, x ≠ z → ¬ (x ∈ B₂ ∧ z ∈ B₂) →
      d x z ≤ op (d x y) (d z y) ∧ d x y ≤ op (d x z) (d z y) := by
    intro x hx z hz y hy hne hnot
    have hyx : ∀ a ∈ B₁, a ≠ y := by rintro a ha rfl; exact hy ha
    have hdiag : ∀ p ∈ B₁, ∀ q ∈ B₁, ∀ a ∈ B₁, p ≠ q → p ≠ a → d p a ≤ op (d p q) (d q a) ∨ q = a := by
      intro p hp q hq a ha h1 h2
      by_cases h3 : q = a
      · exact Or.inr h3
      · exact Or.inl (t1 p hp q hq a ha h1 h3 h2)
    by_cases hx2 : x ∈ B₂
    · have hz2 : z ∉ B₂ := fun h => hnot ⟨hx2, h⟩
      refine ⟨?_, ?_⟩
      · rcases m2 z hz hz2 y hy with ⟨a, ha, he⟩ | ⟨he, he'⟩
        · rw [he]
          have haz : z ≠ a := by rintro rfl; exact hz2 ha.2
          by_cases hxa : x = a
          · subst hxa
            rw [hsym x z hne]
            exact (h.le_op _ _).trans (le_op' h _ _)
          · have q1 := t1 x hx a ha.1 z hz hxa haz.symm hne
            have q2 := t2 x hx2 y (hor y hy) a ha.2 (hyx x hx) (hyx a ha.1).symm hxa
            calc d x z ≤ op (d x a) (d a z) := q1
              _ ≤ op (op (d x y) (d y a)) (d a z) := mono2 h q2 le_rfl
              _ = op (d x y) (op (d z a) (d a y)) := by
                rw [h.assoc, h.comm (d y a), hsym a z haz.symm, hsym y a (hyx a ha.1).symm]
        · exact absurd (he ▸ (⟨hx, hx2⟩ : x ∈ B₁ ∩ B₂)) (Set.notMem_empty x)
      · rcases m2 z hz hz2 y hy with ⟨a, ha, he⟩ | ⟨he, he'⟩
        · rw [he]
          have haz : z ≠ a := by rintro rfl; exact hz2 ha.2
          by_cases hxa : x = a
          · subst hxa
            exact (le_op' h _ _).trans (le_op' h _ _)
          · have q1 := t1 x hx z hz a ha.1 hne haz hxa
            have q2 := t2 x hx2 a ha.2 y (hor y hy) hxa (hyx a ha.1) (hyx x hx)
            calc d x y ≤ op (d x a) (d a y) := q2
              _ ≤ op (op (d x z) (d z a)) (d a y) := mono2 h q1 le_rfl
              _ = _ := h.assoc _ _ _
        · exact absurd (he ▸ (⟨hx, hx2⟩ : x ∈ B₁ ∩ B₂)) (Set.notMem_empty x)
    · refine ⟨?_, ?_⟩
      · rcases m2 x hx hx2 y hy with ⟨a, ha, he⟩ | ⟨he, he'⟩
        · rw [he]
          have hxa : x ≠ a := by rintro rfl; exact hx2 ha.2
          by_cases hza : z = a
          · subst hza
            exact (h.le_op _ _).trans (h.le_op _ _)
          have q1 := t1 x hx a ha.1 z hz hxa (Ne.symm hza) hne
          have q2 : d a z ≤ op (d a y) (d z y) := by
            by_cases hz2 : z ∈ B₂
            · rw [hsym z y (hyx z hz)]
              exact t2 a ha.2 y (hor y hy) z hz2 (hyx a ha.1) (hyx z hz).symm (Ne.symm hza)
            · rcases m2 z hz hz2 y hy with ⟨b, hb, he2⟩ | ⟨he2, _⟩
              · rw [he2]
                have hzb : z ≠ b := by rintro rfl; exact hz2 hb.2
                by_cases hab : a = b
                · subst hab
                  rw [hsym a z (Ne.symm hza)]
                  exact (h.le_op _ _).trans (le_op' h _ _)
                · have r1 := t1 a ha.1 b hb.1 z hz hab hzb.symm (Ne.symm hza)
                  have r2 := t2 a ha.2 y (hor y hy) b hb.2 (hyx a ha.1) (hyx b hb.1).symm hab
                  calc d a z ≤ op (d a b) (d b z) := r1
                    _ ≤ op (op (d a y) (d y b)) (d b z) := mono2 h r2 le_rfl
                    _ = _ := by rw [h.assoc, h.comm (d y b), hsym b z hzb.symm, hsym y b (hyx b hb.1).symm]
              · exact absurd (he2 ▸ ha) (Set.notMem_empty a)
          calc d x z ≤ op (d x a) (d a z) := q1
            _ ≤ op (d x a) (op (d a y) (d z y)) := h.mono _ _ _ q2
            _ = _ := (h.assoc _ _ _).symm
        · rw [he']; exact (htop _).trans (h.le_op _ _)
      · by_cases hz2 : z ∈ B₂
        · exact m1 x hx hx2 y hy z ⟨hz, hz2⟩
        · rcases m2 z hz hz2 y hy with ⟨a, ha, he⟩ | ⟨he, he'⟩
          · rw [he]
            have hxa : x ≠ a := by rintro rfl; exact hx2 ha.2
            have hza : z ≠ a := by rintro rfl; exact hz2 ha.2
            have q1 := t1 x hx z hz a ha.1 hne hza hxa
            calc d x y ≤ op (d x a) (d a y) := m1 x hx hx2 y hy a ha
              _ ≤ op (op (d x z) (d z a)) (d a y) := mono2 h q1 le_rfl
              _ = _ := h.assoc _ _ _
          · rw [he']; exact (htop _).trans (le_op' h _ _)
  -- triangles with one vertex on the left and two on the right
  have key2 : ∀ x ∈ B₁, x ∉ B₂ → ∀ y ∉ B₁, ∀ z ∉ B₁, y ≠ z →
      d x y ≤ op (d x z) (d z y) ∧ d y z ≤ op (d x y) (d x z) := by
    intro x hx hx' y hy z hz hne
    have hyx : ∀ a ∈ B₁, a ≠ y := by rintro a ha rfl; exact hy ha
    have hzx : ∀ a ∈ B₁, a ≠ z := by rintro a ha rfl; exact hz ha
    refine ⟨?_, ?_⟩
    · rcases m2 x hx hx' z hz with ⟨a, ha, he⟩ | ⟨he, he'⟩
      · rw [he]
        have q1 := t2 a ha.2 z (hor z hz) y (hor y hy) (hzx a ha.1) hne.symm (hyx a ha.1)
        calc d x y ≤ op (d x a) (d a y) := m1 x hx hx' y hy a ha
          _ ≤ op (d x a) (op (d a z) (d z y)) := h.mono _ _ _ q1
          _ = _ := (h.assoc _ _ _).symm
      · rw [he']; exact (htop _).trans (h.le_op _ _)
    · rcases m2 x hx hx' y hy with ⟨a, ha, he⟩ | ⟨he, he'⟩
      · rw [he]
        have hxa : x ≠ a := by rintro rfl; exact hx' ha.2
        have q1 := t2 y (hor y hy) a ha.2 z (hor z hz) (hyx a ha.1).symm (hzx a ha.1) hne
        have q2 : d a z ≤ op (d x a) (d x z) := by
          rcases m2 x hx hx' z hz with ⟨b, hb, he2⟩ | ⟨he2, _⟩
          · rw [he2]
            have hxb : x ≠ b := by rintro rfl; exact hx' hb.2
            by_cases hab : a = b
            · subst hab; exact (le_op' h _ _).trans (le_op' h _ _)
            · have r1 := t2 a ha.2 b hb.2 z (hor z hz) hab (hzx b hb.1) (hzx a ha.1)
              have r2 := t1 a ha.1 x hx b hb.1 hxa.symm hxb hab
              calc d a z ≤ op (d a b) (d b z) := r1
                _ ≤ op (op (d a x) (d x b)) (d b z) := mono2 h r2 le_rfl
                _ = _ := by rw [h.assoc, hsym a x hxa.symm]
          · exact absurd (he2 ▸ ha) (Set.notMem_empty a)
        calc d y z ≤ op (d y a) (d a z) := q1
          _ ≤ op (d y a) (op (d x a) (d x z)) := h.mono _ _ _ q2
          _ = _ := by rw [← h.assoc, h.comm (d y a), hsym y a (hyx a ha.1).symm]
      · rw [he']; exact (htop _).trans (h.le_op _ _)
  refine ⟨d, ⟨fun x _ y _ => hsym x y, ?_⟩, fun x hx y hy _ => e1 x hx y hy, e2⟩
  intro x _ y _ z _ a b c
  by_cases hx : x ∈ B₁ <;> by_cases hy : y ∈ B₁ <;> by_cases hz : z ∈ B₁
  · exact t1 x hx y hy z hz a b c
  · by_cases hh : x ∈ B₂ ∧ y ∈ B₂
    · exact t2 x hh.1 y hh.2 z (hor z hz) a b c
    · exact (key1 x hx y hy z hz a hh).2
  · by_cases hh : x ∈ B₂ ∧ z ∈ B₂
    · exact t2 x hh.1 y (hor y hy) z hh.2 a b c
    · rw [hsym y z b]; exact (key1 x hx z hz y hy c hh).1
  · by_cases hh : x ∈ B₂
    · exact t2 x hh y (hor y hy) z (hor z hz) a b c
    · exact (key2 x hx hh z hz y hy b.symm).1
  · by_cases hh : z ∈ B₂ ∧ y ∈ B₂
    · exact t2 x (hor x hx) y hh.2 z hh.1 a b c
    · rw [hsym x z c, hsym x y a, hsym y z b, h.comm]; exact (key1 z hz y hy x hx b.symm hh).2
  · by_cases hh : y ∈ B₂
    · exact t2 x (hor x hx) y hh z (hor z hz) a b c
    · rw [hsym x y a]; exact (key2 y hy hh x hx z hz c).2
  · by_cases hh : z ∈ B₂
    · exact t2 x (hor x hx) y (hor y hy) z hh a b c
    · rw [hsym x z c, hsym x y a, hsym y z b, h.comm]; exact (key2 z hz hh x hx y hy a).1
  · exact t2 x (hor x hx) y (hor y hy) z (hor z hz) a b c
end Amalgam

lemma times_add (h : IsPOSemigroup op) (a : L) (n m : ℕ) :
    op (times op a n) (times op a m) = times op a (n + m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => change op _ (op _ _) = op (times op a (n + m + 1)) a; rw [← h.assoc, ih]

lemma arch_of_prim (h : IsPOSemigroup op) (hp : Primitive op) : Archimedean op := by
  intro a b
  have := hp {c | ∃ n, c ≤ times op a n} (by
    intro V _ d hd x y z h1 h2 h3 ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m + 1, (hd.2 x trivial y trivial z trivial h1 h2 h3).trans
      (by rw [← times_add h]; exact mono2 h hn hm)⟩)
  rcases this with h0 | h0
  · exact absurd (h0 ▸ (⟨0, le_rfl⟩ : a ∈ {c | ∃ n, c ≤ times op a n})) (Set.notMem_empty a)
  · have : b ∈ {c | ∃ n, c ≤ times op a n} := by rw [h0]; trivial
    exact this

lemma prim_of_arch [Finite L] (h : IsPOSemigroup op) (ha : Archimedean op) : Primitive op := by
  intro S hS
  by_contra hne
  push Not at hne
  obtain ⟨hne, hnu⟩ := hne
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
  have hmem : ∀ c, c ≤ op s s → c ∈ S := by
    intro c hc
    have := hS (Fin 3) (fun i j => if i.val + j.val = 2 then c else s) ⟨by
        intro i _ j _ _; simp only [add_comm], by
        intro i _ j _ k _ h1 h2 h3
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h1 h2 h3 ⊢ <;>
          first
            | exact hc
            | exact h.le_op _ _
            | exact le_op' h _ _⟩ 0 1 2 (by decide) (by decide) (by decide)
    simpa using this (by simpa using hs) (by simpa using hs)
  have hss : op s s ≤ s := hmax _ (hmem _ le_rfl)
  have ht : ∀ n, times op s n ≤ s := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (mono2 h ih le_rfl).trans hss
  apply hnu
  ext t
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨n, hn⟩ := ha s t
  exact hmem t (hn.trans ((ht n).trans (h.le_op _ _)))

end SemiMetric

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963_c2.main := by
  intro L _ _ _ op h
  exact ⟨SemiMetric.amalgam h, SemiMetric.arch_of_prim h, SemiMetric.prim_of_arch h⟩
