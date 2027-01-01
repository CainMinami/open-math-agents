import OMAReductions.R_mo_446704_R3
import Mathlib

namespace MO446704R3H1

open OMA.S_mo_446704 (area)

private abbrev Pt := ℝ × ℝ
private abbrev Tri := (Pt × Pt) × Pt

private noncomputable def tris (P : Finset Pt) : Finset Tri := by
  classical
  exact ((P ×ˢ P) ×ˢ P).filter fun t =>
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2

private noncomputable def triArea (t : Tri) : ℝ :=
  area t.1.1 t.1.2 t.2

private def verts (t : Tri) : Set Pt := {t.1.1, t.1.2, t.2}

private noncomputable def colls (P : Finset Pt) : Finset (Tri × Tri) := by
  classical
  exact (tris P ×ˢ tris P).filter fun tu => triArea tu.1 = triArea tu.2

private def slot : Fin 3 → Tri → Pt
  | 0, t => t.1.1
  | 1, t => t.1.2
  | 2, t => t.2

private def rot : Fin 3 → Tri → Tri
  | 0, ((x, y), z) => ((x, y), z)
  | 1, ((x, y), z) => ((y, z), x)
  | 2, ((x, y), z) => ((z, x), y)

private lemma rot_fst_fst (j : Fin 3) (t : Tri) : (rot j t).1.1 = slot j t := by
  fin_cases j <;> rcases t with ⟨⟨x, y⟩, z⟩ <;> rfl

private lemma rot_injective (j : Fin 3) : Function.Injective (rot j) := by
  intro t₁ t₂ h
  fin_cases j <;> rcases t₁ with ⟨⟨x₁, y₁⟩, z₁⟩ <;> rcases t₂ with ⟨⟨x₂, y₂⟩, z₂⟩ <;>
    simp only [rot, Prod.mk.injEq] at h ⊢ <;> tauto

private lemma rot_mem_tris {P : Finset Pt} {u : Tri} (j : Fin 3) (hu : u ∈ tris P) :
    rot j u ∈ tris P := by
  classical
  rcases u with ⟨⟨x, y⟩, z⟩
  simp only [tris, Finset.mem_filter, Finset.mem_product] at hu
  rcases hu with ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hxz, hyz⟩
  fin_cases j <;> simp only [rot, tris, Finset.mem_filter, Finset.mem_product]
  · exact ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hxz, hyz⟩
  · exact ⟨⟨⟨hy, hz⟩, hx⟩, hyz, hxy.symm, hxz.symm⟩
  · exact ⟨⟨⟨hz, hx⟩, hy⟩, hxz.symm, hyz.symm, hxy⟩

private lemma triArea_rot (j : Fin 3) (t : Tri) : triArea (rot j t) = triArea t := by
  rcases t with ⟨⟨x, y⟩, z⟩
  fin_cases j <;> simp only [rot, triArea, area]
  · congr 2; ring
  · congr 2; ring

private lemma mem_verts_iff (t : Tri) (p : Pt) : p ∈ verts t ↔ ∃ i : Fin 3, slot i t = p := by
  constructor
  · intro hp
    simp only [verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [verts, slot]

private lemma quad_three_eq {a b d y₁ y₂ y₃ : ℝ} (ha : a ≠ 0)
    (h1 : a * y₁ ^ 2 + b * y₁ + d = 0)
    (h2 : a * y₂ ^ 2 + b * y₂ + d = 0)
    (h3 : a * y₃ ^ 2 + b * y₃ + d = 0) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  have e12 : (y₁ - y₂) * (a * (y₁ + y₂) + b) = 0 := by linear_combination h1 - h2
  have e13 : (y₁ - y₃) * (a * (y₁ + y₃) + b) = 0 := by linear_combination h1 - h3
  have s12 : a * (y₁ + y₂) + b = 0 := (mul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr h12)
  have s13 : a * (y₁ + y₃) + b = 0 := (mul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr h13)
  have s23 : a * (y₂ - y₃) = 0 := by linarith
  exact (sub_ne_zero.mpr h23) ((mul_eq_zero.mp s23).resolve_left ha)

private lemma circle_line_three_eq {α β c : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    {p q r : Pt}
    (hpC : p.1 ^ 2 + p.2 ^ 2 = 1) (hqC : q.1 ^ 2 + q.2 ^ 2 = 1) (hrC : r.1 ^ 2 + r.2 ^ 2 = 1)
    (hpL : α * p.1 + β * p.2 = c) (hqL : α * q.1 + β * q.2 = c) (hrL : α * r.1 + β * r.2 = c) :
    p = q ∨ p = r ∨ q = r := by
  rcases hαβ with hα | hβ
  · have hpos : α ^ 2 + β ^ 2 ≠ 0 := by positivity
    have q1 : (α ^ 2 + β ^ 2) * p.2 ^ 2 + (-2 * β * c) * p.2 + (c ^ 2 - α ^ 2) = 0 := by
      linear_combination α ^ 2 * hpC - (α * p.1 + c - β * p.2) * hpL
    have q2 : (α ^ 2 + β ^ 2) * q.2 ^ 2 + (-2 * β * c) * q.2 + (c ^ 2 - α ^ 2) = 0 := by
      linear_combination α ^ 2 * hqC - (α * q.1 + c - β * q.2) * hqL
    have q3 : (α ^ 2 + β ^ 2) * r.2 ^ 2 + (-2 * β * c) * r.2 + (c ^ 2 - α ^ 2) = 0 := by
      linear_combination α ^ 2 * hrC - (α * r.1 + c - β * r.2) * hrL
    have lift : ∀ {u v : Pt}, α * u.1 + β * u.2 = c → α * v.1 + β * v.2 = c → u.2 = v.2 → u = v := by
      intro u v hu hv h2
      apply Prod.ext _ h2
      have h1 : α * (u.1 - v.1) = 0 := by linear_combination hu - hv - β * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα)
    rcases quad_three_eq hpos q1 q2 q3 with h | h | h
    · exact Or.inl (lift hpL hqL h)
    · exact Or.inr (Or.inl (lift hpL hrL h))
    · exact Or.inr (Or.inr (lift hqL hrL h))
  · have hpos : α ^ 2 + β ^ 2 ≠ 0 := by positivity
    have q1 : (α ^ 2 + β ^ 2) * p.1 ^ 2 + (-2 * α * c) * p.1 + (c ^ 2 - β ^ 2) = 0 := by
      linear_combination β ^ 2 * hpC - (β * p.2 + c - α * p.1) * hpL
    have q2 : (α ^ 2 + β ^ 2) * q.1 ^ 2 + (-2 * α * c) * q.1 + (c ^ 2 - β ^ 2) = 0 := by
      linear_combination β ^ 2 * hqC - (β * q.2 + c - α * q.1) * hqL
    have q3 : (α ^ 2 + β ^ 2) * r.1 ^ 2 + (-2 * α * c) * r.1 + (c ^ 2 - β ^ 2) = 0 := by
      linear_combination β ^ 2 * hrC - (β * r.2 + c - α * r.1) * hrL
    have lift : ∀ {u v : Pt}, α * u.1 + β * u.2 = c → α * v.1 + β * v.2 = c → u.1 = v.1 → u = v := by
      intro u v hu hv h1
      apply Prod.ext h1
      have h2 : β * (u.2 - v.2) = 0 := by linear_combination hu - hv - α * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβ)
    rcases quad_three_eq hpos q1 q2 q3 with h | h | h
    · exact Or.inl (lift hpL hqL h)
    · exact Or.inr (Or.inl (lift hpL hrL h))
    · exact Or.inr (Or.inr (lift hqL hrL h))

private lemma card_circle_line_le_two (P : Finset Pt)
    (hP : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1)
    {α β c : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (by classical exact (P.filter fun p => α * p.1 + β * p.2 = c).card) ≤ 2 := by
  classical
  set S := P.filter fun p => α * p.1 + β * p.2 = c
  by_contra hlt
  push Not at hlt
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := h1
  have h2 : (S.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]; omega)
  obtain ⟨q, hq'⟩ := h2
  obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq'
  have h3 : ((S.erase p).erase q).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]; omega)
  obtain ⟨r, hr''⟩ := h3
  obtain ⟨hrq, hr'⟩ := Finset.mem_erase.mp hr''
  obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr'
  obtain ⟨hpP, hpL⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, hqL⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrP, hrL⟩ := Finset.mem_filter.mp hr
  rcases circle_line_three_eq hαβ (hP p hpP) (hP q hqP) (hP r hrP) hpL hqL hrL with h | h | h
  · exact hqp h.symm
  · exact hrp h.symm
  · exact hrq h.symm

private lemma card_area_fiber_le_four (P : Finset Pt)
    (hP : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1)
    {a d : Pt} (had : a ≠ d) (A : ℝ) :
    (by classical exact (P.filter fun e => area a d e = A).card) ≤ 4 := by
  classical
  let α : ℝ := a.2 - d.2
  let β : ℝ := d.1 - a.1
  let k : ℝ := a.1 * d.2 - a.2 * d.1
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    apply had
    apply Prod.ext
    · linarith [h.2]
    · linarith [h.1]
  have hsub : (P.filter fun e => area a d e = A) ⊆
      (P.filter fun e => α * e.1 + β * e.2 = 2 * A - k) ∪
      (P.filter fun e => α * e.1 + β * e.2 = -2 * A - k) := by
    intro e he
    obtain ⟨heP, heA⟩ := Finset.mem_filter.mp he
    have habs : |α * e.1 + β * e.2 + k| = 2 * A := by
      have hdet : (d.1 - a.1) * (e.2 - a.2) - (e.1 - a.1) * (d.2 - a.2) =
          α * e.1 + β * e.2 + k := by
        dsimp [α, β, k]; ring
      dsimp [area] at heA
      rw [hdet] at heA
      linarith
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases abs_cases (α * e.1 + β * e.2 + k) with ⟨hval, _⟩ | ⟨hval, _⟩
    · left; exact ⟨heP, by linarith⟩
    · right; exact ⟨heP, by linarith⟩
  calc
    (P.filter fun e => area a d e = A).card
        ≤ ((P.filter fun e => α * e.1 + β * e.2 = 2 * A - k) ∪
            (P.filter fun e => α * e.1 + β * e.2 = -2 * A - k)).card := Finset.card_le_card hsub
    _ ≤ (P.filter fun e => α * e.1 + β * e.2 = 2 * A - k).card +
        (P.filter fun e => α * e.1 + β * e.2 = -2 * A - k).card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := add_le_add (card_circle_line_le_two P hP hαβ) (card_circle_line_le_two P hP hαβ)
    _ = 4 := by norm_num

private lemma card_slot_case_le (P : Finset Pt)
    (hP : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) (i j : Fin 3) :
    (by classical exact
      ((colls P).filter fun tu => slot i tu.1 = slot j tu.2).card) ≤ 4 * P.card ^ 4 := by
  classical
  let E := (colls P).filter fun tu => slot i tu.1 = slot j tu.2
  let Base := (tris P ×ˢ P).filter fun td => slot i td.1 ≠ td.2
  let fiber (td : Tri × Pt) := P.filter fun e => area (slot i td.1) td.2 e = triArea td.1
  let Target := Base.biUnion fun td => {td} ×ˢ fiber td
  let f : Tri × Tri → (Tri × Pt) × Pt := fun tu => ((tu.1, (rot j tu.2).1.2), (rot j tu.2).2)
  have hmaps : Set.MapsTo f (E : Set (Tri × Tri)) (Target : Set ((Tri × Pt) × Pt)) := by
    intro tu htu
    have htu' : tu ∈ E := htu
    simp only [E, colls, Finset.mem_filter, Finset.mem_product] at htu'
    rcases htu' with ⟨⟨⟨ht, hu⟩, harea⟩, hslot⟩
    have hru : rot j tu.2 ∈ tris P := rot_mem_tris j hu
    have hru_mem := hru
    simp only [tris, Finset.mem_filter, Finset.mem_product] at hru_mem
    rcases hru_mem with ⟨⟨⟨_, hdP⟩, heP⟩, hne12, _, _⟩
    have hfst : (rot j tu.2).1.1 = slot i tu.1 := (rot_fst_fst j tu.2).trans hslot.symm
    have htd : (tu.1, (rot j tu.2).1.2) ∈ Base := by
      simp only [Base, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ht, hdP⟩, by rw [← hfst]; exact hne12⟩
    have he : (rot j tu.2).2 ∈ fiber (tu.1, (rot j tu.2).1.2) := by
      simp only [fiber, Finset.mem_filter]
      refine ⟨heP, ?_⟩
      rw [← hfst]
      change triArea (rot j tu.2) = triArea tu.1
      rw [triArea_rot, harea]
    change f tu ∈ Target
    exact Finset.mem_biUnion.mpr ⟨(tu.1, (rot j tu.2).1.2), htd,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, he⟩⟩
  have hinj : Set.InjOn f (E : Set (Tri × Tri)) := by
    intro tu₁ htu₁ tu₂ htu₂ hfeq
    have h1 : slot i tu₁.1 = slot j tu₁.2 := (Finset.mem_filter.mp htu₁).2
    have h2 : slot i tu₂.1 = slot j tu₂.2 := (Finset.mem_filter.mp htu₂).2
    simp only [f, Prod.mk.injEq] at hfeq
    rcases hfeq with ⟨⟨hteq, hdeq⟩, heeq⟩
    have hru : rot j tu₁.2 = rot j tu₂.2 := by
      apply Prod.ext
      · apply Prod.ext
        · rw [rot_fst_fst, rot_fst_fst, ← h1, ← h2, hteq]
        · exact hdeq
      · exact heeq
    exact Prod.ext hteq (rot_injective j hru)
  have hE_le : E.card ≤ Target.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hTarget_le : Target.card ≤ Base.card * 4 := by
    calc
      Target.card ≤ ∑ td ∈ Base, ({td} ×ˢ fiber td).card := Finset.card_biUnion_le
      _ = ∑ td ∈ Base, (fiber td).card := by
        apply Finset.sum_congr rfl
        intro td _
        rw [Finset.card_product, Finset.card_singleton, one_mul]
      _ ≤ ∑ _td ∈ Base, 4 := by
        apply Finset.sum_le_sum
        intro td htd
        have hne : slot i td.1 ≠ td.2 := (Finset.mem_filter.mp htd).2
        exact card_area_fiber_le_four P hP hne (triArea td.1)
      _ = Base.card * 4 := by simp
  have hBase_le : Base.card ≤ P.card ^ 4 := by
    have htris_le : (tris P).card ≤ P.card ^ 3 := by
      calc
        (tris P).card ≤ ((P ×ˢ P) ×ˢ P).card := Finset.card_filter_le _ _
        _ = P.card ^ 3 := by simp [Finset.card_product]; ring
    calc
      Base.card ≤ (tris P ×ˢ P).card := Finset.card_filter_le _ _
      _ = (tris P).card * P.card := Finset.card_product _ _
      _ ≤ P.card ^ 3 * P.card := Nat.mul_le_mul_right _ htris_le
      _ = P.card ^ 4 := by ring
  calc
    E.card ≤ Target.card := hE_le
    _ ≤ Base.card * 4 := hTarget_le
    _ ≤ P.card ^ 4 * 4 := Nat.mul_le_mul_right 4 hBase_le
    _ = 4 * P.card ^ 4 := by ring

private theorem h1_local :
    by classical
       exact ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Pt,
         (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
         (((colls P).filter (fun tu => ¬ Disjoint (verts tu.1) (verts tu.2))).card : ℝ) ≤
           C * (P.card : ℝ) ^ 4 := by
  classical
  refine ⟨36, by norm_num, ?_⟩
  intro P hP
  let S := (colls P).filter fun tu => ¬ Disjoint (verts tu.1) (verts tu.2)
  let E (ij : Fin 3 × Fin 3) := (colls P).filter fun tu => slot ij.1 tu.1 = slot ij.2 tu.2
  have hcover : S ⊆ (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion E := by
    intro tu htu
    obtain ⟨hcoll, hnd⟩ := Finset.mem_filter.mp htu
    obtain ⟨p, hp1, hp2⟩ := Set.not_disjoint_iff.mp hnd
    obtain ⟨i, hi⟩ := (mem_verts_iff tu.1 p).mp hp1
    obtain ⟨j, hj⟩ := (mem_verts_iff tu.2 p).mp hp2
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hcoll, hi.trans hj.symm⟩⟩
  have hnat : S.card ≤ 36 * P.card ^ 4 := by
    calc
      S.card ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)).biUnion E).card := Finset.card_le_card hcover
      _ ≤ ∑ ij : Fin 3 × Fin 3, (E ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij : Fin 3 × Fin 3, 4 * P.card ^ 4 := by
        apply Finset.sum_le_sum
        intro ij _
        exact card_slot_case_le P hP ij.1 ij.2
      _ = 36 * P.card ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
  have hreal : (S.card : ℝ) ≤ (36 * P.card ^ 4 : ℕ) := by exact_mod_cast hnat
  push_cast at hreal
  exact hreal

end MO446704R3H1

theorem OMA.solution : OMA.R_mo_446704_R3.H1 := by
  exact MO446704R3H1.h1_local
