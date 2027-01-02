import OMAReductions.R_mo_404719_R1

-- Step mo-404719.R1.H1: hypothesis H1 of reduction mo-404719.R1
-- Credit: @csjune

namespace OMA.Mo404719Shared

private abbrev R4 := Fin 4 → ℝ

private def dot4 (a b : R4) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

private def linForm (v : R4) : R4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, (v i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private noncomputable def merF (t₀ t : ℝ) : R4 :=
  ![t₀, 0, Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

private noncomputable def merD (t : ℝ) : R4 :=
  ![0, 0, -2 * Real.pi * Real.sin (2 * Real.pi * t), 2 * Real.pi * Real.cos (2 * Real.pi * t)]

end OMA.Mo404719Shared

namespace OMA.Mo404719Part1

open Set Filter Topology unitInterval

/- ============================================================================
   PART 1: Van der Waerden Amalgamated Free Product Injections
   ============================================================================ -/

section Amalgamated

universe u
variable {A B C : Type u} [Group A] [Group B] [Group C]
variable (ιA : C →* A) (ιB : C →* B)

private def orbitSetoid {X : Type u} [Group X] (ι : C →* X) : Setoid X where
  r x y := ∃ c : C, ι c * x = y
  iseqv :=
    ⟨fun _ => ⟨1, by simp⟩,
     fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩⟩

private noncomputable def cosetRep {X : Type u} [Group X] (ι : C →* X) (x : X) : X := by
  classical
  exact if x ∈ Set.range ι then 1 else Quotient.out (Quotient.mk (orbitSetoid ι) x)

private lemma cosetRep_mem_orbit {X : Type u} [Group X] (ι : C →* X) (x : X) :
    ∃ c : C, ι c * cosetRep ι x = x := by
  classical
  unfold cosetRep
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    exact ⟨c, by simp [hc]⟩
  · exact Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid ι) x))

private noncomputable def cosetCoeff {X : Type u} [Group X] (ι : C →* X) (x : X) : C :=
  Classical.choose (cosetRep_mem_orbit ι x)

private lemma cosetCoeff_mul_rep {X : Type u} [Group X] (ι : C →* X) (x : X) :
    ι (cosetCoeff ι x) * cosetRep ι x = x :=
  Classical.choose_spec (cosetRep_mem_orbit ι x)

private lemma cosetRep_mul_left {X : Type u} [Group X] (ι : C →* X) (c : C) (x : X) :
    cosetRep ι (ι c * x) = cosetRep ι x := by
  classical
  unfold cosetRep
  have hiff : ι c * x ∈ Set.range ι ↔ x ∈ Set.range ι := by
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨c⁻¹ * d, ?_⟩
      rw [map_mul, map_inv, hd, inv_mul_cancel_left]
    · rintro ⟨d, rfl⟩
      exact ⟨c * d, by rw [map_mul]⟩
  by_cases hx : x ∈ Set.range ι
  · rw [if_pos (hiff.mpr hx), if_pos hx]
  · rw [if_neg (mt hiff.mp hx), if_neg hx]
    congr 1
    exact Quotient.sound (show (orbitSetoid ι).r (ι c * x) x from
      ⟨c⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩)

private lemma cosetRep_idemp {X : Type u} [Group X] (ι : C →* X) (x : X) :
    cosetRep ι (cosetRep ι x) = cosetRep ι x := by
  have h := cosetRep_mul_left ι (cosetCoeff ι x) (cosetRep ι x)
  rw [cosetCoeff_mul_rep] at h
  exact h.symm

private lemma cosetRep_eq_one_iff {X : Type u} [Group X] (ι : C →* X) (x : X) :
    cosetRep ι x = 1 ↔ x ∈ Set.range ι := by
  constructor
  · intro h
    refine ⟨cosetCoeff ι x, ?_⟩
    have := cosetCoeff_mul_rep ι x
    rw [h, mul_one] at this
    exact this
  · intro h
    classical
    unfold cosetRep
    simp [h]

private lemma cosetRep_map {X : Type u} [Group X] (ι : C →* X) (c : C) :
    cosetRep ι (ι c) = 1 :=
  (cosetRep_eq_one_iff ι (ι c)).mpr ⟨c, rfl⟩

private lemma cosetCoeff_mul_left {X : Type u} [Group X] (ι : C →* X)
    (hι : Function.Injective ι) (c : C) (x : X) :
    cosetCoeff ι (ι c * x) = c * cosetCoeff ι x := by
  apply hι
  rw [map_mul]
  have h1 := cosetCoeff_mul_rep ι (ι c * x)
  have h2 := cosetCoeff_mul_rep ι x
  rw [cosetRep_mul_left] at h1
  have h3 : ι (cosetCoeff ι (ι c * x)) * cosetRep ι x =
      (ι c * ι (cosetCoeff ι x)) * cosetRep ι x := by
    rw [h1, mul_assoc, h2]
  exact mul_right_cancel h3

private lemma cosetCoeff_map {X : Type u} [Group X] (ι : C →* X)
    (hι : Function.Injective ι) (c : C) :
    cosetCoeff ι (ι c) = c := by
  apply hι
  have h := cosetCoeff_mul_rep ι (ι c)
  rw [cosetRep_map, mul_one] at h
  exact h

private lemma cosetCoeff_rep {X : Type u} [Group X] (ι : C →* X)
    (hι : Function.Injective ι) (x : X) :
    cosetCoeff ι (cosetRep ι x) = 1 := by
  apply hι
  have h := cosetCoeff_mul_rep ι (cosetRep ι x)
  rw [cosetRep_idemp] at h
  rw [map_one]
  exact mul_right_cancel (h.trans (one_mul _).symm)

private def ValidLetter (ιA : C →* A) (ιB : C →* B) : A ⊕ B → Prop
  | .inl a => cosetRep ιA a = a ∧ a ≠ 1
  | .inr b => cosetRep ιB b = b ∧ b ≠ 1

private def AltList {α β : Type u} : List (α ⊕ β) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.isLeft ≠ y.isLeft ∧ AltList (y :: rest)

private structure RWord (ιA : C →* A) (ιB : C →* B) where
  head : C
  tail : List (A ⊕ B)
  valid : ∀ x ∈ tail, ValidLetter ιA ιB x
  alt : AltList tail

private lemma RWord.ext' {w₁ w₂ : RWord ιA ιB} (h1 : w₁.head = w₂.head) (h2 : w₁.tail = w₂.tail) :
    w₁ = w₂ := by
  cases w₁; cases w₂; simp only at h1 h2; subst h1; subst h2; rfl

private lemma altList_tail {α β : Type u} {x : α ⊕ β} {xs : List (α ⊕ β)} (h : AltList (x :: xs)) :
    AltList xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private noncomputable def actA (a : A) (w : RWord ιA ιB) : RWord ιA ιB := by
  classical
  match ht : w.tail with
  | .inl a' :: rest =>
    let p := a * ιA w.head * a'
    exact if hr : cosetRep ιA p = 1 then
      ⟨cosetCoeff ιA p, rest,
        fun x hx => w.valid x (ht ▸ List.mem_cons_of_mem _ hx),
        altList_tail (ht ▸ w.alt)⟩
    else
      ⟨cosetCoeff ιA p, .inl (cosetRep ιA p) :: rest,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨cosetRep_idemp ιA p, hr⟩
          · exact w.valid x (ht ▸ List.mem_cons_of_mem _ hx'),
        by
          have ha := w.alt
          rw [ht] at ha
          cases rest with
          | nil => trivial
          | cons y ys => exact ⟨ha.1, ha.2⟩⟩
  | [] =>
    let p := a * ιA w.head
    exact if hr : cosetRep ιA p = 1 then
      ⟨cosetCoeff ιA p, [], fun _ hx => by simp at hx, trivial⟩
    else
      ⟨cosetCoeff ιA p, [.inl (cosetRep ιA p)],
        fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨cosetRep_idemp ιA p, hr⟩,
        trivial⟩
  | .inr b' :: rest =>
    let p := a * ιA w.head
    exact if hr : cosetRep ιA p = 1 then
      ⟨cosetCoeff ιA p, .inr b' :: rest,
        fun x hx => w.valid x (ht ▸ hx),
        ht ▸ w.alt⟩
    else
      ⟨cosetCoeff ιA p, .inl (cosetRep ιA p) :: .inr b' :: rest,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨cosetRep_idemp ιA p, hr⟩
          · exact w.valid x (ht ▸ hx'),
        ⟨by simp, ht ▸ w.alt⟩⟩

private noncomputable def actB (b : B) (w : RWord ιA ιB) : RWord ιA ιB := by
  classical
  match ht : w.tail with
  | .inr b' :: rest =>
    let p := b * ιB w.head * b'
    exact if hr : cosetRep ιB p = 1 then
      ⟨cosetCoeff ιB p, rest,
        fun x hx => w.valid x (ht ▸ List.mem_cons_of_mem _ hx),
        altList_tail (ht ▸ w.alt)⟩
    else
      ⟨cosetCoeff ιB p, .inr (cosetRep ιB p) :: rest,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨cosetRep_idemp ιB p, hr⟩
          · exact w.valid x (ht ▸ List.mem_cons_of_mem _ hx'),
        by
          have ha := w.alt
          rw [ht] at ha
          cases rest with
          | nil => trivial
          | cons y ys => exact ⟨ha.1, ha.2⟩⟩
  | [] =>
    let p := b * ιB w.head
    exact if hr : cosetRep ιB p = 1 then
      ⟨cosetCoeff ιB p, [], fun _ hx => by simp at hx, trivial⟩
    else
      ⟨cosetCoeff ιB p, [.inr (cosetRep ιB p)],
        fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨cosetRep_idemp ιB p, hr⟩,
        trivial⟩
  | .inl a' :: rest =>
    let p := b * ιB w.head
    exact if hr : cosetRep ιB p = 1 then
      ⟨cosetCoeff ιB p, .inl a' :: rest,
        fun x hx => w.valid x (ht ▸ hx),
        ht ▸ w.alt⟩
    else
      ⟨cosetCoeff ιB p, .inr (cosetRep ιB p) :: .inl a' :: rest,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨cosetRep_idemp ιB p, hr⟩
          · exact w.valid x (ht ▸ hx'),
        ⟨by simp, ht ▸ w.alt⟩⟩

private lemma actA_one (hιA : Function.Injective ιA) (w : RWord ιA ιB) :
    actA ιA ιB 1 w = w := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      apply RWord.ext' <;> simp [actA, cosetRep_map, cosetCoeff_map _ hιA]
    | cons x xs =>
      cases x with
      | inl a' =>
        have hv' : cosetRep ιA a' = a' ∧ a' ≠ 1 := hv (.inl a') (by simp)
        have hrep : cosetRep ιA (ιA c * a') = a' := by rw [cosetRep_mul_left, hv'.1]
        have hcoeff : cosetCoeff ιA (ιA c * a') = c := by
          rw [cosetCoeff_mul_left _ hιA, ← hv'.1, cosetCoeff_rep _ hιA, mul_one]
        apply RWord.ext' <;> (simp only [actA, one_mul]; split_ifs <;> simp_all)
      | inr b' =>
        apply RWord.ext' <;> simp [actA, cosetRep_map, cosetCoeff_map _ hιA]

private lemma actB_one (hιB : Function.Injective ιB) (w : RWord ιA ιB) :
    actB ιA ιB 1 w = w := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      apply RWord.ext' <;> simp [actB, cosetRep_map, cosetCoeff_map _ hιB]
    | cons x xs =>
      cases x with
      | inr b' =>
        have hv' : cosetRep ιB b' = b' ∧ b' ≠ 1 := hv (.inr b') (by simp)
        have hrep : cosetRep ιB (ιB c * b') = b' := by rw [cosetRep_mul_left, hv'.1]
        have hcoeff : cosetCoeff ιB (ιB c * b') = c := by
          rw [cosetCoeff_mul_left _ hιB, ← hv'.1, cosetCoeff_rep _ hιB, mul_one]
        apply RWord.ext' <;> (simp only [actB, one_mul]; split_ifs <;> simp_all)
      | inl a' =>
        apply RWord.ext' <;> simp [actB, cosetRep_map, cosetCoeff_map _ hιB]

private lemma actA_mul (a₁ a₂ : A) (w : RWord ιA ιB) :
    actA ιA ιB (a₁ * a₂) w = actA ιA ιB a₁ (actA ιA ιB a₂ w) := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      by_cases h2 : cosetRep ιA (a₂ * ιA c) = 1
      · have hp : ιA (cosetCoeff ιA (a₂ * ιA c)) = a₂ * ιA c := by
          have := cosetCoeff_mul_rep ιA (a₂ * ιA c); rw [h2, mul_one] at this; exact this
        have hact : actA ιA ιB a₂ ⟨c, [], hv, ha⟩ =
            ⟨cosetCoeff ιA (a₂ * ιA c), [], fun _ hx => by simp at hx, trivial⟩ := by
          simp [actA, h2]
        have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c)) = a₁ * a₂ * ιA c := by
          rw [hp]; exact (mul_assoc a₁ a₂ (ιA c)).symm
        rw [hact]
        apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
      · have hact : actA ιA ιB a₂ ⟨c, [], hv, ha⟩ =
            ⟨cosetCoeff ιA (a₂ * ιA c), [.inl (cosetRep ιA (a₂ * ιA c))],
              fun x hx => by simp at hx; subst hx; exact ⟨cosetRep_idemp _ _, h2⟩, trivial⟩ := by
          simp [actA, h2]
        have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c)) * cosetRep ιA (a₂ * ιA c) = a₁ * a₂ * ιA c := by
          rw [mul_assoc, cosetCoeff_mul_rep]; exact (mul_assoc a₁ a₂ (ιA c)).symm
        rw [hact]
        apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
    | cons x xs =>
      cases x with
      | inr b' =>
        by_cases h2 : cosetRep ιA (a₂ * ιA c) = 1
        · have hp : ιA (cosetCoeff ιA (a₂ * ιA c)) = a₂ * ιA c := by
            have := cosetCoeff_mul_rep ιA (a₂ * ιA c); rw [h2, mul_one] at this; exact this
          have hact : actA ιA ιB a₂ ⟨c, .inr b' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιA (a₂ * ιA c), .inr b' :: xs, hv, ha⟩ := by
            simp [actA, h2]
          have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c)) = a₁ * a₂ * ιA c := by
            rw [hp]; exact (mul_assoc a₁ a₂ (ιA c)).symm
          rw [hact]
          apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
        · have hact : actA ιA ιB a₂ ⟨c, .inr b' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιA (a₂ * ιA c), .inl (cosetRep ιA (a₂ * ιA c)) :: .inr b' :: xs,
                fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨cosetRep_idemp _ _, h2⟩
                  · exact hv z hz',
                ⟨by simp, ha⟩⟩ := by
            simp [actA, h2]
          have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c)) * cosetRep ιA (a₂ * ιA c) = a₁ * a₂ * ιA c := by
            rw [mul_assoc, cosetCoeff_mul_rep]; exact (mul_assoc a₁ a₂ (ιA c)).symm
          rw [hact]
          apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
      | inl a' =>
        by_cases h2 : cosetRep ιA (a₂ * ιA c * a') = 1
        · have hp : ιA (cosetCoeff ιA (a₂ * ιA c * a')) = a₂ * ιA c * a' := by
            have := cosetCoeff_mul_rep ιA (a₂ * ιA c * a'); rw [h2, mul_one] at this; exact this
          have hact : actA ιA ιB a₂ ⟨c, .inl a' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιA (a₂ * ιA c * a'), xs,
                fun z hz => hv z (List.mem_cons_of_mem _ hz), altList_tail ha⟩ := by
            simp [actA, h2]
          have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c * a')) = a₁ * a₂ * ιA c * a' := by
            rw [hp]; simp only [mul_assoc]
          rw [hact]
          cases xs with
          | nil =>
            apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
          | cons y ys =>
            cases y with
            | inl a'' => simp [AltList] at ha
            | inr b'' =>
              apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)
        · have hact : actA ιA ιB a₂ ⟨c, .inl a' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιA (a₂ * ιA c * a'), .inl (cosetRep ιA (a₂ * ιA c * a')) :: xs,
                fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨cosetRep_idemp _ _, h2⟩
                  · exact hv z (List.mem_cons_of_mem _ hz'),
                by cases xs with | nil => trivial | cons y ys => exact ⟨ha.1, ha.2⟩⟩ := by
            simp [actA, h2]
          have hprod : a₁ * ιA (cosetCoeff ιA (a₂ * ιA c * a')) * cosetRep ιA (a₂ * ιA c * a') =
              a₁ * a₂ * ιA c * a' := by
            rw [mul_assoc, cosetCoeff_mul_rep]; simp only [mul_assoc]
          rw [hact]
          apply RWord.ext' <;> (simp only [actA, hprod]; try split_ifs)

private lemma actB_mul (b₁ b₂ : B) (w : RWord ιA ιB) :
    actB ιA ιB (b₁ * b₂) w = actB ιA ιB b₁ (actB ιA ιB b₂ w) := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      by_cases h2 : cosetRep ιB (b₂ * ιB c) = 1
      · have hp : ιB (cosetCoeff ιB (b₂ * ιB c)) = b₂ * ιB c := by
          have := cosetCoeff_mul_rep ιB (b₂ * ιB c); rw [h2, mul_one] at this; exact this
        have hact : actB ιA ιB b₂ ⟨c, [], hv, ha⟩ =
            ⟨cosetCoeff ιB (b₂ * ιB c), [], fun _ hx => by simp at hx, trivial⟩ := by
          simp [actB, h2]
        have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c)) = b₁ * b₂ * ιB c := by
          rw [hp]; exact (mul_assoc b₁ b₂ (ιB c)).symm
        rw [hact]
        apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
      · have hact : actB ιA ιB b₂ ⟨c, [], hv, ha⟩ =
            ⟨cosetCoeff ιB (b₂ * ιB c), [.inr (cosetRep ιB (b₂ * ιB c))],
              fun x hx => by simp at hx; subst hx; exact ⟨cosetRep_idemp _ _, h2⟩, trivial⟩ := by
          simp [actB, h2]
        have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c)) * cosetRep ιB (b₂ * ιB c) = b₁ * b₂ * ιB c := by
          rw [mul_assoc, cosetCoeff_mul_rep]; exact (mul_assoc b₁ b₂ (ιB c)).symm
        rw [hact]
        apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
    | cons x xs =>
      cases x with
      | inl a' =>
        by_cases h2 : cosetRep ιB (b₂ * ιB c) = 1
        · have hp : ιB (cosetCoeff ιB (b₂ * ιB c)) = b₂ * ιB c := by
            have := cosetCoeff_mul_rep ιB (b₂ * ιB c); rw [h2, mul_one] at this; exact this
          have hact : actB ιA ιB b₂ ⟨c, .inl a' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιB (b₂ * ιB c), .inl a' :: xs, hv, ha⟩ := by
            simp [actB, h2]
          have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c)) = b₁ * b₂ * ιB c := by
            rw [hp]; exact (mul_assoc b₁ b₂ (ιB c)).symm
          rw [hact]
          apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
        · have hact : actB ιA ιB b₂ ⟨c, .inl a' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιB (b₂ * ιB c), .inr (cosetRep ιB (b₂ * ιB c)) :: .inl a' :: xs,
                fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨cosetRep_idemp _ _, h2⟩
                  · exact hv z hz',
                ⟨by simp, ha⟩⟩ := by
            simp [actB, h2]
          have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c)) * cosetRep ιB (b₂ * ιB c) = b₁ * b₂ * ιB c := by
            rw [mul_assoc, cosetCoeff_mul_rep]; exact (mul_assoc b₁ b₂ (ιB c)).symm
          rw [hact]
          apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
      | inr b' =>
        by_cases h2 : cosetRep ιB (b₂ * ιB c * b') = 1
        · have hp : ιB (cosetCoeff ιB (b₂ * ιB c * b')) = b₂ * ιB c * b' := by
            have := cosetCoeff_mul_rep ιB (b₂ * ιB c * b'); rw [h2, mul_one] at this; exact this
          have hact : actB ιA ιB b₂ ⟨c, .inr b' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιB (b₂ * ιB c * b'), xs,
                fun z hz => hv z (List.mem_cons_of_mem _ hz), altList_tail ha⟩ := by
            simp [actB, h2]
          have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c * b')) = b₁ * b₂ * ιB c * b' := by
            rw [hp]; simp only [mul_assoc]
          rw [hact]
          cases xs with
          | nil =>
            apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
          | cons y ys =>
            cases y with
            | inr b'' => simp [AltList] at ha
            | inl a'' =>
              apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)
        · have hact : actB ιA ιB b₂ ⟨c, .inr b' :: xs, hv, ha⟩ =
              ⟨cosetCoeff ιB (b₂ * ιB c * b'), .inr (cosetRep ιB (b₂ * ιB c * b')) :: xs,
                fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨cosetRep_idemp _ _, h2⟩
                  · exact hv z (List.mem_cons_of_mem _ hz'),
                by cases xs with | nil => trivial | cons y ys => exact ⟨ha.1, ha.2⟩⟩ := by
            simp [actB, h2]
          have hprod : b₁ * ιB (cosetCoeff ιB (b₂ * ιB c * b')) * cosetRep ιB (b₂ * ιB c * b') =
              b₁ * b₂ * ιB c * b' := by
            rw [mul_assoc, cosetCoeff_mul_rep]; simp only [mul_assoc]
          rw [hact]
          apply RWord.ext' <;> (simp only [actB, hprod]; try split_ifs)

private lemma actA_map (hιA : Function.Injective ιA) (c₀ : C) (w : RWord ιA ιB) :
    actA ιA ιB (ιA c₀) w = ⟨c₀ * w.head, w.tail, w.valid, w.alt⟩ := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      apply RWord.ext' <;>
        simp [actA, ← map_mul, cosetRep_map, cosetCoeff_map _ hιA]
    | cons x xs =>
      cases x with
      | inr b' =>
        apply RWord.ext' <;>
          simp [actA, ← map_mul, cosetRep_map, cosetCoeff_map _ hιA]
      | inl a' =>
        have hv' : cosetRep ιA a' = a' ∧ a' ≠ 1 := hv (.inl a') (by simp)
        have hrep : cosetRep ιA (ιA c₀ * ιA c * a') = a' := by
          rw [← map_mul, cosetRep_mul_left, hv'.1]
        have hcoeff : cosetCoeff ιA (ιA c₀ * ιA c * a') = c₀ * c := by
          rw [← map_mul, cosetCoeff_mul_left _ hιA, ← hv'.1, cosetCoeff_rep _ hιA, mul_one]
        apply RWord.ext' <;> (simp only [actA]; split_ifs <;> simp_all)

private lemma actB_map (hιB : Function.Injective ιB) (c₀ : C) (w : RWord ιA ιB) :
    actB ιA ιB (ιB c₀) w = ⟨c₀ * w.head, w.tail, w.valid, w.alt⟩ := by
  classical
  cases w with
  | mk c t hv ha =>
    cases t with
    | nil =>
      apply RWord.ext' <;>
        simp [actB, ← map_mul, cosetRep_map, cosetCoeff_map _ hιB]
    | cons x xs =>
      cases x with
      | inl a' =>
        apply RWord.ext' <;>
          simp [actB, ← map_mul, cosetRep_map, cosetCoeff_map _ hιB]
      | inr b' =>
        have hv' : cosetRep ιB b' = b' ∧ b' ≠ 1 := hv (.inr b') (by simp)
        have hrep : cosetRep ιB (ιB c₀ * ιB c * b') = b' := by
          rw [← map_mul, cosetRep_mul_left, hv'.1]
        have hcoeff : cosetCoeff ιB (ιB c₀ * ιB c * b') = c₀ * c := by
          rw [← map_mul, cosetCoeff_mul_left _ hιB, ← hv'.1, cosetCoeff_rep _ hιB, mul_one]
        apply RWord.ext' <;> (simp only [actB]; split_ifs <;> simp_all)

private lemma amalgamated_injections (hιA : Function.Injective ιA) (hιB : Function.Injective ιB) :
    ∃ (G : Type u) (_ : Group G) (α : A →* G) (β : B →* G),
      α.comp ιA = β.comp ιB ∧ Function.Injective α ∧ Function.Injective β := by
  classical
  let α : A →* Equiv.Perm (RWord ιA ιB) :=
    { toFun := fun a =>
        { toFun := actA ιA ιB a
          invFun := actA ιA ιB a⁻¹
          left_inv := fun w => by rw [← actA_mul, inv_mul_cancel, actA_one _ _ hιA]
          right_inv := fun w => by rw [← actA_mul, mul_inv_cancel, actA_one _ _ hιA] }
      map_one' := Equiv.ext (actA_one ιA ιB hιA)
      map_mul' := fun a₁ a₂ => Equiv.ext (actA_mul ιA ιB a₁ a₂) }
  let β : B →* Equiv.Perm (RWord ιA ιB) :=
    { toFun := fun b =>
        { toFun := actB ιA ιB b
          invFun := actB ιA ιB b⁻¹
          left_inv := fun w => by rw [← actB_mul, inv_mul_cancel, actB_one _ _ hιB]
          right_inv := fun w => by rw [← actB_mul, mul_inv_cancel, actB_one _ _ hιB] }
      map_one' := Equiv.ext (actB_one ιA ιB hιB)
      map_mul' := fun b₁ b₂ => Equiv.ext (actB_mul ιA ιB b₁ b₂) }
  refine ⟨Equiv.Perm (RWord ιA ιB), inferInstance, α, β, ?_, ?_, ?_⟩
  · apply MonoidHom.ext
    intro c
    apply Equiv.ext
    intro w
    change actA ιA ιB (ιA c) w = actB ιA ιB (ιB c) w
    rw [actA_map ιA ιB hιA, actB_map ιA ιB hιB]
  · intro a₁ a₂ h
    let w₀ : RWord ιA ιB := ⟨1, [], fun _ hx => by simp at hx, trivial⟩
    have hw : actA ιA ιB a₁ w₀ = actA ιA ιB a₂ w₀ := Equiv.congr_fun h w₀
    have hhead := congrArg RWord.head hw
    have htail := congrArg RWord.tail hw
    simp only [actA, w₀, map_one, mul_one] at hhead htail
    have hcoeff : cosetCoeff ιA a₁ = cosetCoeff ιA a₂ := by
      by_cases h1 : cosetRep ιA a₁ = 1 <;> by_cases h2 : cosetRep ιA a₂ = 1 <;>
        simp [h1, h2] at hhead <;> exact hhead
    have hrep : cosetRep ιA a₁ = cosetRep ιA a₂ := by
      by_cases h1 : cosetRep ιA a₁ = 1 <;> by_cases h2 : cosetRep ιA a₂ = 1 <;>
        simp [h1, h2] at htail
      · rw [h1, h2]
      · exact htail
    rw [← cosetCoeff_mul_rep ιA a₁, ← cosetCoeff_mul_rep ιA a₂, hcoeff, hrep]
  · intro b₁ b₂ h
    let w₀ : RWord ιA ιB := ⟨1, [], fun _ hx => by simp at hx, trivial⟩
    have hw : actB ιA ιB b₁ w₀ = actB ιA ιB b₂ w₀ := Equiv.congr_fun h w₀
    have hhead := congrArg RWord.head hw
    have htail := congrArg RWord.tail hw
    simp only [actB, w₀, map_one, mul_one] at hhead htail
    have hcoeff : cosetCoeff ιB b₁ = cosetCoeff ιB b₂ := by
      by_cases h1 : cosetRep ιB b₁ = 1 <;> by_cases h2 : cosetRep ιB b₂ = 1 <;>
        simp [h1, h2] at hhead <;> exact hhead
    have hrep : cosetRep ιB b₁ = cosetRep ιB b₂ := by
      by_cases h1 : cosetRep ιB b₁ = 1 <;> by_cases h2 : cosetRep ιB b₂ = 1 <;>
        simp [h1, h2] at htail
      · rw [h1, h2]
      · exact htail
    rw [← cosetCoeff_mul_rep ιB b₁, ← cosetCoeff_mul_rep ιB b₂, hcoeff, hrep]

end Amalgamated

end OMA.Mo404719Part1

namespace OMA.Mo404719Part2

open Set Filter Topology unitInterval

section VanKampen

variable {X : Type*} [TopologicalSpace X]
variable {U V : Set X} {x₀ : X} {G : Type*} [Group G]

private def sideSet (U V : Set X) (b : Bool) : Set X := if b then V else U

omit [TopologicalSpace X] in
private lemma mem_inter_of_ne_bool {b b' : Bool} {x : X}
    (hne : b' ≠ b) (h1 : x ∈ sideSet U V b) (h2 : x ∈ sideSet U V b') :
    x ∈ U ∩ V := by
  cases b <;> cases b' <;> simp [sideSet] at hne h1 h2 ⊢
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

private def liftPath {S : Set X} {y z : X} (γ : Path y z) (hγ : ∀ t, γ t ∈ S) :
    Path (⟨y, γ.source ▸ hγ 0⟩ : S) ⟨z, γ.target ▸ hγ 1⟩ where
  toFun t := ⟨γ t, hγ t⟩
  continuous_toFun := γ.continuous.subtype_mk hγ
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

private lemma liftPath_refl {S : Set X} {y : X} (hγ : ∀ t, (Path.refl y) t ∈ S) :
    liftPath (Path.refl y) hγ = Path.refl (⟨y, hγ 0⟩ : S) := by
  ext t; rfl

private lemma liftPath_trans {S : Set X} {y w z : X} (γ₁ : Path y w) (γ₂ : Path w z)
    (h₁ : ∀ t, γ₁ t ∈ S) (h₂ : ∀ t, γ₂ t ∈ S)
    (h₁₂ : ∀ t, (γ₁.trans γ₂) t ∈ S) :
    liftPath (γ₁.trans γ₂) h₁₂ = (liftPath γ₁ h₁).trans (liftPath γ₂ h₂) := by
  ext t; dsimp [liftPath, Path.trans]; split_ifs <;> rfl

private lemma liftPath_cast {S : Set X} {y z y' z' : X} (γ : Path y z)
    (hy : y' = y) (hz : z' = z) (hγ : ∀ t, γ t ∈ S) :
    liftPath (γ.cast hy hz) hγ =
      (liftPath γ hγ).cast (Subtype.ext hy) (Subtype.ext hz) := by
  ext t; rfl

private noncomputable def connPath (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (y : X) (hy : y ∈ U ∩ V) : Path x₀ y := by
  classical
  exact if h : y = x₀ then
    (Path.refl x₀).cast rfl h
  else
    (hconn.joinedIn x₀ hxUV y hy).somePath

private lemma connPath_mem (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (y : X) (hy : y ∈ U ∩ V) (t : I) : connPath hxUV hconn y hy t ∈ U ∩ V := by
  classical
  unfold connPath
  split_ifs with h
  · subst h; exact hxUV
  · exact (hconn.joinedIn x₀ hxUV y hy).somePath_mem t

private lemma connPath_self (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V)) :
    connPath hxUV hconn x₀ hxUV = Path.refl x₀ := by
  classical
  unfold connPath
  simp

private noncomputable def pieceVal
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (b : Bool) {y z : X} (γ : Path y z) (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (hγ : ∀ t, γ t ∈ sideSet U V b) : G :=
  match b with
  | false =>
    let p₁ : Path (⟨x₀, hxUV.1⟩ : U) ⟨y, hy.1⟩ :=
      liftPath (connPath hxUV hconn y hy) (fun t => (connPath_mem hxUV hconn y hy t).1)
    let p₂ : Path (⟨y, hy.1⟩ : U) ⟨z, hz.1⟩ := liftPath γ hγ
    let p₃ : Path (⟨x₀, hxUV.1⟩ : U) ⟨z, hz.1⟩ :=
      liftPath (connPath hxUV hconn z hz) (fun t => (connPath_mem hxUV hconn z hz t).1)
    α (Path.Homotopic.Quotient.mk ((p₁.trans p₂).trans p₃.symm))
  | true =>
    let p₁ : Path (⟨x₀, hxUV.2⟩ : V) ⟨y, hy.2⟩ :=
      liftPath (connPath hxUV hconn y hy) (fun t => (connPath_mem hxUV hconn y hy t).2)
    let p₂ : Path (⟨y, hy.2⟩ : V) ⟨z, hz.2⟩ := liftPath γ hγ
    let p₃ : Path (⟨x₀, hxUV.2⟩ : V) ⟨z, hz.2⟩ :=
      liftPath (connPath hxUV hconn z hz) (fun t => (connPath_mem hxUV hconn z hz t).2)
    β (Path.Homotopic.Quotient.mk ((p₁.trans p₂).trans p₃.symm))

private lemma pieceVal_homotopic
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (b : Bool) {y z : X} {γ₁ γ₂ : Path y z} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (h₁ : ∀ t, γ₁ t ∈ sideSet U V b) (h₂ : ∀ t, γ₂ t ∈ sideSet U V b)
    (hH : (liftPath γ₁ h₁).Homotopic (liftPath γ₂ h₂)) :
    pieceVal hxUV hconn α β b γ₁ hy hz h₁ = pieceVal hxUV hconn α β b γ₂ hy hz h₂ := by
  cases b <;>
    (dsimp [pieceVal]; congr 1; apply Path.Homotopic.Quotient.eq.mpr;
     exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) hH).hcomp (Path.Homotopic.refl _))

private lemma pieceVal_refl
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (b : Bool) {y : X} (hy : y ∈ U ∩ V) (hγ : ∀ t, (Path.refl y) t ∈ sideSet U V b) :
    pieceVal hxUV hconn α β b (Path.refl y) hy hy hγ = 1 := by
  have q1 : ∀ {S : Set X} {a c : S} (p : Path a c),
      Path.Homotopic.Quotient.mk ((p.trans (Path.refl c)).trans p.symm) =
      Path.Homotopic.Quotient.refl a := by
    intro S a c p
    apply Path.Homotopic.Quotient.eq.mpr
    exact ((Path.Homotopic.trans_refl p).hcomp (Path.Homotopic.refl p.symm)).trans
      (Path.Homotopic.trans_symm p)
  cases b
  · dsimp [pieceVal]; rw [liftPath_refl hγ, ← α.map_one]; congr 1; exact q1 _
  · dsimp [pieceVal]; rw [liftPath_refl hγ, ← β.map_one]; congr 1; exact q1 _

private lemma pieceVal_trans
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (b : Bool) {y w z : X} (γ₁ : Path y w) (γ₂ : Path w z)
    (hy : y ∈ U ∩ V) (hw : w ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (h₁ : ∀ t, γ₁ t ∈ sideSet U V b) (h₂ : ∀ t, γ₂ t ∈ sideSet U V b)
    (h₁₂ : ∀ t, (γ₁.trans γ₂) t ∈ sideSet U V b) :
    pieceVal hxUV hconn α β b (γ₁.trans γ₂) hy hz h₁₂ =
      pieceVal hxUV hconn α β b γ₂ hw hz h₂ * pieceVal hxUV hconn α β b γ₁ hy hw h₁ := by
  have qeq : ∀ {S : Set X} {a b c d : S} (p₁ : Path a b) (q₁ : Path b c)
      (p₂ : Path a c) (q₂ : Path c d) (p₃ : Path a d),
      Path.Homotopic.Quotient.mk ((p₁.trans (q₁.trans q₂)).trans p₃.symm) =
        Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.mk ((p₁.trans q₁).trans p₂.symm))
          (Path.Homotopic.Quotient.mk ((p₂.trans q₂).trans p₃.symm)) := by
    intro S a b c d p₁ q₁ p₂ q₂ p₃
    let P₁ := Path.Homotopic.Quotient.mk p₁
    let Q₁ := Path.Homotopic.Quotient.mk q₁
    let P₂ := Path.Homotopic.Quotient.mk p₂
    let Q₂ := Path.Homotopic.Quotient.mk q₂
    let P₃ := Path.Homotopic.Quotient.mk p₃
    change (P₁.trans (Q₁.trans Q₂)).trans P₃.symm =
      ((P₁.trans Q₁).trans P₂.symm).trans ((P₂.trans Q₂).trans P₃.symm)
    rw [Path.Homotopic.Quotient.trans_assoc (P₁.trans Q₁) P₂.symm,
        ← Path.Homotopic.Quotient.trans_assoc P₂.symm (P₂.trans Q₂),
        ← Path.Homotopic.Quotient.trans_assoc P₂.symm P₂ Q₂,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (P₁.trans Q₁) Q₂ P₃.symm,
        Path.Homotopic.Quotient.trans_assoc P₁ Q₁ Q₂]
  cases b
  · dsimp [pieceVal]; rw [← α.map_mul, liftPath_trans γ₁ γ₂ h₁ h₂ h₁₂]; congr 1; exact qeq _ _ _ _ _
  · dsimp [pieceVal]; rw [← β.map_mul, liftPath_trans γ₁ γ₂ h₁ h₂ h₁₂]; congr 1; exact qeq _ _ _ _ _

private lemma pieceVal_agree
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩))
    {y z : X} (γ : Path y z) (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (hγ : ∀ t, γ t ∈ U ∩ V) :
    pieceVal hxUV hconn α β false γ hy hz (fun t => (hγ t).1) =
    pieceVal hxUV hconn α β true γ hy hz (fun t => (hγ t).2) := by
  let p₁ : Path (⟨x₀, hxUV⟩ : ↥(U ∩ V)) ⟨y, hy⟩ :=
    liftPath (connPath hxUV hconn y hy) (connPath_mem hxUV hconn y hy)
  let p₂ : Path (⟨y, hy⟩ : ↥(U ∩ V)) ⟨z, hz⟩ := liftPath γ hγ
  let p₃ : Path (⟨x₀, hxUV⟩ : ↥(U ∩ V)) ⟨z, hz⟩ :=
    liftPath (connPath hxUV hconn z hz) (connPath_mem hxUV hconn z hz)
  let loop : FundamentalGroup (↥(U ∩ V)) ⟨x₀, hxUV⟩ :=
    Path.Homotopic.Quotient.mk ((p₁.trans p₂).trans p₃.symm)
  have h := DFunLike.congr_fun hagree loop
  have hL : (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) loop =
      Path.Homotopic.Quotient.mk
        (((liftPath (connPath hxUV hconn y hy) (fun t => (connPath_mem hxUV hconn y hy t).1)).trans
          (liftPath γ (fun t => (hγ t).1))).trans
          (liftPath (connPath hxUV hconn z hz) (fun t => (connPath_mem hxUV hconn z hz t).1)).symm) := by
    change Path.Homotopic.Quotient.mk (((p₁.trans p₂).trans p₃.symm).map _) = _
    congr 1
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  have hR : (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩) loop =
      Path.Homotopic.Quotient.mk
        (((liftPath (connPath hxUV hconn y hy) (fun t => (connPath_mem hxUV hconn y hy t).2)).trans
          (liftPath γ (fun t => (hγ t).2))).trans
          (liftPath (connPath hxUV hconn z hz) (fun t => (connPath_mem hxUV hconn z hz t).2)).symm) := by
    change Path.Homotopic.Quotient.mk (((p₁.trans p₂).trans p₃.symm).map _) = _
    congr 1
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  simp only [MonoidHom.comp_apply] at h
  rw [hL, hR] at h
  exact h

private lemma path_trans_mem {S : Set X} {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (t : I) : (p.trans q) t ∈ S := by
  rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

private lemma path_extend_of_mem {Y : Type*} [TopologicalSpace Y] {a b : Y} (γ : Path a b)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : γ.extend x = γ ⟨x, hx⟩ := by
  simp [Path.extend, Set.IccExtend_of_mem zero_le_one γ hx]

private lemma path_cast_rfl {a b : X} (p : Path a b) : p.cast rfl rfl = p := rfl

private structure Seg (U V : Set X) where
  src : X
  dst : X
  side : Bool
  path : Path src dst
  mem : ∀ t, path t ∈ sideSet U V side

private lemma seg_ext_eq {a₁ b₁ a₂ b₂ : X} {s₁ s₂ : Bool} (p₁ : Path a₁ b₁) (p₂ : Path a₂ b₂)
    (m₁ : ∀ t, p₁ t ∈ sideSet U V s₁) (m₂ : ∀ t, p₂ t ∈ sideSet U V s₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hs : s₁ = s₂) (hp : ∀ t, p₁ t = p₂ t) :
    (⟨a₁, b₁, s₁, p₁, m₁⟩ : Seg U V) = ⟨a₂, b₂, s₂, p₂, m₂⟩ := by
  subst ha; subst hb; subst hs
  have : p₁ = p₂ := by ext t; exact hp t
  subst this; rfl

private def ValidSegs (y z : X) : List (Seg U V) → Prop
  | [] => y = z
  | s :: rest => s.src = y ∧ ValidSegs s.dst z rest

private lemma validSegs_single (s : Seg U V) : ValidSegs s.src s.dst [s] := ⟨rfl, rfl⟩

private lemma validSegs_pair {a c : X} {s₁ s₂ : Seg U V}
    (h1 : s₁.src = a) (h2 : s₂.src = s₁.dst) (h3 : s₂.dst = c) :
    ValidSegs a c [s₁, s₂] := ⟨h1, h2, h3⟩

private lemma validSegs_append {y w z : X} {l₁ l₂ : List (Seg U V)}
    (h₁ : ValidSegs y w l₁) (h₂ : ValidSegs w z l₂) : ValidSegs y z (l₁ ++ l₂) := by
  induction l₁ generalizing y with
  | nil => exact h₁ ▸ h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2⟩

private noncomputable def evalRunS
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (b : Bool) {y w z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (acc : Path y w) (hacc : ∀ t, acc t ∈ sideSet U V b) :
    (l : List (Seg U V)) → ValidSegs w z l → G
  | [], h =>
    pieceVal hxUV hconn α β b (acc.cast rfl h.symm) hy hz hacc
  | s :: rest, h =>
    if hs : s.side = b then
      evalRunS hxUV hconn α β b hy hz (acc.trans (s.path.cast h.1.symm rfl))
        (path_trans_mem acc (s.path.cast h.1.symm rfl) hacc (fun t => hs ▸ s.mem t))
        rest h.2
    else
      have hw : w ∈ U ∩ V :=
        mem_inter_of_ne_bool hs (acc.target ▸ hacc 1) (h.1 ▸ s.path.source ▸ s.mem 0)
      evalRunS hxUV hconn α β s.side (h.1 ▸ hw) hz s.path s.mem rest h.2 *
        pieceVal hxUV hconn α β b acc hy hw hacc

private noncomputable def evalSegs
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {y z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V) :
    (l : List (Seg U V)) → ValidSegs y z l → G
  | [], _ => 1
  | s :: rest, h =>
    evalRunS hxUV hconn α β s.side (h.1 ▸ hy) hz s.path s.mem rest h.2

private lemma evalRunS_homotopic
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y w z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    {acc₁ acc₂ : Path y w}
    (h₁ : ∀ t, acc₁ t ∈ sideSet U V b) (h₂ : ∀ t, acc₂ t ∈ sideSet U V b)
    (hH : (liftPath acc₁ h₁).Homotopic (liftPath acc₂ h₂))
    (l : List (Seg U V)) (hl : ValidSegs w z l) :
    evalRunS hxUV hconn α β b hy hz acc₁ h₁ l hl =
    evalRunS hxUV hconn α β b hy hz acc₂ h₂ l hl := by
  induction l generalizing y w with
  | nil =>
    apply pieceVal_homotopic hxUV hconn α β b hy hz
    rw [liftPath_cast acc₁ rfl hl.symm h₁, liftPath_cast acc₂ rfl hl.symm h₂]
    exact hH.pathCast (Subtype.ext rfl) (Subtype.ext hl.symm)
  | cons s rest ih =>
    rcases hl with ⟨hsrc, hrest⟩
    dsimp [evalRunS]
    split_ifs with h
    · apply ih hy _ _ _ hrest
      rw [liftPath_trans acc₁ (s.path.cast hsrc.symm rfl) h₁ (fun t => h ▸ s.mem t),
          liftPath_trans acc₂ (s.path.cast hsrc.symm rfl) h₂ (fun t => h ▸ s.mem t)]
      exact hH.hcomp (Path.Homotopic.refl _)
    · rw [pieceVal_homotopic hxUV hconn α β b hy _ h₁ h₂ hH]

private lemma evalRunS_cast_acc
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y w w' z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (hw : w' = w) (acc : Path y w) (hacc : ∀ t, acc t ∈ sideSet U V b)
    (l : List (Seg U V)) (hl : ValidSegs w' z l) :
    evalRunS hxUV hconn α β b hy hz (acc.cast rfl hw) hacc l hl =
    evalRunS hxUV hconn α β b hy hz acc hacc l (hw ▸ hl) := by
  subst hw; rfl

private lemma evalRunS_trans_prefix
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y u v z : X} (hy : y ∈ U ∩ V) (hu : u ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (p : Path y u) (hp : ∀ t, p t ∈ sideSet U V b)
    (q : Path u v) (hq : ∀ t, q t ∈ sideSet U V b)
    (hpq : ∀ t, (p.trans q) t ∈ sideSet U V b)
    (l : List (Seg U V)) (hl : ValidSegs v z l) :
    evalRunS hxUV hconn α β b hy hz (p.trans q) hpq l hl =
      evalRunS hxUV hconn α β b hu hz q hq l hl * pieceVal hxUV hconn α β b p hy hu hp := by
  induction l generalizing v with
  | nil =>
    have hcast : (p.trans q).cast rfl hl.symm = p.trans (q.cast rfl hl.symm) := by
      ext t; rfl
    have heq : pieceVal hxUV hconn α β b ((p.trans q).cast rfl hl.symm) hy hz hpq =
        pieceVal hxUV hconn α β b (p.trans (q.cast rfl hl.symm)) hy hz (by rw [← hcast]; exact hpq) := by
      apply pieceVal_homotopic
      rw [show liftPath ((p.trans q).cast rfl hl.symm) hpq =
        liftPath (p.trans (q.cast rfl hl.symm)) (by rw [← hcast]; exact hpq) by ext t; rfl]
    rw [evalRunS, evalRunS, heq]
    exact pieceVal_trans hxUV hconn α β b p (q.cast rfl hl.symm) hy hu hz hp hq _
  | cons s rest ih =>
    rcases hl with ⟨hsrc, hrest⟩
    dsimp [evalRunS]
    split_ifs with hb
    · have hqs : ∀ t, (q.trans (s.path.cast hsrc.symm rfl)) t ∈ sideSet U V b :=
        path_trans_mem q (s.path.cast hsrc.symm rfl) hq (fun t => hb ▸ s.mem t)
      have hpqs : ∀ t, (p.trans (q.trans (s.path.cast hsrc.symm rfl))) t ∈ sideSet U V b :=
        path_trans_mem p (q.trans (s.path.cast hsrc.symm rfl)) hp hqs
      have hpq_s : ∀ t, ((p.trans q).trans (s.path.cast hsrc.symm rfl)) t ∈ sideSet U V b :=
        path_trans_mem (p.trans q) (s.path.cast hsrc.symm rfl) hpq (fun t => hb ▸ s.mem t)
      have hassoc : (liftPath ((p.trans q).trans (s.path.cast hsrc.symm rfl)) hpq_s).Homotopic
          (liftPath (p.trans (q.trans (s.path.cast hsrc.symm rfl))) hpqs) := by
        rw [liftPath_trans (p.trans q) _ hpq (fun t => hb ▸ s.mem t) hpq_s,
            liftPath_trans p q hp hq hpq,
            liftPath_trans p _ hp hqs hpqs,
            liftPath_trans q _ hq (fun t => hb ▸ s.mem t) hqs]
        exact Path.Homotopic.trans_assoc _ _ _
      rw [evalRunS_homotopic hxUV hconn α β hy hz _ hpqs hassoc rest hrest]
      exact ih (q.trans (s.path.cast hsrc.symm rfl)) hqs hpqs hrest
    · rw [pieceVal_trans hxUV hconn α β b p q hy hu _ hp hq hpq, mul_assoc]

private lemma evalRunS_append
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y w₁ w₂ z : X} (hy : y ∈ U ∩ V) (hw₂ : w₂ ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (acc : Path y w₁) (hacc : ∀ t, acc t ∈ sideSet U V b)
    (l₁ l₂ : List (Seg U V)) (h₁ : ValidSegs w₁ w₂ l₁) (h₂ : ValidSegs w₂ z l₂) :
    evalRunS hxUV hconn α β b hy hz acc hacc (l₁ ++ l₂) (validSegs_append h₁ h₂) =
      evalSegs hxUV hconn α β hw₂ hz l₂ h₂ * evalRunS hxUV hconn α β b hy hw₂ acc hacc l₁ h₁ := by
  induction l₁ generalizing b y w₁ with
  | nil =>
    subst h₁
    cases l₂ with
    | nil => subst h₂; simp only [List.nil_append, evalRunS, evalSegs, one_mul]
    | cons s rest =>
      rcases h₂ with ⟨hsrc, hrest⟩
      simp only [List.nil_append]
      dsimp only [evalRunS, evalSegs]
      split_ifs with h
      · subst h
        have htr := evalRunS_trans_prefix hxUV hconn α β hy hw₂ hz acc hacc
          (s.path.cast hsrc.symm rfl) s.mem (path_trans_mem acc (s.path.cast hsrc.symm rfl) hacc s.mem) rest hrest
        rw [htr]
        congr 1
        · cases hsrc; rfl
      · cases hsrc; rfl
  | cons s rest ih =>
    rcases h₁ with ⟨hsrc, hrest⟩
    simp only [List.cons_append]
    dsimp only [evalRunS]
    split_ifs with h
    · exact ih hy (acc.trans (s.path.cast hsrc.symm rfl)) _ hrest
    · rw [ih (hsrc ▸ mem_inter_of_ne_bool h (acc.target ▸ hacc 1) (hsrc ▸ s.path.source ▸ s.mem 0)) s.path s.mem hrest,
          mul_assoc]

private lemma evalSegs_append
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {y w z : X} (hy : y ∈ U ∩ V) (hw : w ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (l₁ l₂ : List (Seg U V)) (h₁ : ValidSegs y w l₁) (h₂ : ValidSegs w z l₂) :
    evalSegs hxUV hconn α β hy hz (l₁ ++ l₂) (validSegs_append h₁ h₂) =
      evalSegs hxUV hconn α β hw hz l₂ h₂ * evalSegs hxUV hconn α β hy hw l₁ h₁ := by
  cases l₁ with
  | nil => subst h₁; simp [evalSegs]
  | cons s rest =>
    exact evalRunS_append hxUV hconn α β (h₁.1 ▸ hy) hw hz s.path s.mem rest l₂ h₁.2 h₂

private lemma evalSegs_recolor
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩))
    {y a c z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (pre suf : List (Seg U V)) (hpre : ValidSegs y a pre) (hsuf : ValidSegs c z suf)
    (b₁ b₂ : Bool) (γ : Path a c) (hγ : ∀ t, γ t ∈ U ∩ V)
    (h₁ : ∀ t, γ t ∈ sideSet U V b₁) (h₂ : ∀ t, γ t ∈ sideSet U V b₂) :
    evalSegs hxUV hconn α β hy hz (pre ++ ⟨a, c, b₁, γ, h₁⟩ :: suf)
      (validSegs_append hpre ⟨rfl, hsuf⟩) =
    evalSegs hxUV hconn α β hy hz (pre ++ ⟨a, c, b₂, γ, h₂⟩ :: suf)
      (validSegs_append hpre ⟨rfl, hsuf⟩) := by
  have ha : a ∈ U ∩ V := γ.source ▸ hγ 0
  have hc : c ∈ U ∩ V := γ.target ▸ hγ 1
  have hsingle : ∀ b (hb : ∀ t, γ t ∈ sideSet U V b),
      evalSegs hxUV hconn α β ha hz (⟨a, c, b, γ, hb⟩ :: suf) ⟨rfl, hsuf⟩ =
        evalSegs hxUV hconn α β hc hz suf hsuf * pieceVal hxUV hconn α β b γ ha hc hb := by
    intro b hb
    have h := evalSegs_append hxUV hconn α β ha hc hz [⟨a, c, b, γ, hb⟩] suf (validSegs_single _) hsuf
    simpa only [List.singleton_append, evalSegs, evalRunS, path_cast_rfl] using h
  rw [evalSegs_append hxUV hconn α β hy ha hz pre (⟨a, c, b₁, γ, h₁⟩ :: suf) hpre ⟨rfl, hsuf⟩,
      evalSegs_append hxUV hconn α β hy ha hz pre (⟨a, c, b₂, γ, h₂⟩ :: suf) hpre ⟨rfl, hsuf⟩,
      hsingle b₁ h₁, hsingle b₂ h₂]
  congr 2
  cases b₁ <;> cases b₂
  · rfl
  · exact pieceVal_agree hxUV hconn α β hagree γ ha hc hγ
  · exact (pieceVal_agree hxUV hconn α β hagree γ ha hc hγ).symm
  · rfl

private lemma evalRunS_replace_homotopic
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b0 b : Bool} {y w a c z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (acc : Path y w) (hacc : ∀ t, acc t ∈ sideSet U V b0)
    (pre : List (Seg U V)) (hpre : ValidSegs w a pre)
    (l₁ l₂ : List (Seg U V)) (hl₁ : ValidSegs a c l₁) (hl₂ : ValidSegs a c l₂)
    (suf : List (Seg U V)) (hsuf : ValidSegs c z suf)
    (hstep : ∀ {u : X} (hu : u ∈ U ∩ V) (p : Path u a) (hp : ∀ t, p t ∈ sideSet U V b),
      evalRunS hxUV hconn α β b hu hz p hp (l₁ ++ suf) (validSegs_append hl₁ hsuf) =
      evalRunS hxUV hconn α β b hu hz p hp (l₂ ++ suf) (validSegs_append hl₂ hsuf))
    (hstep_fresh : ∀ (ha : a ∈ U ∩ V),
      evalSegs hxUV hconn α β ha hz (l₁ ++ suf) (validSegs_append hl₁ hsuf) =
      evalSegs hxUV hconn α β ha hz (l₂ ++ suf) (validSegs_append hl₂ hsuf))
    (hstart₁ : ∀ s, l₁.head? = some s → s.side = b)
    (hstart₂ : ∀ s, l₂.head? = some s → s.side = b)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) :
    evalRunS hxUV hconn α β b0 hy hz acc hacc (pre ++ (l₁ ++ suf))
      (validSegs_append hpre (validSegs_append hl₁ hsuf)) =
    evalRunS hxUV hconn α β b0 hy hz acc hacc (pre ++ (l₂ ++ suf))
      (validSegs_append hpre (validSegs_append hl₂ hsuf)) := by
  induction pre generalizing b0 y w with
  | nil =>
    subst hpre
    cases l₁ with
    | nil => exact (hne₁ rfl).elim
    | cons s₁ r₁ =>
      cases l₂ with
      | nil => exact (hne₂ rfl).elim
      | cons s₂ r₂ =>
        have hs1 : s₁.side = b := hstart₁ s₁ rfl
        have hs2 : s₂.side = b := hstart₂ s₂ rfl
        by_cases hbb : b = b0
        · subst hbb
          exact hstep hy acc hacc
        · have ha : w ∈ U ∩ V :=
            mem_inter_of_ne_bool (by rwa [hs1]) (acc.target ▸ hacc 1) (hl₁.1 ▸ s₁.path.source ▸ s₁.mem 0)
          have h1 : evalRunS hxUV hconn α β b0 hy hz acc hacc ((s₁ :: r₁) ++ suf)
              (validSegs_append hl₁ hsuf) =
            evalSegs hxUV hconn α β ha hz ((s₁ :: r₁) ++ suf) (validSegs_append hl₁ hsuf) *
              pieceVal hxUV hconn α β b0 acc hy ha hacc := by
            simp only [List.cons_append]
            dsimp only [evalRunS, evalSegs]
            rw [dif_neg (by rwa [hs1])]
          have h2 : evalRunS hxUV hconn α β b0 hy hz acc hacc ((s₂ :: r₂) ++ suf)
              (validSegs_append hl₂ hsuf) =
            evalSegs hxUV hconn α β ha hz ((s₂ :: r₂) ++ suf) (validSegs_append hl₂ hsuf) *
              pieceVal hxUV hconn α β b0 acc hy ha hacc := by
            simp only [List.cons_append]
            dsimp only [evalRunS, evalSegs]
            rw [dif_neg (by rwa [hs2])]
          simpa only [List.nil_append] using (h1.trans ((congrArg (· * _) (hstep_fresh ha)).trans h2.symm))
  | cons s rest ih =>
    rcases hpre with ⟨hsrc, hrest⟩
    simp only [List.cons_append]
    dsimp only [evalRunS]
    split_ifs with h
    · exact ih hy (acc.trans (s.path.cast hsrc.symm rfl)) _ hrest
    · congr 1
      exact ih (hsrc ▸ mem_inter_of_ne_bool h (acc.target ▸ hacc 1) (hsrc ▸ s.path.source ▸ s.mem 0))
        s.path s.mem hrest

private lemma evalSegs_replace_pair
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y a c z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (pre suf : List (Seg U V)) (hpre : ValidSegs y a pre) (hsuf : ValidSegs c z suf)
    {m₁ m₂ : X}
    (γ₁ : Path a m₁) (γ₂ : Path m₁ c) (δ₁ : Path a m₂) (δ₂ : Path m₂ c)
    (hγ₁ : ∀ t, γ₁ t ∈ sideSet U V b) (hγ₂ : ∀ t, γ₂ t ∈ sideSet U V b)
    (hδ₁ : ∀ t, δ₁ t ∈ sideSet U V b) (hδ₂ : ∀ t, δ₂ t ∈ sideSet U V b)
    (hH : ((liftPath γ₁ hγ₁).trans (liftPath γ₂ hγ₂)).Homotopic
          ((liftPath δ₁ hδ₁).trans (liftPath δ₂ hδ₂))) :
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, m₁, b, γ₁, hγ₁⟩ :: ⟨m₁, c, b, γ₂, hγ₂⟩ :: suf))
      (validSegs_append hpre ⟨rfl, rfl, hsuf⟩) =
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, m₂, b, δ₁, hδ₁⟩ :: ⟨m₂, c, b, δ₂, hδ₂⟩ :: suf))
      (validSegs_append hpre ⟨rfl, rfl, hsuf⟩) := by
  let sγ₁ : Seg U V := ⟨a, m₁, b, γ₁, hγ₁⟩
  let sγ₂ : Seg U V := ⟨m₁, c, b, γ₂, hγ₂⟩
  let sδ₁ : Seg U V := ⟨a, m₂, b, δ₁, hδ₁⟩
  let sδ₂ : Seg U V := ⟨m₂, c, b, δ₂, hδ₂⟩
  have hvγ : ValidSegs a c [sγ₁, sγ₂] := validSegs_pair rfl rfl rfl
  have hvδ : ValidSegs a c [sδ₁, sδ₂] := validSegs_pair rfl rfl rfl
  have hstep : ∀ {u : X} (hu : u ∈ U ∩ V) (p : Path u a) (hp : ∀ t, p t ∈ sideSet U V b),
      evalRunS hxUV hconn α β b hu hz p hp ([sγ₁, sγ₂] ++ suf) (validSegs_append hvγ hsuf) =
      evalRunS hxUV hconn α β b hu hz p hp ([sδ₁, sδ₂] ++ suf) (validSegs_append hvδ hsuf) := by
    intro u hu p hp
    simp only [List.cons_append, List.nil_append]
    dsimp only [evalRunS, sγ₁, sγ₂, sδ₁, sδ₂]
    simp only [dite_true]
    apply evalRunS_homotopic hxUV hconn α β hu hz
    have h1 : ∀ t, (p.trans γ₁) t ∈ sideSet U V b := path_trans_mem p γ₁ hp hγ₁
    have h2 : ∀ t, (p.trans δ₁) t ∈ sideSet U V b := path_trans_mem p δ₁ hp hδ₁
    change (liftPath ((p.trans γ₁).trans γ₂) (path_trans_mem (p.trans γ₁) γ₂ h1 hγ₂)).Homotopic
      (liftPath ((p.trans δ₁).trans δ₂) (path_trans_mem (p.trans δ₁) δ₂ h2 hδ₂))
    rw [liftPath_trans (p.trans γ₁) γ₂ h1 hγ₂, liftPath_trans p γ₁ hp hγ₁ h1,
        liftPath_trans (p.trans δ₁) δ₂ h2 hδ₂, liftPath_trans p δ₁ hp hδ₁ h2]
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp hH).trans (Path.Homotopic.trans_assoc _ _ _).symm)
  have hfresh : ∀ (ha : a ∈ U ∩ V),
      evalSegs hxUV hconn α β ha hz ([sγ₁, sγ₂] ++ suf) (validSegs_append hvγ hsuf) =
      evalSegs hxUV hconn α β ha hz ([sδ₁, sδ₂] ++ suf) (validSegs_append hvδ hsuf) := by
    intro ha
    simp only [List.cons_append, List.nil_append]
    dsimp only [evalSegs, evalRunS, sγ₁, sγ₂, sδ₁, sδ₂]
    simp only [dite_true]
    apply evalRunS_homotopic hxUV hconn α β ha hz
    change (liftPath (γ₁.trans γ₂) (path_trans_mem γ₁ γ₂ hγ₁ hγ₂)).Homotopic
      (liftPath (δ₁.trans δ₂) (path_trans_mem δ₁ δ₂ hδ₁ hδ₂))
    rw [liftPath_trans γ₁ γ₂ hγ₁ hγ₂, liftPath_trans δ₁ δ₂ hδ₁ hδ₂]
    exact hH
  cases pre with
  | nil =>
    subst hpre
    exact hfresh hy
  | cons s rest =>
    exact evalRunS_replace_homotopic hxUV hconn α β (hpre.1 ▸ hy) hz s.path s.mem rest hpre.2
      [sγ₁, sγ₂] [sδ₁, sδ₂] hvγ hvδ suf hsuf hstep hfresh
      (fun _ h => by simp at h; subst h; rfl) (fun _ h => by simp at h; subst h; rfl)
      (by simp) (by simp)

private lemma evalSegs_replace_one_with_two
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y a c z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (pre suf : List (Seg U V)) (hpre : ValidSegs y a pre) (hsuf : ValidSegs c z suf)
    {m : X}
    (γ : Path a c) (δ₁ : Path a m) (δ₂ : Path m c)
    (hγ : ∀ t, γ t ∈ sideSet U V b)
    (hδ₁ : ∀ t, δ₁ t ∈ sideSet U V b) (hδ₂ : ∀ t, δ₂ t ∈ sideSet U V b)
    (hH : (liftPath γ hγ).Homotopic ((liftPath δ₁ hδ₁).trans (liftPath δ₂ hδ₂))) :
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, c, b, γ, hγ⟩ :: suf))
      (validSegs_append hpre ⟨rfl, hsuf⟩) =
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, m, b, δ₁, hδ₁⟩ :: ⟨m, c, b, δ₂, hδ₂⟩ :: suf))
      (validSegs_append hpre ⟨rfl, rfl, hsuf⟩) := by
  let sγ : Seg U V := ⟨a, c, b, γ, hγ⟩
  let sδ₁ : Seg U V := ⟨a, m, b, δ₁, hδ₁⟩
  let sδ₂ : Seg U V := ⟨m, c, b, δ₂, hδ₂⟩
  have hvγ : ValidSegs a c [sγ] := validSegs_single sγ
  have hvδ : ValidSegs a c [sδ₁, sδ₂] := validSegs_pair rfl rfl rfl
  have hstep : ∀ {u : X} (hu : u ∈ U ∩ V) (p : Path u a) (hp : ∀ t, p t ∈ sideSet U V b),
      evalRunS hxUV hconn α β b hu hz p hp ([sγ] ++ suf) (validSegs_append hvγ hsuf) =
      evalRunS hxUV hconn α β b hu hz p hp ([sδ₁, sδ₂] ++ suf) (validSegs_append hvδ hsuf) := by
    intro u hu p hp
    simp only [List.cons_append, List.nil_append]
    dsimp only [evalRunS, sγ, sδ₁, sδ₂]
    simp only [dite_true]
    apply evalRunS_homotopic hxUV hconn α β hu hz
    have h2 : ∀ t, (p.trans δ₁) t ∈ sideSet U V b := path_trans_mem p δ₁ hp hδ₁
    change (liftPath (p.trans γ) (path_trans_mem p γ hp hγ)).Homotopic
      (liftPath ((p.trans δ₁).trans δ₂) (path_trans_mem (p.trans δ₁) δ₂ h2 hδ₂))
    rw [liftPath_trans p γ hp hγ, liftPath_trans (p.trans δ₁) δ₂ h2 hδ₂,
        liftPath_trans p δ₁ hp hδ₁ h2]
    exact ((Path.Homotopic.refl _).hcomp hH).trans (Path.Homotopic.trans_assoc _ _ _).symm
  have hfresh : ∀ (ha : a ∈ U ∩ V),
      evalSegs hxUV hconn α β ha hz ([sγ] ++ suf) (validSegs_append hvγ hsuf) =
      evalSegs hxUV hconn α β ha hz ([sδ₁, sδ₂] ++ suf) (validSegs_append hvδ hsuf) := by
    intro ha
    simp only [List.cons_append, List.nil_append]
    dsimp only [evalSegs, evalRunS, sγ, sδ₁, sδ₂]
    simp only [dite_true]
    apply evalRunS_homotopic hxUV hconn α β ha hz
    change (liftPath γ hγ).Homotopic (liftPath (δ₁.trans δ₂) (path_trans_mem δ₁ δ₂ hδ₁ hδ₂))
    rw [liftPath_trans δ₁ δ₂ hδ₁ hδ₂]
    exact hH
  cases pre with
  | nil =>
    subst hpre
    exact hfresh hy
  | cons s rest =>
    exact evalRunS_replace_homotopic hxUV hconn α β (hpre.1 ▸ hy) hz s.path s.mem rest hpre.2
      [sγ] [sδ₁, sδ₂] hvγ hvδ suf hsuf hstep hfresh
      (fun _ h => by simp at h; subst h; rfl) (fun _ h => by simp at h; subst h; rfl)
      (by simp) (by simp)

private lemma evalSegs_replace_one
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {b : Bool} {y a c z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    (pre suf : List (Seg U V)) (hpre : ValidSegs y a pre) (hsuf : ValidSegs c z suf)
    (γ₁ γ₂ : Path a c)
    (hγ₁ : ∀ t, γ₁ t ∈ sideSet U V b) (hγ₂ : ∀ t, γ₂ t ∈ sideSet U V b)
    (hH : (liftPath γ₁ hγ₁).Homotopic (liftPath γ₂ hγ₂)) :
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, c, b, γ₁, hγ₁⟩ :: suf))
      (validSegs_append hpre ⟨rfl, hsuf⟩) =
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨a, c, b, γ₂, hγ₂⟩ :: suf))
      (validSegs_append hpre ⟨rfl, hsuf⟩) := by
  let sγ₁ : Seg U V := ⟨a, c, b, γ₁, hγ₁⟩
  let sγ₂ : Seg U V := ⟨a, c, b, γ₂, hγ₂⟩
  have hv₁ : ValidSegs a c [sγ₁] := validSegs_single sγ₁
  have hv₂ : ValidSegs a c [sγ₂] := validSegs_single sγ₂
  have hstep : ∀ {u : X} (hu : u ∈ U ∩ V) (p : Path u a) (hp : ∀ t, p t ∈ sideSet U V b),
      evalRunS hxUV hconn α β b hu hz p hp ([sγ₁] ++ suf) (validSegs_append hv₁ hsuf) =
      evalRunS hxUV hconn α β b hu hz p hp ([sγ₂] ++ suf) (validSegs_append hv₂ hsuf) := by
    intro u hu p hp
    simp only [List.cons_append, List.nil_append]
    dsimp only [evalRunS, sγ₁, sγ₂]
    simp only [dite_true]
    apply evalRunS_homotopic hxUV hconn α β hu hz
    change (liftPath (p.trans γ₁) (path_trans_mem p γ₁ hp hγ₁)).Homotopic
      (liftPath (p.trans γ₂) (path_trans_mem p γ₂ hp hγ₂))
    rw [liftPath_trans p γ₁ hp hγ₁, liftPath_trans p γ₂ hp hγ₂]
    exact (Path.Homotopic.refl _).hcomp hH
  have hfresh : ∀ (ha : a ∈ U ∩ V),
      evalSegs hxUV hconn α β ha hz ([sγ₁] ++ suf) (validSegs_append hv₁ hsuf) =
      evalSegs hxUV hconn α β ha hz ([sγ₂] ++ suf) (validSegs_append hv₂ hsuf) := fun ha =>
    evalRunS_homotopic hxUV hconn α β ha hz hγ₁ hγ₂ hH suf hsuf
  cases pre with
  | nil => subst hpre; exact hfresh hy
  | cons s rest =>
    exact evalRunS_replace_homotopic hxUV hconn α β (hpre.1 ▸ hy) hz s.path s.mem rest hpre.2
      [sγ₁] [sγ₂] hv₁ hv₂ suf hsuf hstep hfresh
      (fun _ h => by simp at h; subst h; rfl) (fun _ h => by simp at h; subst h; rfl)
      (by simp) (by simp)

private lemma evalSegs_congr
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {y z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    {l₁ l₂ : List (Seg U V)} (heq : l₁ = l₂)
    (h₁ : ValidSegs y z l₁) (h₂ : ValidSegs y z l₂) :
    evalSegs hxUV hconn α β hy hz l₁ h₁ = evalSegs hxUV hconn α β hy hz l₂ h₂ := by
  subst heq; rfl

private noncomputable def gridFrac (N k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg N)⟩

private noncomputable def gridSeg (N : ℕ) (_hN : 0 < N) (k : ℕ) (hk : k < N) (t : I) : I :=
  ⟨((k : ℝ) + (t : ℝ)) / (N : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg k) t.2.1) (Nat.cast_nonneg N),
    div_le_one_of_le₀
      (by have h1 : (k : ℝ) + 1 ≤ (N : ℝ) := (by exact_mod_cast Nat.succ_le_of_lt hk); linarith [t.2.2])
      (Nat.cast_nonneg N)⟩

private lemma gridSeg_continuous (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    Continuous (gridSeg N hN k hk) := by unfold gridSeg; fun_prop

private lemma gridSeg_zero (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    gridSeg N hN k hk 0 = gridFrac N k hk.le := by apply Subtype.ext; simp [gridSeg, gridFrac]

private lemma gridSeg_one (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    gridSeg N hN k hk 1 = gridFrac N (k + 1) hk := by apply Subtype.ext; simp [gridSeg, gridFrac]

private lemma gridFrac_zero (N : ℕ) : gridFrac N 0 (Nat.zero_le N) = 0 := by
  apply Subtype.ext; simp [gridFrac]

private lemma gridFrac_self (N : ℕ) (hN : 0 < N) : gridFrac N N le_rfl = 1 := by
  apply Subtype.ext; simp [gridFrac, div_self (Nat.cast_ne_zero (R := ℝ) |>.mpr hN.ne')]

private lemma gridFrac_mul (N M : ℕ) (hM : 0 < M) (k : ℕ) (hk : k ≤ N) :
    gridFrac (N * M) (k * M) (Nat.mul_le_mul_right M hk) = gridFrac N k hk := by
  apply Subtype.ext; simp only [gridFrac, Nat.cast_mul]
  exact mul_div_mul_right (k : ℝ) (N : ℝ) (Nat.cast_ne_zero.mpr hM.ne')

private noncomputable def segPath {a b : X} (γ : Path a b) (p q : I) : Path (γ p) (γ q) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (p : ℝ) + (t : ℝ) * (q : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) p.2.1) (mul_nonneg t.2.1 q.2.1),
    by nlinarith [t.2.1, t.2.2, p.2.1, p.2.2, q.2.1, q.2.2]⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

private noncomputable def subPath {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    Path (γ (gridFrac N k hk.le)) (γ (gridFrac N (k + 1) hk)) where
  toFun t := γ (gridSeg N hN k hk t)
  continuous_toFun := γ.continuous.comp (gridSeg_continuous N hN k hk)
  source' := congrArg γ (gridSeg_zero N hN k hk)
  target' := congrArg γ (gridSeg_one N hN k hk)

private lemma segPath_eq_subPath {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    segPath γ (gridFrac N k hk.le) (gridFrac N (k + 1) hk) = subPath γ N hN k hk := by
  ext t; dsimp [segPath, subPath]; congr 1; apply Subtype.ext
  change (1 - (t : ℝ)) * ((k : ℝ) / (N : ℝ)) + (t : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) =
    ((k : ℝ) + (t : ℝ)) / (N : ℝ)
  push_cast; ring

private lemma segPath_split_homotopic {S : Set X} {a b : X} (γ : Path a b)
    (p q r : I) (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (hS : ∀ u : I, (p : ℝ) ≤ u → (u : ℝ) ≤ r → γ u ∈ S) :
    (liftPath (segPath γ p r) (fun t => hS _ (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2]))).Homotopic
      ((liftPath (segPath γ p q) (fun t => hS _ (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2]))).trans
       (liftPath (segPath γ q r) (fun t => hS _ (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2])))) := by
  let f1 (t : I) : ℝ := (1 - (t : ℝ)) * (p : ℝ) + (t : ℝ) * (r : ℝ)
  let f2 (t : I) : ℝ := (p : ℝ) + ((q : ℝ) - (p : ℝ)) * min (2 * (t : ℝ)) 1 +
    ((r : ℝ) - (q : ℝ)) * max (2 * (t : ℝ) - 1) 0
  have hf1 : ∀ t : I, (p : ℝ) ≤ f1 t ∧ f1 t ≤ r := fun t => ⟨by dsimp [f1]; nlinarith [t.2.1, t.2.2], by dsimp [f1]; nlinarith [t.2.1, t.2.2]⟩
  have hf2 : ∀ t : I, (p : ℝ) ≤ f2 t ∧ f2 t ≤ r := fun t => by
    have hm1 : 0 ≤ min (2 * (t : ℝ)) 1 := le_min (by linarith [t.2.1]) zero_le_one
    have hm2 : min (2 * (t : ℝ)) 1 ≤ 1 := min_le_right _ _
    have hx1 : 0 ≤ max (2 * (t : ℝ) - 1) 0 := le_max_right _ _
    have hx2 : max (2 * (t : ℝ) - 1) 0 ≤ 1 := max_le (by linarith [t.2.2]) zero_le_one
    exact ⟨by dsimp [f2]; nlinarith, by dsimp [f2]; nlinarith⟩
  have hmem : ∀ s t : I, (p : ℝ) ≤ (1 - (s : ℝ)) * f1 t + (s : ℝ) * f2 t ∧
      (1 - (s : ℝ)) * f1 t + (s : ℝ) * f2 t ≤ r := fun s t =>
    ⟨by nlinarith [s.2.1, s.2.2, (hf1 t).1, (hf2 t).1], by nlinarith [s.2.1, s.2.2, (hf1 t).2, (hf2 t).2]⟩
  refine ⟨{
    toFun := fun st =>
      let u : I := ⟨(1 - (st.1 : ℝ)) * f1 st.2 + (st.1 : ℝ) * f2 st.2,
        le_trans p.2.1 (hmem st.1 st.2).1, le_trans (hmem st.1 st.2).2 r.2.2⟩
      ⟨γ u, hS u (hmem st.1 st.2).1 (hmem st.1 st.2).2⟩
    continuous_toFun := Continuous.subtype_mk (γ.continuous.comp (Continuous.subtype_mk (by dsimp [f1, f2]; fun_prop) _)) _
    map_zero_left := fun t => by
      apply Subtype.ext; dsimp [liftPath, segPath]; congr 1; apply Subtype.ext; simp [f1]
    map_one_left := fun t => by
      apply Subtype.ext; dsimp [Path.trans, liftPath, segPath]
      split_ifs with ht
      · have h2t : (2 * (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
        rw [path_extend_of_mem _ h2t]
        dsimp [segPath]; congr 1; apply Subtype.ext
        have hmin : min (2 * (t : ℝ)) 1 = 2 * (t : ℝ) := min_eq_left (by linarith)
        have hmax : max (2 * (t : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
        simp [f2, hmin, hmax]; ring
      · have h2t : (2 * (t : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        rw [path_extend_of_mem _ h2t]
        dsimp [segPath]; congr 1; apply Subtype.ext
        have hmin : min (2 * (t : ℝ)) 1 = 1 := min_eq_right (by linarith)
        have hmax : max (2 * (t : ℝ) - 1) 0 = 2 * (t : ℝ) - 1 := max_eq_left (by linarith)
        simp [f2, hmin, hmax]; ring
    prop' := fun s t ht => by
      rcases ht with rfl | ht
      · apply Subtype.ext; dsimp [liftPath, segPath]; congr 1; apply Subtype.ext
        simp [f1, f2]; ring
      · rw [Set.mem_singleton_iff] at ht; subst ht
        apply Subtype.ext; dsimp [liftPath, segPath]; congr 1; apply Subtype.ext
        simp [f1, f2]; ring
  }⟩

private lemma gridSquare_homotopic {S : Set X} (F : C(I × I, X))
    (N : ℕ) (hN : 0 < N) (i j : ℕ) (hi : i < N) (hj : j < N)
    (hS : ∀ u v : I, F (gridSeg N hN i hi u, gridSeg N hN j hj v) ∈ S)
    (hB : Path (F (gridFrac N i hi.le, gridFrac N j hj.le)) (F (gridFrac N (i + 1) hi, gridFrac N j hj.le)))
    (vR : Path (F (gridFrac N (i + 1) hi, gridFrac N j hj.le)) (F (gridFrac N (i + 1) hi, gridFrac N (j + 1) hj)))
    (vL : Path (F (gridFrac N i hi.le, gridFrac N j hj.le)) (F (gridFrac N i hi.le, gridFrac N (j + 1) hj)))
    (hT : Path (F (gridFrac N i hi.le, gridFrac N (j + 1) hj)) (F (gridFrac N (i + 1) hi, gridFrac N (j + 1) hj)))
    (ehB : ∀ t, hB t = F (gridSeg N hN i hi t, gridFrac N j hj.le))
    (evR : ∀ t, vR t = F (gridFrac N (i + 1) hi, gridSeg N hN j hj t))
    (evL : ∀ t, vL t = F (gridFrac N i hi.le, gridSeg N hN j hj t))
    (ehT : ∀ t, hT t = F (gridSeg N hN i hi t, gridFrac N (j + 1) hj))
    (mhB : ∀ t, hB t ∈ S) (mvR : ∀ t, vR t ∈ S) (mvL : ∀ t, vL t ∈ S) (mhT : ∀ t, hT t ∈ S) :
    ((liftPath hB mhB).trans (liftPath vR mvR)).Homotopic
    ((liftPath vL mvL).trans (liftPath hT mhT)) := by
  let u1 (t : I) : ℝ := min (2 * (t : ℝ)) 1
  let v1 (t : I) : ℝ := max (2 * (t : ℝ) - 1) 0
  let u2 (t : I) : ℝ := max (2 * (t : ℝ) - 1) 0
  let v2 (t : I) : ℝ := min (2 * (t : ℝ)) 1
  have hu1 : ∀ t : I, 0 ≤ u1 t ∧ u1 t ≤ 1 := fun t => ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  have hv1 : ∀ t : I, 0 ≤ v1 t ∧ v1 t ≤ 1 := fun t => ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hu : ∀ s t : I, 0 ≤ (1 - (s : ℝ)) * u1 t + (s : ℝ) * u2 t ∧ (1 - (s : ℝ)) * u1 t + (s : ℝ) * u2 t ≤ 1 :=
    fun s t => ⟨by nlinarith [s.2.1, s.2.2, (hu1 t).1, (hv1 t).1], by nlinarith [s.2.1, s.2.2, (hu1 t).2, (hv1 t).2]⟩
  have hv : ∀ s t : I, 0 ≤ (1 - (s : ℝ)) * v1 t + (s : ℝ) * v2 t ∧ (1 - (s : ℝ)) * v1 t + (s : ℝ) * v2 t ≤ 1 :=
    fun s t => ⟨by nlinarith [s.2.1, s.2.2, (hv1 t).1, (hu1 t).1], by nlinarith [s.2.1, s.2.2, (hv1 t).2, (hu1 t).2]⟩
  refine ⟨{
    toFun := fun st =>
      let uu : I := ⟨(1 - (st.1 : ℝ)) * u1 st.2 + (st.1 : ℝ) * u2 st.2, (hu st.1 st.2).1, (hu st.1 st.2).2⟩
      let vv : I := ⟨(1 - (st.1 : ℝ)) * v1 st.2 + (st.1 : ℝ) * v2 st.2, (hv st.1 st.2).1, (hv st.1 st.2).2⟩
      ⟨F (gridSeg N hN i hi uu, gridSeg N hN j hj vv), hS uu vv⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (F.continuous.comp ?_) _
      exact ((gridSeg_continuous N hN i hi).comp (Continuous.subtype_mk (by dsimp [u1, u2]; fun_prop) _)).prodMk
            ((gridSeg_continuous N hN j hj).comp (Continuous.subtype_mk (by dsimp [v1, v2]; fun_prop) _))
    map_zero_left := fun t => by
      apply Subtype.ext; dsimp [Path.trans, liftPath]
      split_ifs with ht
      · have h2t : (2 * (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
        rw [path_extend_of_mem _ h2t]; dsimp [liftPath]; rw [ehB]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; congr 1; apply Subtype.ext; simp [u1, min_eq_left (show 2 * (t : ℝ) ≤ 1 by linarith)]
        · dsimp only; rw [← gridSeg_zero N hN j hj]; congr 1; apply Subtype.ext
          simp [v1, max_eq_right (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)]
      · have h2t : (2 * (t : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        rw [path_extend_of_mem _ h2t]; dsimp [liftPath]; rw [evR]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; rw [← gridSeg_one N hN i hi]; congr 1; apply Subtype.ext
          simp [u1, min_eq_right (show (1 : ℝ) ≤ 2 * (t : ℝ) by linarith)]
        · dsimp only; congr 1; apply Subtype.ext; simp [v1, max_eq_left (show (0 : ℝ) ≤ 2 * (t : ℝ) - 1 by linarith)]
    map_one_left := fun t => by
      apply Subtype.ext; dsimp [Path.trans, liftPath]
      split_ifs with ht
      · have h2t : (2 * (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
        rw [path_extend_of_mem _ h2t]; dsimp [liftPath]; rw [evL]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; rw [← gridSeg_zero N hN i hi]; congr 1; apply Subtype.ext
          simp [u2, max_eq_right (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)]
        · dsimp only; congr 1; apply Subtype.ext; simp [v2, min_eq_left (show 2 * (t : ℝ) ≤ 1 by linarith)]
      · have h2t : (2 * (t : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        rw [path_extend_of_mem _ h2t]; dsimp [liftPath]; rw [ehT]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; congr 1; apply Subtype.ext; simp [u2, max_eq_left (show (0 : ℝ) ≤ 2 * (t : ℝ) - 1 by linarith)]
        · dsimp only; rw [← gridSeg_one N hN j hj]; congr 1; apply Subtype.ext
          simp [v2, min_eq_right (show (1 : ℝ) ≤ 2 * (t : ℝ) by linarith)]
    prop' := fun s t ht => by
      rcases ht with rfl | ht
      · apply Subtype.ext; dsimp [Path.trans, liftPath]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h0m : (2 * (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
        rw [path_extend_of_mem _ h0m]; dsimp [liftPath]; rw [ehB]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; congr 1; apply Subtype.ext; simp [u1, u2]
        · dsimp only; rw [← gridSeg_zero N hN j hj]; congr 1; apply Subtype.ext; simp [v1, v2]
      · rw [Set.mem_singleton_iff] at ht; subst ht
        apply Subtype.ext; dsimp [Path.trans, liftPath]
        rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
        have h1m : (2 * (1 : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
        rw [path_extend_of_mem _ h1m]; dsimp [liftPath]; rw [evR]
        refine congrArg F (Prod.ext ?_ ?_)
        · dsimp only; rw [← gridSeg_one N hN i hi]; congr 1; apply Subtype.ext; simp [u1, u2]; ring
        · dsimp only; congr 1; apply Subtype.ext; simp [v1, v2]; ring
  }⟩

private lemma exists_lebesgue_grid_1d (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {a b : X} (γ : Path a b) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ (k : ℕ) (hk : k < N),
      ∃ c : Bool, ∀ t : I, γ (gridSeg N hN k hk t) ∈ sideSet U V c := by
  have hcov : (Set.univ : Set I) ⊆ ⋃ c : Bool, γ ⁻¹' sideSet U V c := fun t _ => by
    have ht : γ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases ht with hu | hv
    · exact Set.mem_iUnion.mpr ⟨false, hu⟩
    · exact Set.mem_iUnion.mpr ⟨true, hv⟩
  have hopen : ∀ c : Bool, IsOpen (γ ⁻¹' sideSet U V c) := fun c => by
    cases c <;> [exact hU.preimage γ.continuous; exact hV.preimage γ.continuous]
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨N, hN, fun k hk => ?_⟩
  have hinv : 1 / (N : ℝ) < δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / δ) : ℝ) + 1 = (N : ℝ) := by simp [N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    have h3 : 2 / δ < (N : ℝ) := by linarith
    have h4 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h3
    linarith
  obtain ⟨c, hc⟩ := hleb (gridFrac N k hk.le) (Set.mem_univ _)
  refine ⟨c, fun t => hc ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have hsub : (gridSeg N hN k hk t : ℝ) - (gridFrac N k hk.le : ℝ) = (t : ℝ) / (N : ℝ) := by
    simp only [gridSeg, gridFrac]; ring
  rw [hsub, abs_of_nonneg (div_nonneg t.2.1 (Nat.cast_nonneg N))]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.2.2 (Nat.cast_nonneg N)) hinv

private lemma exists_lebesgue_grid_2d (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (F : C(I × I, X)) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N),
      ∃ c : Bool, ∀ u v : I, F (gridSeg N hN i hi u, gridSeg N hN j hj v) ∈ sideSet U V c := by
  have hcov : (Set.univ : Set (I × I)) ⊆ ⋃ c : Bool, F ⁻¹' sideSet U V c := fun p _ => by
    have hp : F p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hu | hv
    · exact Set.mem_iUnion.mpr ⟨false, hu⟩
    · exact Set.mem_iUnion.mpr ⟨true, hv⟩
  have hopen : ∀ c : Bool, IsOpen (F ⁻¹' sideSet U V c) := fun c => by
    cases c <;> [exact hU.preimage F.continuous; exact hV.preimage F.continuous]
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨N, hN, fun i hi j hj => ?_⟩
  have hinv : 1 / (N : ℝ) < δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / δ) : ℝ) + 1 = (N : ℝ) := by simp [N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    have h3 : 2 / δ < (N : ℝ) := by linarith
    have h4 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h3
    linarith
  obtain ⟨c, hc⟩ := hleb (gridFrac N i hi.le, gridFrac N j hj.le) (Set.mem_univ _)
  refine ⟨c, fun u v => hc ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Subtype.dist_eq, Real.dist_eq]
    have hsub : (gridSeg N hN i hi u : ℝ) - (gridFrac N i hi.le : ℝ) = (u : ℝ) / (N : ℝ) := by
      simp only [gridSeg, gridFrac]; ring
    rw [hsub, abs_of_nonneg (div_nonneg u.2.1 (Nat.cast_nonneg N))]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right u.2.2 (Nat.cast_nonneg N)) hinv
  · rw [Subtype.dist_eq, Real.dist_eq]
    have hsub : (gridSeg N hN j hj v : ℝ) - (gridFrac N j hj.le : ℝ) = (v : ℝ) / (N : ℝ) := by
      simp only [gridSeg, gridFrac]; ring
    rw [hsub, abs_of_nonneg (div_nonneg v.2.1 (Nat.cast_nonneg N))]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right v.2.2 (Nat.cast_nonneg N)) hinv

private noncomputable def loopSliceAux {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk)) :
    (l d : ℕ) → l + d ≤ N → List (Seg U V)
  | _, 0, _ => []
  | l, d + 1, h =>
    ⟨γ (gridFrac N l (by omega)), γ (gridFrac N (l + 1) (by omega)),
     col l (by omega), subPath γ N hN l (by omega), hcol l (by omega)⟩ ::
    loopSliceAux γ N hN col hcol (l + 1) d (by omega)

private lemma loopSliceAux_length {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l d : ℕ) (h : l + d ≤ N) : (loopSliceAux γ N hN col hcol l d h).length = d := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih => simp [loopSliceAux, ih (l + 1) (by omega)]

private lemma loopSliceAux_getElem {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l d : ℕ) (h : l + d ≤ N) (i : ℕ) (hi : i < (loopSliceAux γ N hN col hcol l d h).length) :
    have hk : l + i < N := by rw [loopSliceAux_length] at hi; omega
    (loopSliceAux γ N hN col hcol l d h)[i] =
      ⟨γ (gridFrac N (l + i) hk.le), γ (gridFrac N (l + i + 1) hk),
       col (l + i) hk, subPath γ N hN (l + i) hk, hcol (l + i) hk⟩ := by
  induction d generalizing l i with
  | zero => simp [loopSliceAux] at hi
  | succ d ih =>
    cases i with
    | zero => simp [loopSliceAux]
    | succ j =>
      simp only [loopSliceAux, List.getElem_cons_succ]
      have h1 := ih (l + 1) (by omega) j (by simpa [loopSliceAux_length] using hi)
      have hadd : l + 1 + j = l + (j + 1) := by omega
      have hcongr : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N), k₁ = k₂ →
          (⟨γ (gridFrac N k₁ hk₁.le), γ (gridFrac N (k₁ + 1) hk₁), col k₁ hk₁, subPath γ N hN k₁ hk₁, hcol k₁ hk₁⟩ : Seg U V) =
          ⟨γ (gridFrac N k₂ hk₂.le), γ (gridFrac N (k₂ + 1) hk₂), col k₂ hk₂, subPath γ N hN k₂ hk₂, hcol k₂ hk₂⟩ := by
        rintro k₁ k₂ hk₁ hk₂ rfl; rfl
      exact h1.trans (hcongr _ _ hadd)

private lemma loopSliceAux_add {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l d₁ d₂ : ℕ) (h : l + (d₁ + d₂) ≤ N) :
    loopSliceAux γ N hN col hcol l (d₁ + d₂) h =
      loopSliceAux γ N hN col hcol l d₁ (by omega) ++
      loopSliceAux γ N hN col hcol (l + d₁) d₂ (by omega) := by
  induction d₁ generalizing l with
  | zero => simp [loopSliceAux]
  | succ d₁ ih =>
    have hstep : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    have hrw : ∀ {m₁ m₂ : ℕ} (h1 : l + m₁ ≤ N) (h2 : l + m₂ ≤ N), m₁ = m₂ →
        loopSliceAux γ N hN col hcol l m₁ h1 = loopSliceAux γ N hN col hcol l m₂ h2 := by
      rintro m₁ m₂ h1 h2 rfl; rfl
    rw [hrw h (by omega) hstep]
    simp only [loopSliceAux, List.cons_append]
    congr 1
    rw [ih (l + 1) (by omega)]
    congr 1
    have hadd : l + 1 + d₁ = l + (d₁ + 1) := by omega
    have hrwL : ∀ {l₁ l₂ : ℕ} (h1 : l₁ + d₂ ≤ N) (h2 : l₂ + d₂ ≤ N), l₁ = l₂ →
        loopSliceAux γ N hN col hcol l₁ d₂ h1 = loopSliceAux γ N hN col hcol l₂ d₂ h2 := by
      rintro l₁ l₂ h1 h2 rfl; rfl
    exact hrwL (by omega) (by omega) hadd

private lemma validSegs_loopSliceAux {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l d : ℕ) (h : l + d ≤ N) :
    ValidSegs (γ (gridFrac N l (by omega))) (γ (gridFrac N (l + d) h))
      (loopSliceAux γ N hN col hcol l d h) := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    dsimp only [loopSliceAux, ValidSegs]
    refine ⟨rfl, ?_⟩
    have h1 := ih (l + 1) (by omega)
    have hadd : l + 1 + d = l + (d + 1) := by omega
    have hpt : γ (gridFrac N (l + 1 + d) (by omega)) = γ (gridFrac N (l + (d + 1)) h) := by
      congr 1; apply Subtype.ext; simp [gridFrac, hadd]
    exact hpt ▸ h1

private noncomputable def loopSlice {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ N) : List (Seg U V) :=
  loopSliceAux γ N hN col hcol l (r - l) (by omega)

private lemma loopSlice_self {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (k : ℕ) (hk : k ≤ N) : loopSlice γ N hN col hcol k k le_rfl hk = [] := by
  unfold loopSlice
  have h0 : k - k = 0 := Nat.sub_self k
  have hrw : ∀ {m : ℕ} (hm : k + m ≤ N), m = 0 → loopSliceAux γ N hN col hcol k m hm = [] := by
    rintro m hm rfl; rfl
  exact hrw _ h0

private lemma validSegs_loopSlice {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ N) :
    ValidSegs (γ (gridFrac N l (hlr.trans hr))) (γ (gridFrac N r hr))
      (loopSlice γ N hN col hcol l r hlr hr) := by
  have h1 := validSegs_loopSliceAux γ N hN col hcol l (r - l) (by omega)
  have hadd : l + (r - l) = r := by omega
  have hpt : γ (gridFrac N (l + (r - l)) (by omega)) = γ (gridFrac N r hr) := by
    congr 1; apply Subtype.ext; simp [gridFrac, hadd]
  exact hpt ▸ h1

private lemma loopSlice_split {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (l m r : ℕ) (hlm : l ≤ m) (hmr : m ≤ r) (hr : r ≤ N) :
    loopSlice γ N hN col hcol l r (hlm.trans hmr) hr =
      loopSlice γ N hN col hcol l m hlm (hmr.trans hr) ++
      loopSlice γ N hN col hcol m r hmr hr := by
  unfold loopSlice
  have hsum : r - l = (m - l) + (r - m) := by omega
  have hlm' : l + (m - l) = m := by omega
  have hrw : ∀ {d₁ d₂ : ℕ} (h1 : l + d₁ ≤ N) (h2 : l + d₂ ≤ N), d₁ = d₂ →
      loopSliceAux γ N hN col hcol l d₁ h1 = loopSliceAux γ N hN col hcol l d₂ h2 := by
    rintro d₁ d₂ h1 h2 rfl; rfl
  rw [hrw _ (by omega) hsum, loopSliceAux_add]
  congr 1
  have hrwL : ∀ {l₁ l₂ : ℕ} (h1 : l₁ + (r - m) ≤ N) (h2 : l₂ + (r - m) ≤ N), l₁ = l₂ →
      loopSliceAux γ N hN col hcol l₁ (r - m) h1 = loopSliceAux γ N hN col hcol l₂ (r - m) h2 := by
    rintro l₁ l₂ h1 h2 rfl; rfl
  exact hrwL _ _ hlm'

private lemma loopSlice_single {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (k : ℕ) (hk : k < N) :
    loopSlice γ N hN col hcol k (k + 1) (Nat.le_succ k) hk =
      [⟨γ (gridFrac N k hk.le), γ (gridFrac N (k + 1) hk), col k hk, subPath γ N hN k hk, hcol k hk⟩] := by
  unfold loopSlice
  have h1 : k + 1 - k = 1 := by omega
  have hrw : ∀ {m : ℕ} (hm : k + m ≤ N), m = 1 →
      loopSliceAux γ N hN col hcol k m hm =
        [⟨γ (gridFrac N k hk.le), γ (gridFrac N (k + 1) hk), col k hk, subPath γ N hN k hk, hcol k hk⟩] := by
    rintro m hm rfl; rfl
  exact hrw _ h1

private lemma loopSlice_getElem {a b : X} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (col : ∀ k, k < N → Bool)
    (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk))
    (i : ℕ) (hi : i < (loopSlice γ N hN col hcol 0 N (Nat.zero_le N) le_rfl).length) :
    have hk : i < N := by rw [loopSlice, loopSliceAux_length] at hi; omega
    (loopSlice γ N hN col hcol 0 N (Nat.zero_le N) le_rfl)[i] =
      ⟨γ (gridFrac N i hk.le), γ (gridFrac N (i + 1) hk),
       col i hk, subPath γ N hN i hk, hcol i hk⟩ := by
  intro hk
  have hg := loopSliceAux_getElem γ N hN col hcol 0 (N - 0) (by omega) i hi
  have hcongr : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N), k₁ = k₂ →
      (⟨γ (gridFrac N k₁ hk₁.le), γ (gridFrac N (k₁ + 1) hk₁), col k₁ hk₁, subPath γ N hN k₁ hk₁, hcol k₁ hk₁⟩ : Seg U V) =
      ⟨γ (gridFrac N k₂ hk₂.le), γ (gridFrac N (k₂ + 1) hk₂), col k₂ hk₂, subPath γ N hN k₂ hk₂, hcol k₂ hk₂⟩ := by
    rintro k₁ k₂ hk₁ hk₂ rfl; rfl
  exact hg.trans (hcongr _ _ (Nat.zero_add i))

private lemma evalSegs_recolor_loopSlice
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩))
    (γ : Path x₀ x₀) (N : ℕ) (hN : 0 < N)
    (col₁ col₂ : ∀ k, k < N → Bool)
    (hcol₁ : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col₁ k hk))
    (hcol₂ : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col₂ k hk)) :
    have h0 : γ (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by rw [gridFrac_zero, γ.source]; exact hxUV
    have h1 : γ (gridFrac N N le_rfl) ∈ U ∩ V := by rw [gridFrac_self N hN, γ.target]; exact hxUV
    evalSegs hxUV hconn α β h0 h1 (loopSlice γ N hN col₁ hcol₁ 0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice γ N hN col₁ hcol₁ 0 N (Nat.zero_le N) le_rfl) =
    evalSegs hxUV hconn α β h0 h1 (loopSlice γ N hN col₂ hcol₂ 0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice γ N hN col₂ hcol₂ 0 N (Nat.zero_le N) le_rfl) := by
  intro h0 h1
  have step : ∀ (m : ℕ) (hm : m ≤ N),
      evalSegs hxUV hconn α β h0 h1
        (loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm ++ loopSlice γ N hN col₁ hcol₁ m N hm le_rfl)
        (validSegs_append (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm)
          (validSegs_loopSlice γ N hN col₁ hcol₁ m N hm le_rfl)) =
      evalSegs hxUV hconn α β h0 h1 (loopSlice γ N hN col₁ hcol₁ 0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice γ N hN col₁ hcol₁ 0 N (Nat.zero_le N) le_rfl) := by
    intro m hm
    induction m with
    | zero =>
      apply evalSegs_congr hxUV hconn α β h0 h1
      rw [loopSlice_self, List.nil_append]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have hL : loopSlice γ N hN col₂ hcol₂ 0 (m + 1) (Nat.zero_le _) hm ++
          loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl =
          loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le ++
            (⟨γ (gridFrac N m hm_le), γ (gridFrac N (m + 1) hm), col₂ m hm, subPath γ N hN m hm, hcol₂ m hm⟩ ::
              loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl) := by
        rw [loopSlice_split γ N hN col₂ hcol₂ 0 m (m + 1) (Nat.zero_le m) (Nat.le_succ m) hm,
            loopSlice_single, List.append_assoc, List.singleton_append]
      have hR : loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le ++
          (⟨γ (gridFrac N m hm_le), γ (gridFrac N (m + 1) hm), col₁ m hm, subPath γ N hN m hm, hcol₁ m hm⟩ ::
            loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl) =
          loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le ++
            loopSlice γ N hN col₁ hcol₁ m N hm_le le_rfl := by
        rw [loopSlice_split γ N hN col₁ hcol₁ m (m + 1) N (Nat.le_succ m) hm le_rfl,
            loopSlice_single, List.singleton_append]
      rw [evalSegs_congr hxUV hconn α β h0 h1 hL _
            (validSegs_append (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
              ⟨rfl, validSegs_loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl⟩)]
      have hmid :
          evalSegs hxUV hconn α β h0 h1
            (loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le ++
              (⟨γ (gridFrac N m hm_le), γ (gridFrac N (m + 1) hm), col₂ m hm, subPath γ N hN m hm, hcol₂ m hm⟩ ::
                loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl))
            (validSegs_append (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
              ⟨rfl, validSegs_loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl⟩) =
          evalSegs hxUV hconn α β h0 h1
            (loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le ++
              (⟨γ (gridFrac N m hm_le), γ (gridFrac N (m + 1) hm), col₁ m hm, subPath γ N hN m hm, hcol₁ m hm⟩ ::
                loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl))
            (validSegs_append (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
              ⟨rfl, validSegs_loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl⟩) := by
        by_cases hcb : col₂ m hm = col₁ m hm
        · apply evalSegs_congr hxUV hconn α β h0 h1
          congr 2
          exact seg_ext_eq _ _ _ _ rfl rfl hcb (fun _ => rfl)
        · exact evalSegs_recolor hxUV hconn α β hagree h0 h1
            (loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
            (loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl)
            (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
            (validSegs_loopSlice γ N hN col₁ hcol₁ (m + 1) N hm le_rfl)
            (col₂ m hm) (col₁ m hm) (subPath γ N hN m hm)
            (fun t => mem_inter_of_ne_bool hcb (hcol₁ m hm t) (hcol₂ m hm t))
            (hcol₂ m hm) (hcol₁ m hm)
      rw [hmid, evalSegs_congr hxUV hconn α β h0 h1 hR _
            (validSegs_append (validSegs_loopSlice γ N hN col₂ hcol₂ 0 m (Nat.zero_le m) hm_le)
              (validSegs_loopSlice γ N hN col₁ hcol₁ m N hm_le le_rfl))]
      exact ih hm_le
  have hNstep := step N le_rfl
  rw [← hNstep]
  apply evalSegs_congr hxUV hconn α β h0 h1
  rw [loopSlice_self, List.append_nil]

private lemma evalSegs_split_const
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    {y z : X} (hy : y ∈ U ∩ V) (hz : z ∈ U ∩ V)
    {a b : X} (γ : Path a b) (D : ℕ) (hD : 0 < D) (c : Bool)
    (col : ∀ k, k < D → Bool)
    (hcol : ∀ k (hk : k < D) t, subPath γ D hD k hk t ∈ sideSet U V (col k hk))
    (l r : ℕ) (hlr : l < r) (hr : r ≤ D)
    (hcol_c : ∀ k (hk : k < D), l ≤ k → k < r → col k hk = c)
    (hS : ∀ u : I, (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ u → (u : ℝ) ≤ gridFrac D r hr →
      γ u ∈ sideSet U V c)
    (pre suf : List (Seg U V))
    (hpre : ValidSegs y (γ (gridFrac D l (hlr.le.trans hr))) pre)
    (hsuf : ValidSegs (γ (gridFrac D r hr)) z suf) :
    have hseg : ∀ t, segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D r hr) t ∈ sideSet U V c :=
      fun t => hS _ (by nlinarith [t.2.1, t.2.2, show (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ gridFrac D r hr from
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr.le) (Nat.cast_nonneg D)])
        (by nlinarith [t.2.1, t.2.2, show (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ gridFrac D r hr from
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr.le) (Nat.cast_nonneg D)])
    evalSegs hxUV hconn α β hy hz
      (pre ++ (⟨_, _, c, segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D r hr), hseg⟩ :: suf))
      (validSegs_append hpre ⟨rfl, hsuf⟩) =
    evalSegs hxUV hconn α β hy hz
      (pre ++ (loopSlice γ D hD col hcol l r hlr.le hr ++ suf))
      (validSegs_append hpre (validSegs_append (validSegs_loopSlice γ D hD col hcol l r hlr.le hr) hsuf)) := by
  intro hseg
  obtain ⟨d, hd⟩ : ∃ d, r = l + d + 1 := ⟨r - l - 1, by omega⟩
  induction d generalizing l pre with
  | zero =>
    subst hd
    have hlt1 : l < D := by omega
    have hc_l : col l hlt1 = c := hcol_c l hlt1 le_rfl hlr
    have hsingle : loopSlice γ D hD col hcol l (l + 0 + 1) hlr.le hr ++ suf =
        ⟨γ (gridFrac D l (hlr.le.trans hr)), γ (gridFrac D (l + 0 + 1) hr), c,
         subPath γ D hD l hlt1, hc_l ▸ hcol l hlt1⟩ :: suf := by
      have hs := loopSlice_single γ D hD col hcol l hlt1
      have heq : l + 0 + 1 = l + 1 := by omega
      rw [show loopSlice γ D hD col hcol l (l + 0 + 1) hlr.le hr =
          loopSlice γ D hD col hcol l (l + 1) (Nat.le_succ l) hlt1 by cases heq; rfl, hs,
          List.singleton_append]
      congr 1
      have hsr : gridFrac D (l + 1) hlt1 = gridFrac D (l + 0 + 1) hr := by cases heq; rfl
      cases heq
      cases hc_l; rfl
    rw [evalSegs_congr hxUV hconn α β hy hz (congrArg (pre ++ ·) hsingle) _
      (validSegs_append hpre ⟨rfl, hsuf⟩)]
    refine evalSegs_replace_one hxUV hconn α β hy hz pre suf hpre hsuf _ _ hseg _ ?_
    have hpeq : segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 0 + 1) hr) =
        subPath γ D hD l hlt1 := segPath_eq_subPath γ D hD l hlt1
    rw [show liftPath (segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 0 + 1) hr)) hseg =
        liftPath (subPath γ D hD l hlt1) (hc_l ▸ hcol l hlt1) by
      ext t; exact congrArg (fun p : Path _ _ => p t) hpeq]
  | succ d ih =>
    have hlt1 : l + 1 < r := by omega
    have hl1D : l + 1 ≤ D := by omega
    have hlD : l < D := by omega
    have hc_l : col l hlD = c := hcol_c l hlD le_rfl hlr
    have hsplit := segPath_split_homotopic γ
      (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 1) hl1D) (gridFrac D r hr)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg D))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt1.le) (Nat.cast_nonneg D))
      hS
    rw [evalSegs_replace_one_with_two hxUV hconn α β hy hz pre suf hpre hsuf _ _ _ hseg _ _ hsplit]
    have hpeq : segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 1) hl1D) =
        subPath γ D hD l hlD := segPath_eq_subPath γ D hD l hlD
    have hseg1 : ∀ t, segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 1) hl1D) t ∈ sideSet U V c :=
      fun t => hS _ (by nlinarith [t.2.1, t.2.2, show (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ gridFrac D (l + 1) hl1D from
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg D)])
        (by nlinarith [t.2.1, t.2.2,
          show (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ gridFrac D (l + 1) hl1D from
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg D),
          show (gridFrac D (l + 1) hl1D : ℝ) ≤ gridFrac D r hr from
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt1.le) (Nat.cast_nonneg D)])
    have hseg2 : ∀ t, segPath γ (gridFrac D (l + 1) hl1D) (gridFrac D r hr) t ∈ sideSet U V c :=
      fun t => hS _ (by nlinarith [t.2.1, t.2.2,
          show (gridFrac D l (hlr.le.trans hr) : ℝ) ≤ gridFrac D (l + 1) hl1D from
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg D),
          show (gridFrac D (l + 1) hl1D : ℝ) ≤ gridFrac D r hr from
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt1.le) (Nat.cast_nonneg D)])
        (by nlinarith [t.2.1, t.2.2,
          show (gridFrac D (l + 1) hl1D : ℝ) ≤ gridFrac D r hr from
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt1.le) (Nat.cast_nonneg D)])
    have hrep1 := evalSegs_replace_one hxUV hconn α β hy hz pre
      (⟨_, _, c, segPath γ (gridFrac D (l + 1) hl1D) (gridFrac D r hr), hseg2⟩ :: suf)
      hpre ⟨rfl, hsuf⟩ _ _ hseg1 (hc_l ▸ hcol l hlD) (by
        rw [show liftPath (segPath γ (gridFrac D l (hlr.le.trans hr)) (gridFrac D (l + 1) hl1D)) hseg1 =
            liftPath (subPath γ D hD l hlD) (hc_l ▸ hcol l hlD) by
          ext t; exact congrArg (fun p : Path _ _ => p t) hpeq])
    rw [hrep1]
    let pre' := pre ++ loopSlice γ D hD col hcol l (l + 1) (Nat.le_succ l) hlD
    have hpre' : ValidSegs y (γ (gridFrac D (l + 1) hl1D)) pre' :=
      validSegs_append hpre (validSegs_loopSlice γ D hD col hcol l (l + 1) (Nat.le_succ l) hlD)
    have hpre'_eq : pre ++ (⟨_, _, c, subPath γ D hD l hlD, hc_l ▸ hcol l hlD⟩ ::
        ⟨_, _, c, segPath γ (gridFrac D (l + 1) hl1D) (gridFrac D r hr), hseg2⟩ :: suf) =
        pre' ++ (⟨_, _, c, segPath γ (gridFrac D (l + 1) hl1D) (gridFrac D r hr), hseg2⟩ :: suf) := by
      dsimp [pre']; rw [loopSlice_single, List.append_assoc, List.singleton_append]
      congr 2; cases hc_l; rfl
    rw [evalSegs_congr hxUV hconn α β hy hz hpre'_eq _ (validSegs_append hpre' ⟨rfl, hsuf⟩)]
    have hS' : ∀ u : I, (gridFrac D (l + 1) hl1D : ℝ) ≤ u → (u : ℝ) ≤ gridFrac D r hr →
        γ u ∈ sideSet U V c := fun u h1 h2 =>
      hS u (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg D)) h1) h2
    rw [ih (l + 1) hlt1 (fun k hk h1 h2 => hcol_c k hk (by omega) h2) hS' pre' hpre' (by omega)]
    apply evalSegs_congr hxUV hconn α β hy hz
    dsimp [pre']
    rw [List.append_assoc, ← List.append_assoc (loopSlice γ D hD col hcol l (l + 1) _ _),
        ← loopSlice_split γ D hD col hcol l (l + 1) r (Nat.le_succ l) hlt1.le hr]

private lemma evalLoop_refine
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩))
    (γ : Path x₀ x₀) (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (colN : ∀ k, k < N → Bool)
    (hcolN : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (colN k hk))
    (colNM : ∀ k, k < N * M → Bool)
    (hcolNM : ∀ k (hk : k < N * M) t, subPath γ (N * M) (Nat.mul_pos hN hM) k hk t ∈ sideSet U V (colNM k hk)) :
    have h0N : γ (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by rw [gridFrac_zero, γ.source]; exact hxUV
    have h1N : γ (gridFrac N N le_rfl) ∈ U ∩ V := by rw [gridFrac_self N hN, γ.target]; exact hxUV
    have h0NM : γ (gridFrac (N * M) 0 (Nat.zero_le _)) ∈ U ∩ V := by rw [gridFrac_zero, γ.source]; exact hxUV
    have h1NM : γ (gridFrac (N * M) (N * M) le_rfl) ∈ U ∩ V := by
      rw [gridFrac_self (N * M) (Nat.mul_pos hN hM), γ.target]; exact hxUV
    evalSegs hxUV hconn α β h0N h1N (loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl) =
    evalSegs hxUV hconn α β h0NM h1NM (loopSlice γ (N * M) (Nat.mul_pos hN hM) colNM hcolNM 0 (N * M) (Nat.zero_le _) le_rfl)
      (validSegs_loopSlice γ (N * M) (Nat.mul_pos hN hM) colNM hcolNM 0 (N * M) (Nat.zero_le _) le_rfl) := by
  intro h0N h1N h0NM h1NM
  let D := N * M
  have hD : 0 < D := Nat.mul_pos hN hM
  let colFine : ∀ j, j < D → Bool := fun j hj => colN (j / M) ((Nat.div_lt_iff_lt_mul hM).mpr hj)
  have hcolFine : ∀ j (hj : j < D) t, subPath γ D hD j hj t ∈ sideSet U V (colFine j hj) := by
    intro j hj t
    let k := j / M; have hk : k < N := (Nat.div_lt_iff_lt_mul hM).mpr hj
    let r := j % M; have hr : r < M := Nat.mod_lt j hM
    have hj_eq : j = k * M + r := by have hdm := Nat.div_add_mod j M; dsimp [k, r]; linarith
    let t' : I := ⟨((r : ℝ) + t) / M, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg M),
      div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ M := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg M)⟩
    have hseg : gridSeg D hD j hj t = gridSeg N hN k hk t' := by
      apply Subtype.ext; simp only [gridSeg, t', D, hj_eq, Nat.cast_add, Nat.cast_mul]
      have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hM', hN']; ring
    change γ (gridSeg D hD j hj t) ∈ sideSet U V (colN k hk)
    rw [hseg]; exact hcolN k hk t'
  rw [evalSegs_recolor_loopSlice hxUV hconn α β hagree γ D hD colNM colFine hcolNM hcolFine]
  have hstep : ∀ (k : ℕ) (hk : k ≤ N),
      evalSegs hxUV hconn α β h0NM h1NM
        (loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk) ++
         loopSlice γ N hN colN hcolN k N hk le_rfl)
        (validSegs_append (validSegs_loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk))
          (by rw [gridFrac_mul N M hM k hk, gridFrac_mul N M hM N le_rfl]; exact validSegs_loopSlice γ N hN colN hcolN k N hk le_rfl)) =
      evalSegs hxUV hconn α β h0N h1N (loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl) := by
    intro k hk
    induction k with
    | zero =>
      have h0eq : γ (gridFrac D 0 (Nat.zero_le D)) = γ (gridFrac N 0 (Nat.zero_le N)) := by
        rw [gridFrac_zero, gridFrac_zero]
      have h1eq : γ (gridFrac D D le_rfl) = γ (gridFrac N N le_rfl) := by
        rw [gridFrac_self D hD, gridFrac_self N hN]
      have hlist : loopSlice γ D hD colFine hcolFine 0 (0 * M) (Nat.zero_le _) (Nat.mul_le_mul_right M (Nat.zero_le N)) ++
          loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl =
          loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl := by
        have h00 : loopSlice γ D hD colFine hcolFine 0 (0 * M) (Nat.zero_le _) (Nat.mul_le_mul_right M (Nat.zero_le N)) = [] := by
          simpa only [Nat.zero_mul] using loopSlice_self γ D hD colFine hcolFine 0 (Nat.zero_le D)
        rw [h00, List.nil_append]
      have heq_end : ∀ {y₁ y₂ z₁ z₂ : X} (hy : y₁ = y₂) (hz : z₁ = z₂)
          (h1 : y₁ ∈ U ∩ V) (h2 : z₁ ∈ U ∩ V) (h1' : y₂ ∈ U ∩ V) (h2' : z₂ ∈ U ∩ V)
          (l : List (Seg U V)) (hv1 : ValidSegs y₁ z₁ l) (hv2 : ValidSegs y₂ z₂ l),
          evalSegs hxUV hconn α β h1 h2 l hv1 = evalSegs hxUV hconn α β h1' h2' l hv2 := by
        intro y₁ y₂ z₁ z₂ hy hz h1 h2 h1' h2' l hv1 hv2
        subst hy; subst hz; rfl
      rw [evalSegs_congr hxUV hconn α β h0NM h1NM hlist _ (by rw [h0eq, h1eq]; exact validSegs_loopSlice γ N hN colN hcolN 0 N (Nat.zero_le N) le_rfl)]
      exact heq_end h0eq h1eq h0NM h1NM h0N h1N _ _ _
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hkm_lt : k * M < (k + 1) * M := by nlinarith
      have hS_k : ∀ u : I, (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le) : ℝ) ≤ u →
          (u : ℝ) ≤ gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk) →
          γ u ∈ sideSet U V (colN k hk) := by
        intro u h1 h2
        rw [gridFrac_mul N M hM k hk_le] at h1
        rw [gridFrac_mul N M hM (k + 1) hk] at h2
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        let t : I := ⟨(u : ℝ) * N - k,
          by have := (div_le_iff₀ hNpos).mp h1; linarith,
          by have := (le_div_iff₀ hNpos).mp h2; push_cast at this; linarith⟩
        have hu : u = gridSeg N hN k hk t := by
          apply Subtype.ext; dsimp [gridSeg, t]; field_simp [hNpos.ne']; ring
        rw [hu]; exact hcolN k hk t
      have hcol_c : ∀ j (hj : j < D), k * M ≤ j → j < (k + 1) * M → colFine j hj = colN k hk := by
        intro j hj h1 h2
        have hdiv : j / M = k := Nat.div_eq_of_lt_le h1 h2
        simp only [colFine, hdiv]
      have hpre := validSegs_loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk_le)
      have hsuf : ValidSegs (γ (gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk))) (γ (gridFrac D D le_rfl))
          (loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl) := by
        rw [gridFrac_mul N M hM (k + 1) hk, gridFrac_mul N M hM N le_rfl]
        exact validSegs_loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl
      have hsplit := evalSegs_split_const hxUV hconn α β h0NM h1NM γ D hD (colN k hk) colFine hcolFine
        (k * M) ((k + 1) * M) hkm_lt (Nat.mul_le_mul_right M hk) hcol_c hS_k
        (loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk_le))
        (loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl) hpre hsuf
      have hlistL : loopSlice γ D hD colFine hcolFine 0 ((k + 1) * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk) ++
          loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl =
          loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk_le) ++
            (loopSlice γ D hD colFine hcolFine (k * M) ((k + 1) * M) hkm_lt.le (Nat.mul_le_mul_right M hk) ++
             loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl) := by
        rw [← List.append_assoc, ← loopSlice_split γ D hD colFine hcolFine 0 (k * M) ((k + 1) * M)
              (Nat.zero_le _) hkm_lt.le (Nat.mul_le_mul_right M hk)]
      have hle_gf : (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le) : ℝ) ≤
          gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hkm_lt.le) (Nat.cast_nonneg D)
      have hseg_mem : ∀ t, segPath γ (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le))
            (gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk)) t ∈ sideSet U V (colN k hk) :=
        fun t => hS_k _ (by dsimp [segPath]; nlinarith [t.2.1, t.2.2, hle_gf])
          (by dsimp [segPath]; nlinarith [t.2.1, t.2.2, hle_gf])
      have hseg_eq : (⟨γ (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le)),
          γ (gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk)),
          colN k hk,
          segPath γ (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le))
            (gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk)), hseg_mem⟩ : Seg U V) =
          ⟨γ (gridFrac N k hk_le), γ (gridFrac N (k + 1) hk),
          colN k hk, subPath γ N hN k hk, hcolN k hk⟩ := by
        have hg1 := gridFrac_mul N M hM k hk_le
        have hg2 := gridFrac_mul N M hM (k + 1) hk
        have hpeq := segPath_eq_subPath γ N hN k hk
        revert hseg_mem hpeq
        rw [hg1, hg2]
        intro hseg_mem hpeq
        congr 1
      have hlistR : loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk_le) ++
          (⟨_, _, colN k hk, segPath γ (gridFrac D (k * M) (Nat.mul_le_mul_right M hk_le))
            (gridFrac D ((k + 1) * M) (Nat.mul_le_mul_right M hk)), hseg_mem⟩ ::
            loopSlice γ N hN colN hcolN (k + 1) N hk le_rfl) =
          loopSlice γ D hD colFine hcolFine 0 (k * M) (Nat.zero_le _) (Nat.mul_le_mul_right M hk_le) ++
            loopSlice γ N hN colN hcolN k N hk_le le_rfl := by
        rw [hseg_eq, loopSlice_split γ N hN colN hcolN k (k + 1) N (Nat.le_succ k) hk le_rfl,
            loopSlice_single, List.singleton_append]
      rw [evalSegs_congr hxUV hconn α β h0NM h1NM hlistL _
            (validSegs_append hpre (validSegs_append
              (validSegs_loopSlice γ D hD colFine hcolFine (k * M) ((k + 1) * M) hkm_lt.le (Nat.mul_le_mul_right M hk)) hsuf)),
          ← hsplit,
          evalSegs_congr hxUV hconn α β h0NM h1NM hlistR _ (validSegs_append hpre (by rw [gridFrac_mul N M hM k hk_le, gridFrac_mul N M hM N le_rfl]; exact validSegs_loopSlice γ N hN colN hcolN k N hk_le le_rfl))]
      exact ih hk_le
  have hfinal := hstep N le_rfl
  rw [← hfinal]
  apply evalSegs_congr hxUV hconn α β h0NM h1NM
  rw [loopSlice_self, List.append_nil]

private lemma evalGrid_bottom_eq_top
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩))
    {γ₀ γ₁ : Path x₀ x₀} (H : Path.Homotopy γ₀ γ₁)
    (N : ℕ) (hN : 0 < N)
    (sqCol : ∀ i, i < N → ∀ j, j < N → Bool)
    (hsq : ∀ i (hi : i < N) j (hj : j < N) (u v : I),
      H (gridSeg N hN j hj v, gridSeg N hN i hi u) ∈ sideSet U V (sqCol i hi j hj)) :
    have h00 : γ₀ (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by rw [gridFrac_zero, γ₀.source]; exact hxUV
    have h10 : γ₀ (gridFrac N N le_rfl) ∈ U ∩ V := by rw [gridFrac_self N hN, γ₀.target]; exact hxUV
    have h01 : γ₁ (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by rw [gridFrac_zero, γ₁.source]; exact hxUV
    have h11 : γ₁ (gridFrac N N le_rfl) ∈ U ∩ V := by rw [gridFrac_self N hN, γ₁.target]; exact hxUV
    evalSegs hxUV hconn α β h00 h10
      (loopSlice γ₀ N hN (fun i hi => sqCol i hi 0 hN)
        (fun i hi t => by have := hsq i hi 0 hN t 0; rw [gridSeg_zero, gridFrac_zero, H.apply_zero] at this; exact this)
        0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice _ _ _ _ _ _ _ _ _) =
    evalSegs hxUV hconn α β h01 h11
      (loopSlice γ₁ N hN (fun i hi => sqCol i hi (N - 1) (Nat.sub_lt hN Nat.one_pos))
        (fun i hi t => by
          have h1 : gridSeg N hN (N - 1) (Nat.sub_lt hN Nat.one_pos) 1 = 1 := by
            apply Subtype.ext; dsimp [gridSeg]
            have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
            rw [hsub, div_self hN']
          have := hsq i hi (N - 1) (Nat.sub_lt hN Nat.one_pos) t 1
          rw [h1, H.apply_one] at this; exact this)
        0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
  intro h00 h10 h01 h11
  let F : C(I × I, X) := ⟨fun p => H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let rowPath (j : ℕ) (hj : j ≤ N) : Path x₀ x₀ :=
    { toFun := fun t => H (gridFrac N j hj, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (H.prop' (gridFrac N j hj) 0 (Or.inl rfl)).trans γ₀.source
      target' := (H.prop' (gridFrac N j hj) 1 (Or.inr rfl)).trans γ₀.target }
  let vEdge (m : ℕ) (hm : m ≤ N) (j : ℕ) (hj : j < N) :
      Path (rowPath j hj.le (gridFrac N m hm)) (rowPath (j + 1) hj (gridFrac N m hm)) :=
    { toFun := fun t => H (gridSeg N hN j hj t, gridFrac N m hm)
      continuous_toFun := H.continuous.comp ((gridSeg_continuous N hN j hj).prodMk continuous_const)
      source' := by dsimp [rowPath]; rw [gridSeg_zero]
      target' := by dsimp [rowPath]; rw [gridSeg_one] }
  have hconst_val : ∀ {a b : X} (ha : a = x₀) (hb : b = x₀) (p : Path a b) (bV : Bool)
      (hp : ∀ t, p t ∈ sideSet U V bV) (hpa : a ∈ U ∩ V) (hpb : b ∈ U ∩ V),
      (∀ t, p t = x₀) → pieceVal hxUV hconn α β bV p hpa hpb hp = 1 := by
    intro a b ha hb p bV hp hpa hpb hall
    subst ha; subst hb
    have heq : p = Path.refl _ := by ext t; exact hall t
    subst heq; exact pieceVal_refl hxUV hconn α β bV hpa hp
  have hrow_step : ∀ (j : ℕ) (hj : j < N),
      have h0j : rowPath j hj.le (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by
        rw [gridFrac_zero, (rowPath j hj.le).source]; exact hxUV
      have h1j : rowPath j hj.le (gridFrac N N le_rfl) ∈ U ∩ V := by
        rw [gridFrac_self N hN, (rowPath j hj.le).target]; exact hxUV
      have h0j1 : rowPath (j + 1) hj (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by
        rw [gridFrac_zero, (rowPath (j + 1) hj).source]; exact hxUV
      have h1j1 : rowPath (j + 1) hj (gridFrac N N le_rfl) ∈ U ∩ V := by
        rw [gridFrac_self N hN, (rowPath (j + 1) hj).target]; exact hxUV
      evalSegs hxUV hconn α β h0j h1j
        (loopSlice (rowPath j hj.le) N hN (fun i hi => sqCol i hi j hj)
          (fun i hi t => by have := hsq i hi j hj t 0; rw [gridSeg_zero] at this; exact this)
          0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice _ _ _ _ _ _ _ _ _) =
      evalSegs hxUV hconn α β h0j1 h1j1
        (loopSlice (rowPath (j + 1) hj) N hN (fun i hi => sqCol i hi j hj)
          (fun i hi t => by have := hsq i hi j hj t 1; rw [gridSeg_one] at this; exact this)
          0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
    intro j hj h0j h1j h0j1 h1j1
    let cB : ∀ i, i < N → Bool := fun i hi => sqCol i hi j hj
    have hcB : ∀ i (hi : i < N) t, subPath (rowPath j hj.le) N hN i hi t ∈ sideSet U V (cB i hi) :=
      fun i hi t => by have := hsq i hi j hj t 0; rw [gridSeg_zero] at this; exact this
    have hcT : ∀ i (hi : i < N) t, subPath (rowPath (j + 1) hj) N hN i hi t ∈ sideSet U V (cB i hi) :=
      fun i hi t => by have := hsq i hi j hj t 1; rw [gridSeg_one] at this; exact this
    have hstair : ∀ (m : ℕ) (hm : m ≤ N) (bV : Bool) (hbV : ∀ t, vEdge m hm j hj t ∈ sideSet U V bV),
        evalSegs hxUV hconn α β h0j h1j1
          (loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm ++
            (⟨_, _, bV, vEdge m hm j hj, hbV⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT m N hm le_rfl))
          (validSegs_append (validSegs_loopSlice _ _ _ _ _ _ _ _ _) ⟨rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩) =
        evalSegs hxUV hconn α β h0j1 h1j1
          (loopSlice (rowPath (j + 1) hj) N hN cB hcT 0 N (Nat.zero_le N) le_rfl)
          (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
      intro m
      induction m with
      | zero =>
        intro hm bV hbV
        let sv0 : Seg U V := ⟨_, _, bV, vEdge 0 hm j hj, hbV⟩
        have hlist : loopSlice (rowPath j hj.le) N hN cB hcB 0 0 (Nat.zero_le 0) hm ++
            (sv0 :: loopSlice (rowPath (j + 1) hj) N hN cB hcT 0 N hm le_rfl) =
            [sv0] ++ loopSlice (rowPath (j + 1) hj) N hN cB hcT 0 N (Nat.zero_le N) le_rfl := by
          rw [loopSlice_self, List.nil_append, List.singleton_append]
        rw [evalSegs_congr hxUV hconn α β h0j h1j1 hlist _
              (validSegs_append (validSegs_single sv0) (validSegs_loopSlice _ _ _ _ _ _ _ _ _)),
            evalSegs_append hxUV hconn α β h0j h0j1 h1j1 [sv0] _
              (validSegs_single sv0) (validSegs_loopSlice _ _ _ _ _ _ _ _ _)]
        have h1 : evalSegs hxUV hconn α β h0j h0j1 [sv0] (validSegs_single sv0) = 1 := by
          dsimp [evalSegs, evalRunS, sv0]
          exact hconst_val (by rw [gridFrac_zero, (rowPath j hj.le).source])
            (by rw [gridFrac_zero, (rowPath (j + 1) hj).source])
            (vEdge 0 hm j hj) bV hbV h0j h0j1
            (fun t => by dsimp [vEdge]; rw [gridFrac_zero]; exact (H.prop' _ 0 (Or.inl rfl)).trans γ₀.source)
        rw [h1, mul_one]
      | succ m ihm =>
        intro hm bV hbV
        have hm_le : m ≤ N := Nat.le_of_succ_le hm
        let b := sqCol m hm j hj
        have hvL : ∀ t, vEdge m hm_le j hj t ∈ sideSet U V b := fun t => by
          have := hsq m hm j hj 0 t; rw [gridSeg_zero] at this; exact this
        have hvR : ∀ t, vEdge (m + 1) hm j hj t ∈ sideSet U V b := fun t => by
          have := hsq m hm j hj 1 t; rw [gridSeg_one] at this; exact this
        let shB : Seg U V := ⟨_, _, b, subPath (rowPath j hj.le) N hN m hm, hcB m hm⟩
        have hL : loopSlice (rowPath j hj.le) N hN cB hcB 0 (m + 1) (Nat.zero_le _) hm ++
            (⟨_, _, bV, vEdge (m + 1) hm j hj, hbV⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) =
            (loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++ [shB]) ++
            (⟨_, _, bV, vEdge (m + 1) hm j hj, hbV⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) := by
          rw [loopSlice_split (rowPath j hj.le) N hN cB hcB 0 m (m + 1) (Nat.zero_le m) (Nat.le_succ m) hm,
              loopSlice_single]
        have hvPre : ValidSegs (rowPath j hj.le (gridFrac N 0 (Nat.zero_le N)))
            (rowPath j hj.le (gridFrac N (m + 1) hm))
            (loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++ [shB]) :=
          validSegs_append (validSegs_loopSlice _ _ _ _ _ _ _ _ _) (validSegs_single shB)
        have hre : evalSegs hxUV hconn α β h0j h1j1
            ((loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++ [shB]) ++
              (⟨_, _, bV, vEdge (m + 1) hm j hj, hbV⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl))
            (validSegs_append hvPre ⟨rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩) =
            evalSegs hxUV hconn α β h0j h1j1
            ((loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++ [shB]) ++
              (⟨_, _, b, vEdge (m + 1) hm j hj, hvR⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl))
            (validSegs_append hvPre ⟨rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩) := by
          by_cases hcb : bV = b
          · subst hcb; rfl
          · exact evalSegs_recolor hxUV hconn α β hagree h0j h1j1 _ _ hvPre
              (validSegs_loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) bV b
              (vEdge (m + 1) hm j hj)
              (fun t => mem_inter_of_ne_bool (Ne.symm hcb) (hbV t) (hvR t)) hbV hvR
        rw [evalSegs_congr hxUV hconn α β h0j h1j1 hL _
              (validSegs_append hvPre ⟨rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩), hre]
        have hL2 : (loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++ [shB]) ++
              (⟨_, _, b, vEdge (m + 1) hm j hj, hvR⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) =
            loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++
              (shB :: ⟨_, _, b, vEdge (m + 1) hm j hj, hvR⟩ ::
               loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) := by
          rw [List.append_assoc, List.singleton_append]
        rw [evalSegs_congr hxUV hconn α β h0j h1j1 hL2 _
              (validSegs_append (validSegs_loopSlice _ _ _ _ _ _ _ _ _) ⟨rfl, rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩)]
        have hflip := gridSquare_homotopic F N hN m j hm hj (fun u v => hsq m hm j hj u v)
          (subPath (rowPath j hj.le) N hN m hm) (vEdge (m + 1) hm j hj)
          (vEdge m hm_le j hj) (subPath (rowPath (j + 1) hj) N hN m hm)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (hcB m hm) hvR hvL (hcT m hm)
        rw [evalSegs_replace_pair hxUV hconn α β h0j h1j1
          (loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le)
          (loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl)
          (validSegs_loopSlice _ _ _ _ _ _ _ _ _) (validSegs_loopSlice _ _ _ _ _ _ _ _ _)
          (subPath (rowPath j hj.le) N hN m hm) (vEdge (m + 1) hm j hj)
          (vEdge m hm_le j hj) (subPath (rowPath (j + 1) hj) N hN m hm)
          (hcB m hm) hvR hvL (hcT m hm) hflip]
        have hR : loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++
            (⟨_, _, b, vEdge m hm_le j hj, hvL⟩ ::
             ⟨_, _, b, subPath (rowPath (j + 1) hj) N hN m hm, hcT m hm⟩ ::
             loopSlice (rowPath (j + 1) hj) N hN cB hcT (m + 1) N hm le_rfl) =
            loopSlice (rowPath j hj.le) N hN cB hcB 0 m (Nat.zero_le m) hm_le ++
            (⟨_, _, b, vEdge m hm_le j hj, hvL⟩ :: loopSlice (rowPath (j + 1) hj) N hN cB hcT m N hm_le le_rfl) := by
          rw [loopSlice_split (rowPath (j + 1) hj) N hN cB hcT m (m + 1) N (Nat.le_succ m) hm le_rfl,
              loopSlice_single, List.singleton_append]
        rw [evalSegs_congr hxUV hconn α β h0j h1j1 hR _
              (validSegs_append (validSegs_loopSlice _ _ _ _ _ _ _ _ _) ⟨rfl, validSegs_loopSlice _ _ _ _ _ _ _ _ _⟩)]
        exact ihm hm_le b hvL
    have hvN : ∀ t, vEdge N le_rfl j hj t ∈ sideSet U V false := fun t => by
      dsimp [vEdge]
      have h1 : H (gridSeg N hN j hj t, 1) = x₀ := (H.prop' (gridSeg N hN j hj t) 1 (Or.inr rfl)).trans γ₀.target
      rw [gridFrac_self N hN, h1]; exact hxUV.1
    let svN : Seg U V := ⟨_, _, false, vEdge N le_rfl j hj, hvN⟩
    have htop := hstair N le_rfl false hvN
    have hlistN : loopSlice (rowPath j hj.le) N hN cB hcB 0 N (Nat.zero_le N) le_rfl ++
        (svN :: loopSlice (rowPath (j + 1) hj) N hN cB hcT N N le_rfl le_rfl) =
        loopSlice (rowPath j hj.le) N hN cB hcB 0 N (Nat.zero_le N) le_rfl ++ [svN] := by
      rw [loopSlice_self]
    rw [evalSegs_congr hxUV hconn α β h0j h1j1 hlistN _
          (validSegs_append (validSegs_loopSlice _ _ _ _ _ _ _ _ _) (validSegs_single svN)),
        evalSegs_append hxUV hconn α β h0j h1j h1j1 _ [svN]
          (validSegs_loopSlice _ _ _ _ _ _ _ _ _) (validSegs_single svN)] at htop
    have h1 : evalSegs hxUV hconn α β h1j h1j1 [svN] (validSegs_single svN) = 1 := by
      dsimp [evalSegs, evalRunS, svN]
      exact hconst_val (by rw [gridFrac_self N hN, (rowPath j hj.le).target])
        (by rw [gridFrac_self N hN, (rowPath (j + 1) hj).target])
        (vEdge N le_rfl j hj) false hvN h1j h1j1
        (fun t => by dsimp [vEdge]; rw [gridFrac_self N hN]; exact (H.prop' _ 1 (Or.inr rfl)).trans γ₀.target)
    rw [h1, one_mul] at htop
    exact htop
  have hrow_ind : ∀ (j : ℕ) (hj : j < N),
      have h0j1 : rowPath (j + 1) hj (gridFrac N 0 (Nat.zero_le N)) ∈ U ∩ V := by
        rw [gridFrac_zero, (rowPath (j + 1) hj).source]; exact hxUV
      have h1j1 : rowPath (j + 1) hj (gridFrac N N le_rfl) ∈ U ∩ V := by
        rw [gridFrac_self N hN, (rowPath (j + 1) hj).target]; exact hxUV
      evalSegs hxUV hconn α β h00 h10
        (loopSlice γ₀ N hN (fun i hi => sqCol i hi 0 hN)
          (fun i hi t => by have := hsq i hi 0 hN t 0; rw [gridSeg_zero, gridFrac_zero, H.apply_zero] at this; exact this)
          0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice _ _ _ _ _ _ _ _ _) =
      evalSegs hxUV hconn α β h0j1 h1j1
        (loopSlice (rowPath (j + 1) hj) N hN (fun i hi => sqCol i hi j hj)
          (fun i hi t => by have := hsq i hi j hj t 1; rw [gridSeg_one] at this; exact this)
          0 N (Nat.zero_le N) le_rfl)
        (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
    intro j hj
    induction j with
    | zero =>
      have hr0 : rowPath 0 (Nat.zero_le N) = γ₀ := by
        ext t; dsimp [rowPath]; rw [gridFrac_zero, H.apply_zero]; rfl
      have hstep0 := hrow_step 0 hN
      have hcongr_p : ∀ {γa γb : Path x₀ x₀} (hγ : γa = γb) (col : ∀ k, k < N → Bool)
          (ha : ∀ k (hk : k < N) t, subPath γa N hN k hk t ∈ sideSet U V (col k hk))
          (hb : ∀ k (hk : k < N) t, subPath γb N hN k hk t ∈ sideSet U V (col k hk))
          (h0a h1a h0b h1b),
          evalSegs hxUV hconn α β h0a h1a (loopSlice γa N hN col ha 0 N (Nat.zero_le N) le_rfl) (validSegs_loopSlice _ _ _ _ _ _ _ _ _) =
          evalSegs hxUV hconn α β h0b h1b (loopSlice γb N hN col hb 0 N (Nat.zero_le N) le_rfl) (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
        rintro γa γb rfl col ha hb h0a h1a h0b h1b; rfl
      exact (hcongr_p hr0.symm _ _ _ _ _ _ _).trans hstep0
    | succ j ih =>
      have hprev := ih (Nat.lt_of_succ_lt hj)
      rw [hprev]
      rw [evalSegs_recolor_loopSlice hxUV hconn α β hagree (rowPath (j + 1) (Nat.lt_of_succ_lt hj)) N hN
        (fun i hi => sqCol i hi j (Nat.lt_of_succ_lt hj))
        (fun i hi => sqCol i hi (j + 1) hj)
        (fun i hi t => by have := hsq i hi j (Nat.lt_of_succ_lt hj) t 1; rw [gridSeg_one] at this; exact this)
        (fun i hi t => by have := hsq i hi (j + 1) hj t 0; rw [gridSeg_zero] at this; exact this)]
      exact hrow_step (j + 1) hj
  have hlast := hrow_ind (N - 1) (Nat.sub_lt hN Nat.one_pos)
  have hrN : rowPath (N - 1 + 1) (Nat.sub_lt hN Nat.one_pos) = γ₁ := by
    ext t; dsimp [rowPath]
    have h1 : gridFrac N (N - 1 + 1) (Nat.sub_lt hN Nat.one_pos) = 1 := by
      apply Subtype.ext; dsimp [gridFrac]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hsub : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
      rw [hsub, div_self hN']
    rw [h1, H.apply_one]; rfl
  have hcongr_p : ∀ {γa γb : Path x₀ x₀} (hγ : γa = γb) (col : ∀ k, k < N → Bool)
      (ha : ∀ k (hk : k < N) t, subPath γa N hN k hk t ∈ sideSet U V (col k hk))
      (hb : ∀ k (hk : k < N) t, subPath γb N hN k hk t ∈ sideSet U V (col k hk))
      (h0a h1a h0b h1b),
      evalSegs hxUV hconn α β h0a h1a (loopSlice γa N hN col ha 0 N (Nat.zero_le N) le_rfl) (validSegs_loopSlice _ _ _ _ _ _ _ _ _) =
      evalSegs hxUV hconn α β h0b h1b (loopSlice γb N hN col hb 0 N (Nat.zero_le N) le_rfl) (validSegs_loopSlice _ _ _ _ _ _ _ _ _) := by
    rintro γa γb rfl col ha hb h0a h1a h0b h1b; rfl
  exact hlast.trans (hcongr_p hrN _ _ _ _ _ _ _)

private theorem vanKampen_extend
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hxUV : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x₀, hxUV.1⟩ →* G)
    (β : FundamentalGroup V ⟨x₀, hxUV.2⟩ →* G)
    (hagree :
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hxUV⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hxUV⟩)) :
    ∃ Ψ : FundamentalGroup X x₀ →* G,
      Ψ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x₀, hxUV.1⟩) = α ∧
      Ψ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) ⟨x₀, hxUV.2⟩) = β := by
  let evalWith (γ : Path x₀ x₀) (N : ℕ) (hN : 0 < N)
      (col : ∀ k, k < N → Bool)
      (hcol : ∀ k (hk : k < N) t, subPath γ N hN k hk t ∈ sideSet U V (col k hk)) : G :=
    evalSegs hxUV hconn α β
      (by rw [gridFrac_zero, γ.source]; exact hxUV)
      (by rw [gridFrac_self N hN, γ.target]; exact hxUV)
      (loopSlice γ N hN col hcol 0 N (Nat.zero_le N) le_rfl)
      (validSegs_loopSlice γ N hN col hcol 0 N (Nat.zero_le N) le_rfl)
  have evalWith_eq : ∀ (γ : Path x₀ x₀) (N₁ : ℕ) (hN₁ : 0 < N₁) (col₁) (hcol₁)
      (N₂ : ℕ) (hN₂ : 0 < N₂) (col₂) (hcol₂),
      evalWith γ N₁ hN₁ col₁ hcol₁ = evalWith γ N₂ hN₂ col₂ hcol₂ := by
    intro γ N₁ hN₁ col₁ hcol₁ N₂ hN₂ col₂ hcol₂
    have hD : 0 < N₁ * N₂ := Nat.mul_pos hN₁ hN₂
    let colD : ∀ j, j < N₁ * N₂ → Bool := fun j hj =>
      col₁ (j / N₂) ((Nat.div_lt_iff_lt_mul hN₂).mpr hj)
    have hcolD : ∀ j (hj : j < N₁ * N₂) t, subPath γ (N₁ * N₂) hD j hj t ∈ sideSet U V (colD j hj) := by
      intro j hj t
      let k := j / N₂; have hk : k < N₁ := (Nat.div_lt_iff_lt_mul hN₂).mpr hj
      let r := j % N₂; have hr : r < N₂ := Nat.mod_lt j hN₂
      have hj_eq : j = k * N₂ + r := by have hdm := Nat.div_add_mod j N₂; dsimp [k, r]; linarith
      let t' : I := ⟨((r : ℝ) + t) / N₂, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg N₂),
        div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ N₂ := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg N₂)⟩
      have hseg : gridSeg (N₁ * N₂) hD j hj t = gridSeg N₁ hN₁ k hk t' := by
        apply Subtype.ext; simp only [gridSeg, t', hj_eq, Nat.cast_add, Nat.cast_mul]
        have h1' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
        have h2' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
        field_simp [h1', h2']; ring
      change γ (gridSeg (N₁ * N₂) hD j hj t) ∈ sideSet U V (col₁ k hk)
      rw [hseg]; exact hcol₁ k hk t'
    have h1 := evalLoop_refine hxUV hconn α β hagree γ N₁ N₂ hN₁ hN₂ col₁ hcol₁ colD hcolD
    have hmul : N₂ * N₁ = N₁ * N₂ := Nat.mul_comm N₂ N₁
    have h2 := evalLoop_refine hxUV hconn α β hagree γ N₂ N₁ hN₂ hN₁ col₂ hcol₂
      (fun j hj => colD j (hmul ▸ hj))
      (fun j hj t => by
        have := hcolD j (hmul ▸ hj) t
        have heq : gridSeg (N₂ * N₁) (Nat.mul_pos hN₂ hN₁) j hj t =
            gridSeg (N₁ * N₂) hD j (hmul ▸ hj) t := by
          apply Subtype.ext; simp [gridSeg, Nat.mul_comm]
        change γ (gridSeg (N₂ * N₁) _ j hj t) ∈ _
        rw [heq]; exact this)
    dsimp [evalWith]
    rw [h1, h2]
    have hle : ∀ (hc' : ∀ j (hj : j < N₂ * N₁) t,
          subPath γ (N₂ * N₁) (Nat.mul_pos hN₂ hN₁) j hj t ∈ sideSet U V (colD j (hmul ▸ hj))),
        loopSlice γ (N₁ * N₂) hD colD hcolD 0 (N₁ * N₂) (Nat.zero_le _) le_rfl =
        loopSlice γ (N₂ * N₁) (Nat.mul_pos hN₂ hN₁) (fun j hj => colD j (hmul ▸ hj)) hc'
          0 (N₂ * N₁) (Nat.zero_le _) le_rfl := by
      intro hc'
      have : ∀ {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hEq : D₁ = D₂)
          (c₁ : ∀ j, j < D₁ → Bool) (hc₁ : ∀ j (hj : j < D₁) t, subPath γ D₁ hD₁ j hj t ∈ sideSet U V (c₁ j hj))
          (hc₂ : ∀ j (hj : j < D₂) t, subPath γ D₂ hD₂ j hj t ∈ sideSet U V (c₁ j (hEq ▸ hj))),
          loopSlice γ D₁ hD₁ c₁ hc₁ 0 D₁ (Nat.zero_le _) le_rfl =
          loopSlice γ D₂ hD₂ (fun j hj => c₁ j (hEq ▸ hj)) hc₂ 0 D₂ (Nat.zero_le _) le_rfl := by
        rintro D₁ D₂ hD₁ hD₂ rfl c₁ hc₁ hc₂; rfl
      exact this hD (Nat.mul_pos hN₂ hN₁) hmul.symm colD hcolD hc'
    have heq_end : ∀ {y₁ y₂ z₁ z₂ : X} (hy : y₁ = y₂) (hz : z₁ = z₂)
        (h1 : y₁ ∈ U ∩ V) (h2 : z₁ ∈ U ∩ V) (h1' : y₂ ∈ U ∩ V) (h2' : z₂ ∈ U ∩ V)
        (l₁ l₂ : List (Seg U V)) (hl : l₁ = l₂) (hv1 : ValidSegs y₁ z₁ l₁) (hv2 : ValidSegs y₂ z₂ l₂),
        evalSegs hxUV hconn α β h1 h2 l₁ hv1 = evalSegs hxUV hconn α β h1' h2' l₂ hv2 := by
      intro y₁ y₂ z₁ z₂ hy hz h1 h2 h1' h2' l₁ l₂ hl hv1 hv2
      subst hy; subst hz; subst hl; rfl
    exact heq_end (by rw [gridFrac_zero, gridFrac_zero])
      (by rw [gridFrac_self _ hD, gridFrac_self _ (Nat.mul_pos hN₂ hN₁)]) _ _ _ _ _ _ (hle _) _ _
  let evalLoop (γ : Path x₀ x₀) : G :=
    let ex := exists_lebesgue_grid_1d hU hV hUV γ
    evalWith γ ex.choose ex.choose_spec.choose
      (fun k hk => (ex.choose_spec.choose_spec k hk).choose)
      (fun k hk => (ex.choose_spec.choose_spec k hk).choose_spec)
  have evalLoop_eq : ∀ (γ : Path x₀ x₀) (N : ℕ) (hN : 0 < N) (col) (hcol),
      evalLoop γ = evalWith γ N hN col hcol := fun γ N hN col hcol =>
    evalWith_eq γ _ _ _ _ N hN col hcol
  have evalLoop_homotopic : ∀ {γ₀ γ₁ : Path x₀ x₀}, γ₀.Homotopic γ₁ → evalLoop γ₀ = evalLoop γ₁ := by
    intro γ₀ γ₁ ⟨H⟩
    let F : C(I × I, X) := ⟨fun p => H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    obtain ⟨N, hN, hcov⟩ := exists_lebesgue_grid_2d hU hV hUV F
    let sqCol : ∀ i, i < N → ∀ j, j < N → Bool := fun i hi j hj => (hcov i hi j hj).choose
    have hsq : ∀ i (hi : i < N) j (hj : j < N) (u v : I),
        H (gridSeg N hN j hj v, gridSeg N hN i hi u) ∈ sideSet U V (sqCol i hi j hj) :=
      fun i hi j hj u v => (hcov i hi j hj).choose_spec u v
    rw [evalLoop_eq γ₀ N hN (fun i hi => sqCol i hi 0 hN)
          (fun i hi t => by have := hsq i hi 0 hN t 0; rw [gridSeg_zero, gridFrac_zero, H.apply_zero] at this; exact this),
        evalLoop_eq γ₁ N hN (fun i hi => sqCol i hi (N - 1) (Nat.sub_lt hN Nat.one_pos))
          (fun i hi t => by
            have h1 : gridSeg N hN (N - 1) (Nat.sub_lt hN Nat.one_pos) 1 = 1 := by
              apply Subtype.ext; dsimp [gridSeg]
              have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
              have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
              rw [hsub, div_self hN']
            have := hsq i hi (N - 1) (Nat.sub_lt hN Nat.one_pos) t 1
            rw [h1, H.apply_one] at this; exact this)]
    exact evalGrid_bottom_eq_top hxUV hconn α β hagree H N hN sqCol hsq
  have evalLoop_trans : ∀ (γ₁ γ₂ : Path x₀ x₀), evalLoop (γ₁.trans γ₂) = evalLoop γ₂ * evalLoop γ₁ := by
    intro γ₁ γ₂
    obtain ⟨N₁, hN₁, hcov₁⟩ := exists_lebesgue_grid_1d hU hV hUV γ₁
    obtain ⟨N₂, hN₂, hcov₂⟩ := exists_lebesgue_grid_1d hU hV hUV γ₂
    let N := N₁ * N₂
    have hN : 0 < N := Nat.mul_pos hN₁ hN₂
    have h2N : 0 < N + N := by omega
    let c₁ : ∀ k, k < N → Bool := fun k hk => (hcov₁ (k / N₂) ((Nat.div_lt_iff_lt_mul hN₂).mpr hk)).choose
    have hc₁ : ∀ k (hk : k < N) t, subPath γ₁ N hN k hk t ∈ sideSet U V (c₁ k hk) := by
      intro k hk t
      let q := k / N₂; have hq : q < N₁ := (Nat.div_lt_iff_lt_mul hN₂).mpr hk
      let r := k % N₂; have hr : r < N₂ := Nat.mod_lt k hN₂
      have hk_eq : k = q * N₂ + r := by have hdm := Nat.div_add_mod k N₂; dsimp [q, r]; linarith
      let t' : I := ⟨((r : ℝ) + t) / N₂, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg N₂),
        div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ N₂ := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg N₂)⟩
      have hseg : gridSeg N hN k hk t = gridSeg N₁ hN₁ q hq t' := by
        apply Subtype.ext; simp only [gridSeg, t', N, hk_eq, Nat.cast_add, Nat.cast_mul]
        have h1' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
        have h2' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
        field_simp [h1', h2']; ring
      change γ₁ (gridSeg N hN k hk t) ∈ sideSet U V _; rw [hseg]; exact (hcov₁ q hq).choose_spec t'
    let c₂ : ∀ k, k < N → Bool := fun k hk => (hcov₂ (k / N₁) ((Nat.div_lt_iff_lt_mul hN₁).mpr (by simpa [N, Nat.mul_comm] using hk))).choose
    have hc₂ : ∀ k (hk : k < N) t, subPath γ₂ N hN k hk t ∈ sideSet U V (c₂ k hk) := by
      intro k hk t
      have hk' : k < N₂ * N₁ := by simpa [N, Nat.mul_comm] using hk
      let q := k / N₁; have hq : q < N₂ := (Nat.div_lt_iff_lt_mul hN₁).mpr hk'
      let r := k % N₁; have hr : r < N₁ := Nat.mod_lt k hN₁
      have hk_eq : k = q * N₁ + r := by have hdm := Nat.div_add_mod k N₁; dsimp [q, r]; linarith
      let t' : I := ⟨((r : ℝ) + t) / N₁, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg N₁),
        div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ N₁ := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg N₁)⟩
      have hseg : gridSeg N hN k hk t = gridSeg N₂ hN₂ q hq t' := by
        apply Subtype.ext; simp only [gridSeg, t', N, hk_eq, Nat.cast_add, Nat.cast_mul]
        have h1' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
        have h2' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
        field_simp [h1', h2']; ring
      change γ₂ (gridSeg N hN k hk t) ∈ sideSet U V _; rw [hseg]; exact (hcov₂ q hq).choose_spec t'
    have hsub1 : ∀ k (hk : k < N) t, (γ₁.trans γ₂) (gridSeg (N + N) h2N k (by omega) t) = γ₁ (gridSeg N hN k hk t) := by
      intro k hk t; dsimp [Path.trans]
      have hle : ((gridSeg (N + N) h2N k (by omega) t : ℝ)) ≤ 1 / 2 := by
        simp only [gridSeg, Nat.cast_add]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [t.2.2]
      rw [if_pos hle]
      have h2t : 2 * (gridSeg (N + N) h2N k (by omega) t : ℝ) = (gridSeg N hN k hk t : ℝ) := by
        simp only [gridSeg, Nat.cast_add]
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN']; ring
      rw [h2t, path_extend_of_mem _ (gridSeg N hN k hk t).2]
    have hsub2 : ∀ k (hk : k < N) t, (γ₁.trans γ₂) (gridSeg (N + N) h2N (N + k) (by omega) t) = γ₂ (gridSeg N hN k hk t) := by
      intro k hk t; dsimp [Path.trans]
      by_cases hle : ((gridSeg (N + N) h2N (N + k) (by omega) t : ℝ)) ≤ 1 / 2
      · have h0 : k = 0 ∧ (t : ℝ) = 0 := by
          simp only [gridSeg, Nat.cast_add] at hle
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have ht0' : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hle
          exact ⟨(Nat.cast_eq_zero (R := ℝ)).mp (by linarith), by linarith⟩
        rw [if_pos hle]
        have h2t : 2 * (gridSeg (N + N) h2N (N + k) (by omega) t : ℝ) = 1 := by
          simp only [gridSeg, h0.1, h0.2, Nat.cast_add, add_zero]
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN']; ring
        have h0s : gridSeg N hN k hk t = 0 := by apply Subtype.ext; simp [gridSeg, h0.1, h0.2]
        rw [h2t, Path.extend_one, h0s, γ₂.source]
      · rw [if_neg hle]
        have h2t : 2 * (gridSeg (N + N) h2N (N + k) (by omega) t : ℝ) - 1 = (gridSeg N hN k hk t : ℝ) := by
          simp only [gridSeg, Nat.cast_add]
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN']; ring
        rw [h2t, path_extend_of_mem _ (gridSeg N hN k hk t).2]
    let c12 : ∀ k, k < N + N → Bool := fun k hk => if hlt : k < N then c₁ k hlt else c₂ (k - N) (by omega)
    have hc12 : ∀ k (hk : k < N + N) t, subPath (γ₁.trans γ₂) (N + N) h2N k hk t ∈ sideSet U V (c12 k hk) := by
      intro k hk t; dsimp [c12, subPath]
      split_ifs with hlt
      · rw [hsub1 k hlt t]; exact hc₁ k hlt t
      · have hk' : k = N + (k - N) := by omega
        have heq : gridSeg (N + N) h2N k hk t = gridSeg (N + N) h2N (N + (k - N)) (by omega) t := by
          apply Subtype.ext; simp [gridSeg, ← hk']
        rw [heq, hsub2 (k - N) (by omega) t]; exact hc₂ (k - N) (by omega) t
    rw [evalLoop_eq (γ₁.trans γ₂) (N + N) h2N c12 hc12,
        evalLoop_eq γ₁ N hN c₁ hc₁, evalLoop_eq γ₂ N hN c₂ hc₂]
    dsimp [evalWith]
    have hlist_eq : loopSlice (γ₁.trans γ₂) (N + N) h2N c12 hc12 0 (N + N) (Nat.zero_le _) le_rfl =
        loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl ++
        loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl := by
      apply List.ext_getElem
      · simp only [loopSlice, List.length_append, loopSliceAux_length, Nat.sub_zero]
      · intro i h1 h2
        have hlen1 : (loopSlice (γ₁.trans γ₂) (N + N) h2N c12 hc12 0 (N + N) (Nat.zero_le _) le_rfl).length = N + N := by
          simp only [loopSlice, loopSliceAux_length, Nat.sub_zero]
        have hlenL : (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length = N := by
          simp only [loopSlice, loopSliceAux_length, Nat.sub_zero]
        have hlenR : (loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl).length = N := by
          simp only [loopSlice, loopSliceAux_length, Nat.sub_zero]
        have hi_lt : i < N + N := by omega
        rw [List.getElem_append, loopSlice_getElem (γ₁.trans γ₂) (N + N) h2N c12 hc12 i h1]
        split_ifs with hlt'
        · have hlt : i < N := by omega
          rw [loopSlice_getElem γ₁ N hN c₁ hc₁ i hlt']
          have heq_src : (γ₁.trans γ₂) (gridFrac (N + N) i (by omega)) = γ₁ (gridFrac N i hlt.le) := by
            have := hsub1 i hlt 0; rwa [gridSeg_zero, gridSeg_zero] at this
          have heq_dst : (γ₁.trans γ₂) (gridFrac (N + N) (i + 1) (by omega)) = γ₁ (gridFrac N (i + 1) hlt) := by
            have := hsub1 i hlt 1; rwa [gridSeg_one, gridSeg_one] at this
          have hc_eq : c12 i hi_lt = c₁ i hlt := by dsimp [c12]; rw [dif_pos hlt]
          exact seg_ext_eq _ _ _ _ heq_src heq_dst hc_eq (hsub1 i hlt)
        · have hlt : ¬ i < N := by omega
          have hi' : i - N < N := by omega
          have hi_eq : N + (i - N) = i := by omega
          have hsub_lt : i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length <
              (loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl).length := by omega
          rw [loopSlice_getElem γ₂ N hN c₂ hc₂ (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) hsub_lt]
          have hsub_eq : i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length = i - N := by rw [hlenL]
          have heq_src : (γ₁.trans γ₂) (gridFrac (N + N) i (by omega)) =
              γ₂ (gridFrac N (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) (by omega)) := by
            have h0 := hsub2 (i - N) hi' 0; rw [gridSeg_zero, gridSeg_zero] at h0
            have h1 : gridFrac (N + N) (N + (i - N)) (by omega) = gridFrac (N + N) i (by omega) := by
              apply Subtype.ext; simp [gridFrac, hi_eq]
            have h2 : gridFrac N (i - N) (by omega) =
                gridFrac N (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) (by omega) := by
              apply Subtype.ext; simp [gridFrac, hsub_eq]
            rwa [h1, h2] at h0
          have heq_dst : (γ₁.trans γ₂) (gridFrac (N + N) (i + 1) (by omega)) =
              γ₂ (gridFrac N (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length + 1) (by omega)) := by
            have h0 := hsub2 (i - N) hi' 1; rw [gridSeg_one, gridSeg_one] at h0
            have h1' : N + (i - N) + 1 = i + 1 := by omega
            have h1 : gridFrac (N + N) (N + (i - N) + 1) (by omega) = gridFrac (N + N) (i + 1) (by omega) := by
              apply Subtype.ext; simp [gridFrac, h1']
            have h2 : gridFrac N (i - N + 1) (by omega) =
                gridFrac N (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length + 1) (by omega) := by
              apply Subtype.ext; simp [gridFrac, hsub_eq]
            rwa [h1, h2] at h0
          have hc_eq : c12 i hi_lt = c₂ (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) (by omega) := by
            have h1' : c12 i hi_lt = c₂ (i - N) hi' := by dsimp [c12]; rw [dif_neg hlt]
            rw [h1']
            have hcongr : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ < N) (hj₂ : j₂ < N), j₁ = j₂ → c₂ j₁ hj₁ = c₂ j₂ hj₂ := by
              rintro j₁ j₂ hj₁ hj₂ rfl; rfl
            exact hcongr hi' (by omega) hsub_eq.symm
          have hp_eq : ∀ t, subPath (γ₁.trans γ₂) (N + N) h2N i hi_lt t =
              subPath γ₂ N hN (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) (by omega) t := by
            intro t; dsimp [subPath]
            have hgs1 : gridSeg (N + N) h2N i hi_lt t = gridSeg (N + N) h2N (N + (i - N)) (by omega) t := by
              apply Subtype.ext; simp [gridSeg, hi_eq]
            have hgs2 : gridSeg N hN (i - N) hi' t =
                gridSeg N hN (i - (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl).length) (by omega) t := by
              apply Subtype.ext; simp [gridSeg, hsub_eq]
            rw [hgs1, hsub2 (i - N) hi' t, hgs2]
          exact seg_ext_eq _ _ _ _ heq_src heq_dst hc_eq hp_eq
    have hpt0 : (γ₁.trans γ₂) (gridFrac (N + N) 0 (Nat.zero_le _)) = γ₁ (gridFrac N 0 (Nat.zero_le N)) := by
      rw [gridFrac_zero, gridFrac_zero, (γ₁.trans γ₂).source, γ₁.source]
    have hptm : γ₁ (gridFrac N N le_rfl) = γ₂ (gridFrac N 0 (Nat.zero_le N)) := by
      rw [gridFrac_self N hN, gridFrac_zero, γ₁.target, γ₂.source]
    have hpt1 : (γ₁.trans γ₂) (gridFrac (N + N) (N + N) le_rfl) = γ₂ (gridFrac N N le_rfl) := by
      rw [gridFrac_self (N + N) h2N, gridFrac_self N hN, (γ₁.trans γ₂).target, γ₂.target]
    have hv12 : ValidSegs (γ₁ (gridFrac N 0 (Nat.zero_le N))) (γ₂ (gridFrac N N le_rfl))
        (loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl ++
         loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl) :=
      validSegs_append (validSegs_loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl)
        (hptm ▸ validSegs_loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl)
    have hcongr_end : ∀ {y₁ y₂ z₁ z₂ : X} (hy : y₁ = y₂) (hz : z₁ = z₂)
        (h1 : y₁ ∈ U ∩ V) (h2 : z₁ ∈ U ∩ V) (h1' : y₂ ∈ U ∩ V) (h2' : z₂ ∈ U ∩ V)
        (l₁ l₂ : List (Seg U V)) (hl : l₁ = l₂) (hv1 : ValidSegs y₁ z₁ l₁) (hv2 : ValidSegs y₂ z₂ l₂),
        evalSegs hxUV hconn α β h1 h2 l₁ hv1 = evalSegs hxUV hconn α β h1' h2' l₂ hv2 := by
      intro y₁ y₂ z₁ z₂ hy hz h1 h2 h1' h2' l₁ l₂ hl hv1 hv2
      subst hy; subst hz; subst hl; rfl
    rw [hcongr_end hpt0 hpt1 _ _
          (by rw [gridFrac_zero, γ₁.source]; exact hxUV)
          (by rw [gridFrac_self N hN, γ₂.target]; exact hxUV) _ _ hlist_eq _ hv12,
        evalSegs_append hxUV hconn α β
          (by rw [gridFrac_zero, γ₁.source]; exact hxUV)
          (by rw [gridFrac_self N hN, γ₁.target]; exact hxUV)
          (by rw [gridFrac_self N hN, γ₂.target]; exact hxUV)
          _ _ (validSegs_loopSlice γ₁ N hN c₁ hc₁ 0 N (Nat.zero_le N) le_rfl)
          (hptm ▸ validSegs_loopSlice γ₂ N hN c₂ hc₂ 0 N (Nat.zero_le N) le_rfl)]
    congr 1
    exact hcongr_end hptm rfl _ _ _ _ _ _ rfl _ _
  have hmap_one : evalLoop (Path.refl x₀) = 1 := by
    have hxU : x₀ ∈ U := hxUV.1
    rw [evalLoop_eq (Path.refl x₀) 1 Nat.one_pos (fun _ _ => false) (fun _ _ _ => hxU)]
    dsimp only [evalWith]
    have hsing : loopSlice (Path.refl x₀) 1 Nat.one_pos (fun _ _ => false) (fun _ _ _ => hxU) 0 1 (Nat.zero_le 1) le_rfl =
        ([⟨x₀, x₀, false, Path.refl x₀, fun _ => hxU⟩] : List (Seg U V)) := by
      change ([⟨_, _, _, _, _⟩] : List (Seg U V)) = _
      congr 1
    refine (evalSegs_congr hxUV hconn α β
      (by rw [gridFrac_zero, (Path.refl x₀).source]; exact hxUV)
      (by rw [gridFrac_self 1 Nat.one_pos, (Path.refl x₀).target]; exact hxUV)
      hsing
      (validSegs_loopSlice (Path.refl x₀) 1 Nat.one_pos (fun _ _ => false) (fun _ _ _ => hxU) 0 1 (Nat.zero_le 1) le_rfl)
      ⟨rfl, rfl⟩).trans ?_
    dsimp only [evalSegs, evalRunS]
    exact pieceVal_refl hxUV hconn α β false hxUV (fun _ => hxU)
  let Ψ : FundamentalGroup X x₀ →* G :=
    { toFun := Quotient.lift evalLoop (fun _ _ h => evalLoop_homotopic h)
      map_one' := hmap_one
      map_mul' := fun a b => by
        induction a, b using Path.Homotopic.Quotient.ind₂ with
        | mk p q =>
          change evalLoop (q.trans p) = evalLoop p * evalLoop q
          exact evalLoop_trans q p }
  refine ⟨Ψ, ?_, ?_⟩
  · apply MonoidHom.ext; intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      change evalLoop (p.map continuous_subtype_val) = α (Path.Homotopic.Quotient.mk p)
      rw [evalLoop_eq (p.map continuous_subtype_val) 1 Nat.one_pos (fun _ _ => false) (fun _ _ t => (p _).2)]
      dsimp only [evalWith]
      have hsing : loopSlice (U := U) (V := V) (p.map continuous_subtype_val) 1 Nat.one_pos (fun _ _ => false) (fun _ _ t => (p _).2) 0 1 (Nat.zero_le 1) le_rfl =
          ([⟨_, _, false, subPath (p.map continuous_subtype_val) 1 Nat.one_pos 0 Nat.one_pos, fun t => (p _).2⟩] : List (Seg U V)) := rfl
      refine (evalSegs_congr hxUV hconn α β _ _ hsing _ ⟨rfl, rfl⟩).trans ?_
      dsimp only [evalSegs, evalRunS, pieceVal]
      congr 1; apply Path.Homotopic.Quotient.eq.mpr
      have hself := connPath_self hxUV hconn
      have h0 : p.map continuous_subtype_val (gridFrac 1 0 (Nat.zero_le 1)) = x₀ := by
        rw [gridFrac_zero, (p.map continuous_subtype_val).source]
      have h1 : p.map continuous_subtype_val (gridFrac 1 1 le_rfl) = x₀ := by
        rw [gridFrac_self 1 Nat.one_pos, (p.map continuous_subtype_val).target]
      have hsub_eq : ∀ {y z : X} (hy : y = x₀) (hz : z = x₀)
          (hyU : y ∈ U ∩ V) (hzU : z ∈ U ∩ V)
          (q : Path y z) (hq : ∀ t, q t ∈ U), (∀ t, q t = (p t).1) →
          (((liftPath (connPath hxUV hconn y hyU) (fun t => (connPath_mem hxUV hconn y hyU t).1)).trans
            (liftPath q hq)).trans
            (liftPath (connPath hxUV hconn z hzU) (fun t => (connPath_mem hxUV hconn z hzU t).1)).symm).Homotopic p := by
        intro y z hy hz hyU hzU q hq hall
        subst y; subst z
        have hqp : liftPath q hq = p := by ext t; exact hall t
        have hcr : liftPath (connPath hxUV hconn x₀ hxUV) (fun t => (connPath_mem hxUV hconn x₀ hxUV t).1) =
            Path.refl (⟨x₀, hxUV.1⟩ : U) := by ext t; simp [liftPath, hself]
        have hsym : (Path.refl (⟨x₀, hxUV.1⟩ : U)).symm = Path.refl (⟨x₀, hxUV.1⟩ : U) := by ext; rfl
        rw [hqp, hcr, hsym]
        exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)
      exact hsub_eq h0 h1 _ _ _ _ (fun t =>
        congrArg (fun s : I => (p s).1) (Subtype.ext (by simp [gridSeg])))
  · apply MonoidHom.ext; intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      change evalLoop (p.map continuous_subtype_val) = β (Path.Homotopic.Quotient.mk p)
      rw [evalLoop_eq (p.map continuous_subtype_val) 1 Nat.one_pos (fun _ _ => true) (fun _ _ t => (p _).2)]
      dsimp only [evalWith]
      have hsing : loopSlice (U := U) (V := V) (p.map continuous_subtype_val) 1 Nat.one_pos (fun _ _ => true) (fun _ _ t => (p _).2) 0 1 (Nat.zero_le 1) le_rfl =
          ([⟨_, _, true, subPath (p.map continuous_subtype_val) 1 Nat.one_pos 0 Nat.one_pos, fun t => (p _).2⟩] : List (Seg U V)) := rfl
      refine (evalSegs_congr hxUV hconn α β _ _ hsing _ ⟨rfl, rfl⟩).trans ?_
      dsimp only [evalSegs, evalRunS, pieceVal]
      congr 1; apply Path.Homotopic.Quotient.eq.mpr
      have hself := connPath_self hxUV hconn
      have h0 : p.map continuous_subtype_val (gridFrac 1 0 (Nat.zero_le 1)) = x₀ := by
        rw [gridFrac_zero, (p.map continuous_subtype_val).source]
      have h1 : p.map continuous_subtype_val (gridFrac 1 1 le_rfl) = x₀ := by
        rw [gridFrac_self 1 Nat.one_pos, (p.map continuous_subtype_val).target]
      have hsub_eq : ∀ {y z : X} (hy : y = x₀) (hz : z = x₀)
          (hyV : y ∈ U ∩ V) (hzV : z ∈ U ∩ V)
          (q : Path y z) (hq : ∀ t, q t ∈ V), (∀ t, q t = (p t).1) →
          (((liftPath (connPath hxUV hconn y hyV) (fun t => (connPath_mem hxUV hconn y hyV t).2)).trans
            (liftPath q hq)).trans
            (liftPath (connPath hxUV hconn z hzV) (fun t => (connPath_mem hxUV hconn z hzV t).2)).symm).Homotopic p := by
        intro y z hy hz hyV hzV q hq hall
        subst y; subst z
        have hqp : liftPath q hq = p := by ext t; exact hall t
        have hcr : liftPath (connPath hxUV hconn x₀ hxUV) (fun t => (connPath_mem hxUV hconn x₀ hxUV t).2) =
            Path.refl (⟨x₀, hxUV.2⟩ : V) := by ext t; simp [liftPath, hself]
        have hsym : (Path.refl (⟨x₀, hxUV.2⟩ : V)).symm = Path.refl (⟨x₀, hxUV.2⟩ : V) := by ext; rfl
        rw [hqp, hcr, hsym]
        exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)
      exact hsub_eq h0 h1 _ _ _ _ (fun t =>
        congrArg (fun s : I => (p s).1) (Subtype.ext (by simp [gridSeg])))

end VanKampen

end OMA.Mo404719Part2

namespace OMA.Mo404719LineInt

open Set Filter Topology MeasureTheory unitInterval OMA.Mo404719Shared

private lemma dot4_eq_sum (a b : R4) : dot4 a b = ∑ i : Fin 4, a i * b i := by
  simp [dot4, Fin.sum_univ_four]

private lemma linForm_apply (v ξ : R4) : linForm v ξ = dot4 v ξ := by
  simp [linForm, dot4_eq_sum]

private lemma linForm_single (v : R4) (b : Fin 4) : linForm v (Pi.single b 1) = v b := by
  rw [linForm_apply, dot4_eq_sum]
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma clm_eq_of_single {L₁ L₂ : R4 →L[ℝ] ℝ}
    (h : ∀ b : Fin 4, L₁ (Pi.single b 1) = L₂ (Pi.single b 1)) : L₁ = L₂ := by
  ext ξ
  have hξ : ξ = ∑ b : Fin 4, (ξ b) • Pi.single b (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hξ]
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul, h]

private lemma poincare_ball
    (Ω : Set R4) (ω : R4 → R4) (dω : R4 → Fin 4 → (R4 →L[ℝ] ℝ))
    (hω_cont : ContinuousOn ω Ω)
    (hdω : ∀ p ∈ Ω, ∀ a : Fin 4, HasFDerivAt (fun q => ω q a) (dω p a) p)
    (hdω_cont : ∀ a : Fin 4, ContinuousOn (fun p => dω p a) Ω)
    (hclosed : ∀ p ∈ Ω, ∀ a b : Fin 4, dω p a (Pi.single b 1) = dω p b (Pi.single a 1))
    (p₀ : R4) (r : ℝ) (_hr : 0 < r) (hball : Metric.ball p₀ r ⊆ Ω) :
    ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p₀ r, HasFDerivAt pot (linForm (ω q)) q := by
  let pot (q : R4) : ℝ :=
    ∫ t in (0 : ℝ)..1, dot4 (ω (p₀ + t • (q - p₀))) (q - p₀)
  refine ⟨pot, fun q hq => ?_⟩
  have hdist : dist q p₀ < r := Metric.mem_ball.mp hq
  let ε : ℝ := (r - dist q p₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let ρ : ℝ := dist q p₀ + ε
  have hρ_lt : ρ < r := by dsimp [ρ, ε]; linarith
  have hK_sub : Metric.closedBall p₀ ρ ⊆ Metric.ball p₀ r :=
    Metric.closedBall_subset_ball hρ_lt
  have hK_sub_Ω : Metric.closedBall p₀ ρ ⊆ Ω := hK_sub.trans hball
  have hseg : ∀ y ∈ Metric.ball q ε, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      p₀ + t • (y - p₀) ∈ Metric.closedBall p₀ ρ := by
    intro y hy t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
    have hy' : ‖y - p₀‖ ≤ ρ := by
      calc ‖y - p₀‖ = dist y p₀ := (dist_eq_norm y p₀).symm
        _ ≤ dist y q + dist q p₀ := dist_triangle y q p₀
        _ ≤ ε + dist q p₀ := by linarith [Metric.mem_ball.mp hy]
        _ = ρ := by ring
    calc t * ‖y - p₀‖ ≤ 1 * ρ := mul_le_mul ht.2 hy' (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have hK_comp : IsCompact (Metric.closedBall p₀ ρ) := isCompact_closedBall p₀ ρ
  have hK_ne : (Metric.closedBall p₀ ρ).Nonempty :=
    ⟨p₀, Metric.mem_closedBall_self (by dsimp [ρ]; linarith [dist_nonneg (x := q) (y := p₀)])⟩
  obtain ⟨Mω, hMω⟩ : ∃ M : ℝ, ∀ x ∈ Metric.closedBall p₀ ρ, ‖ω x‖ ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := hK_comp.exists_isMaxOn hK_ne (hω_cont.mono hK_sub_Ω).norm
    exact ⟨‖ω x₀‖, fun x hx => hx₀ hx⟩
  have hMd_each : ∀ a : Fin 4, ∃ M : ℝ, ∀ x ∈ Metric.closedBall p₀ ρ, ‖dω x a‖ ≤ M := by
    intro a
    obtain ⟨x₀, _, hx₀⟩ := hK_comp.exists_isMaxOn hK_ne ((hdω_cont a).mono hK_sub_Ω).norm
    exact ⟨‖dω x₀ a‖, fun x hx => hx₀ hx⟩
  choose Md hMd using hMd_each
  let F (y : R4) (t : ℝ) : ℝ := dot4 (ω (p₀ + t • (y - p₀))) (y - p₀)
  let F' (y : R4) (t : ℝ) : R4 →L[ℝ] ℝ :=
    linForm (ω (p₀ + t • (y - p₀))) +
      ∑ a : Fin 4, ((t * (y a - p₀ a)) • dω (p₀ + t • (y - p₀)) a)
  have hF_diff : ∀ y ∈ Metric.ball q ε, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun z => F z t) (F' y t) y := by
    intro y hy t ht
    have hmem : p₀ + t • (y - p₀) ∈ Ω := hK_sub_Ω (hseg y hy t ht)
    have hline : HasFDerivAt (fun z : R4 => p₀ + t • (z - p₀))
        (t • ContinuousLinearMap.id ℝ R4) y := by
      have h1 : HasFDerivAt (fun z : R4 => z - p₀) (ContinuousLinearMap.id ℝ R4) y :=
        (hasFDerivAt_id y).sub_const p₀
      have h2 := h1.const_smul t
      simpa using h2.const_add p₀
    have hterm : ∀ a : Fin 4, HasFDerivAt
        (fun z : R4 => ω (p₀ + t • (z - p₀)) a * (z a - p₀ a))
        ((y a - p₀ a) • ((dω (p₀ + t • (y - p₀)) a).comp (t • ContinuousLinearMap.id ℝ R4)) +
          (ω (p₀ + t • (y - p₀)) a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) y := by
      intro a
      have hωa : HasFDerivAt (fun z : R4 => ω (p₀ + t • (z - p₀)) a)
          ((dω (p₀ + t • (y - p₀)) a).comp (t • ContinuousLinearMap.id ℝ R4)) y :=
        by simpa [Function.comp_def] using
          (hdω (p₀ + t • (y - p₀)) hmem a).comp y hline
      have hproj : HasFDerivAt (fun z : R4 => z a)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt
      have hza : HasFDerivAt (fun z : R4 => z a - p₀ a)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) y :=
        hproj.sub_const (p₀ a)
      have hmul := hωa.fun_mul hza
      simpa only [add_comm] using hmul
    have hsum : HasFDerivAt (fun z => ∑ a : Fin 4, ω (p₀ + t • (z - p₀)) a * (z a - p₀ a))
        (∑ a : Fin 4, ((y a - p₀ a) • ((dω (p₀ + t • (y - p₀)) a).comp (t • ContinuousLinearMap.id ℝ R4)) +
          (ω (p₀ + t • (y - p₀)) a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a)) y :=
      HasFDerivAt.fun_sum (fun a _ => hterm a)
    have hFeq : (fun z => F z t) = (fun z => ∑ a : Fin 4, ω (p₀ + t • (z - p₀)) a * (z a - p₀ a)) := by
      ext z; exact dot4_eq_sum _ _
    rw [hFeq]
    convert hsum using 1
    ext ξ
    simp only [F', linForm, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  let B : ℝ := 4 * max Mω 0 + ∑ a : Fin 4, max ρ 0 * max (Md a) 0
  have hF'_bound : ∀ y ∈ Metric.ball q ε, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' y t‖ ≤ B := by
    intro y hy t ht
    have hmem : p₀ + t • (y - p₀) ∈ Metric.closedBall p₀ ρ := hseg y hy t ht
    have hlin_le : ‖linForm (ω (p₀ + t • (y - p₀)))‖ ≤ 4 * max Mω 0 := by
      unfold linForm
      calc ‖∑ i : Fin 4, (ω (p₀ + t • (y - p₀)) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i‖
          ≤ ∑ i : Fin 4, ‖(ω (p₀ + t • (y - p₀)) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin 4, max Mω 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : |ω (p₀ + t • (y - p₀)) i| ≤ ‖ω (p₀ + t • (y - p₀))‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω (p₀ + t • (y - p₀))) i
            have h2 : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i‖ ≤ 1 := by
              apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
              intro v; rw [one_mul]; exact norm_le_pi_norm v i
            calc |ω (p₀ + t • (y - p₀)) i| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i‖
                ≤ ‖ω (p₀ + t • (y - p₀))‖ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
              _ ≤ max Mω 0 := by rw [mul_one]; exact (hMω _ hmem).trans (le_max_left _ _)
        _ = 4 * max Mω 0 := by simp
    have hsum_le : ‖∑ a : Fin 4, ((t * (y a - p₀ a)) • dω (p₀ + t • (y - p₀)) a)‖ ≤
        ∑ a : Fin 4, max ρ 0 * max (Md a) 0 := by
      calc ‖∑ a : Fin 4, ((t * (y a - p₀ a)) • dω (p₀ + t • (y - p₀)) a)‖
          ≤ ∑ a : Fin 4, ‖(t * (y a - p₀ a)) • dω (p₀ + t • (y - p₀)) a‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin 4, max ρ 0 * max (Md a) 0 := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
            have hya : |y a - p₀ a| ≤ max ρ 0 := by
              have h1 : |y a - p₀ a| ≤ ‖y - p₀‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - p₀) a
              have h2 : ‖y - p₀‖ ≤ ρ := by
                calc ‖y - p₀‖ = dist y p₀ := (dist_eq_norm y p₀).symm
                  _ ≤ dist y q + dist q p₀ := dist_triangle y q p₀
                  _ ≤ ε + dist q p₀ := by linarith [Metric.mem_ball.mp hy]
                  _ = ρ := by ring
              exact h1.trans (h2.trans (le_max_left _ _))
            have ht1 : t * |y a - p₀ a| ≤ max ρ 0 := by
              calc t * |y a - p₀ a| ≤ 1 * max ρ 0 := mul_le_mul ht.2 hya (abs_nonneg _) zero_le_one
                _ = max ρ 0 := one_mul _
            exact mul_le_mul ht1 ((hMd a _ hmem).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    exact (norm_add_le _ _).trans (add_le_add hlin_le hsum_le)
  have hF_cont : ∀ y ∈ Metric.ball q ε, ContinuousOn (fun t => F y t) (Set.Icc 0 1) := by
    intro y hy
    have hmap : ContinuousOn (fun t : ℝ => p₀ + t • (y - p₀)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hωy : ContinuousOn (fun t : ℝ => ω (p₀ + t • (y - p₀))) (Set.Icc 0 1) :=
      hω_cont.comp hmap (fun t ht => hK_sub_Ω (hseg y hy t ht))
    unfold F dot4
    have hc : ∀ i : Fin 4, ContinuousOn (fun t : ℝ => ω (p₀ + t • (y - p₀)) i) (Set.Icc 0 1) :=
      fun i => (continuous_apply i).comp_continuousOn hωy
    exact ((((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)).add
      ((hc 2).mul continuousOn_const)).add ((hc 3).mul continuousOn_const)
  have hF'_cont : ContinuousOn (fun t => F' q t) (Set.Icc 0 1) := by
    have hmap : ContinuousOn (fun t : ℝ => p₀ + t • (q - p₀)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hsub : Set.MapsTo (fun t : ℝ => p₀ + t • (q - p₀)) (Set.Icc 0 1) Ω :=
      fun t ht => hK_sub_Ω (hseg q (Metric.mem_ball_self hε) t ht)
    have hωq : ContinuousOn (fun t : ℝ => ω (p₀ + t • (q - p₀))) (Set.Icc 0 1) :=
      hω_cont.comp hmap hsub
    have hlin_c : ContinuousOn (fun t : ℝ => linForm (ω (p₀ + t • (q - p₀)))) (Set.Icc 0 1) := by
      unfold linForm
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hωq).smul continuousOn_const
    have hsum_c : ContinuousOn (fun t : ℝ => ∑ a : Fin 4, ((t * (q a - p₀ a)) • dω (p₀ + t • (q - p₀)) a))
        (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun a _ =>
        (continuousOn_id.mul continuousOn_const).smul ((hdω_cont a).comp hmap hsub)
    exact hlin_c.add hsum_c
  have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (s := Metric.ball q ε) (x₀ := q) (a := (0 : ℝ)) (b := (1 : ℝ)) (bound := fun _ => B)
    (Metric.ball_mem_nhds q hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds q hε) fun y hy =>
      ((hF_cont y hy).mono (by rw [huIoc]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        (by rw [huIoc]; exact measurableSet_Ioc))
    ((hF_cont q (Metric.mem_ball_self hε)).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_cont.mono (by rw [huIoc]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      (by rw [huIoc]; exact measurableSet_Ioc))
    (Filter.Eventually.of_forall fun t ht y hy =>
      hF'_bound y hy t (Set.Ioc_subset_Icc_self (by rwa [huIoc] at ht)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht y hy =>
      hF_diff y hy t (Set.Ioc_subset_Icc_self (by rwa [huIoc] at ht)))
  have hL_eq : (∫ t in (0 : ℝ)..1, F' q t) = linForm (ω q) := by
    apply clm_eq_of_single
    intro b
    rw [linForm_single]
    have heval : (∫ t in (0 : ℝ)..1, F' q t) (Pi.single b 1) =
        ∫ t in (0 : ℝ)..1, (F' q t) (Pi.single b 1) := by
      have hint : IntervalIntegrable (fun t => F' q t) volume (0 : ℝ) 1 :=
        hF'_cont.intervalIntegrable_of_Icc zero_le_one
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).intervalIntegral_comp_comm hint).symm
    rw [heval]
    have hftc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s * ω (p₀ + s • (q - p₀)) b) ((F' q t) (Pi.single b 1)) t := by
      intro t ht
      have hmem : p₀ + t • (q - p₀) ∈ Ω := hK_sub_Ω (hseg q (Metric.mem_ball_self hε) t ht)
      have hpath : HasDerivAt (fun s : ℝ => p₀ + s • (q - p₀)) (q - p₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (q - p₀)).const_add p₀
      have hωb : HasDerivAt (fun s : ℝ => ω (p₀ + s • (q - p₀)) b)
          (dω (p₀ + t • (q - p₀)) b (q - p₀)) t := by
        simpa [Function.comp_def] using (hdω _ hmem b).comp_hasDerivAt t hpath
      have hmul := (hasDerivAt_id' t).mul hωb
      have hval : 1 * ω (p₀ + t • (q - p₀)) b + t * (dω (p₀ + t • (q - p₀)) b) (q - p₀) =
          (F' q t) (Pi.single b 1) := by
        have hdecomp : q - p₀ = ∑ a : Fin 4, (q a - p₀ a) • Pi.single a (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        have hlin : ∀ L : R4 →L[ℝ] ℝ, L (q - p₀) = ∑ a : Fin 4, (q a - p₀ a) * L (Pi.single a 1) := fun L => by
          rw [hdecomp, map_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
        rw [hlin]
        simp [F', linForm_single, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hclosed _ hmem a b]
        ring
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hint_b : IntervalIntegrable (fun t => (F' q t) (Pi.single b 1)) volume (0 : ℝ) 1 := by
      have hc : ContinuousOn (fun t => (F' q t) (Pi.single b 1)) (Set.Icc 0 1) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).continuous.comp_continuousOn hF'_cont
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hsub_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hftc t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hint_b
    rw [hsub_val]
    simp
  simpa [pot, F, hL_eq] using hmain

private lemma potential_diff_unique
    (_Ω : Set R4) (ω : R4 → R4)
    {c₁ c₂ : R4} {r₁ r₂ : ℝ} {pot₁ pot₂ : R4 → ℝ}
    (h₁ : ∀ q ∈ Metric.ball c₁ r₁, HasFDerivAt pot₁ (linForm (ω q)) q)
    (h₂ : ∀ q ∈ Metric.ball c₂ r₂, HasFDerivAt pot₂ (linForm (ω q)) q)
    {x y : R4} (hx : x ∈ Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂)
    (hy : y ∈ Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) :
    pot₁ y - pot₁ x = pot₂ y - pot₂ x := by
  have hconv : Convex ℝ (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) :=
    (convex_ball c₁ r₁).inter (convex_ball c₂ r₂)
  have hdiff : DifferentiableOn ℝ (fun q => pot₁ q - pot₂ q) (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) :=
    fun q hq => ((h₁ q hq.1).sub (h₂ q hq.2)).differentiableAt.differentiableWithinAt
  have hopen : IsOpen (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  have hzero : ∀ q ∈ Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂,
      fderivWithin ℝ (fun z => pot₁ z - pot₂ z) (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) q = 0 := by
    intro q hq
    have hd : HasFDerivAt (fun z => pot₁ z - pot₂ z) (linForm (ω q) - linForm (ω q)) q :=
      (h₁ q hq.1).sub (h₂ q hq.2)
    rw [fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hq) hd.differentiableAt, hd.fderiv, sub_self]
  have heq := hconv.is_const_of_fderivWithin_eq_zero hdiff hzero hy hx
  linarith

private noncomputable def stepVal (Ω : Set R4) (ω : R4 → R4) (x y : R4) : ℝ := by
  classical
  exact if h : ∃ (c : R4) (r : ℝ) (pot : R4 → ℝ),
      0 < r ∧ Metric.ball c r ⊆ Ω ∧
      (∀ q ∈ Metric.ball c r, HasFDerivAt pot (linForm (ω q)) q) ∧
      x ∈ Metric.ball c r ∧ y ∈ Metric.ball c r then
    h.choose_spec.choose_spec.choose y - h.choose_spec.choose_spec.choose x
  else 0

private lemma stepVal_eq (Ω : Set R4) (ω : R4 → R4)
    {c : R4} {r : ℝ} {pot : R4 → ℝ} (hr : 0 < r) (hsub : Metric.ball c r ⊆ Ω)
    (hpot : ∀ q ∈ Metric.ball c r, HasFDerivAt pot (linForm (ω q)) q)
    {x y : R4} (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) :
    stepVal Ω ω x y = pot y - pot x := by
  classical
  have hex : ∃ (c' : R4) (r' : ℝ) (pot' : R4 → ℝ),
      0 < r' ∧ Metric.ball c' r' ⊆ Ω ∧
      (∀ q ∈ Metric.ball c' r', HasFDerivAt pot' (linForm (ω q)) q) ∧
      x ∈ Metric.ball c' r' ∧ y ∈ Metric.ball c' r' :=
    ⟨c, r, pot, hr, hsub, hpot, hx, hy⟩
  unfold stepVal
  rw [dif_pos hex]
  have hs := hex.choose_spec.choose_spec.choose_spec
  exact potential_diff_unique Ω ω hs.2.2.1 hpot ⟨hs.2.2.2.1, hx⟩ ⟨hs.2.2.2.2, hy⟩

private lemma stepVal_self (Ω : Set R4) (ω : R4 → R4) (x : R4) : stepVal Ω ω x x = 0 := by
  classical
  unfold stepVal
  split_ifs <;> simp

private noncomputable def gridFrac' (N k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg N)⟩

private noncomputable def gridSeg' (N : ℕ) (_hN : 0 < N) (k : ℕ) (hk : k < N) (t : I) : I :=
  ⟨((k : ℝ) + (t : ℝ)) / (N : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg k) t.2.1) (Nat.cast_nonneg N),
    div_le_one_of_le₀
      (by
        have h1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
        linarith [t.2.2])
      (Nat.cast_nonneg N)⟩

private noncomputable def pathSum (Ω : Set R4) (ω : R4 → R4) {a b : Ω}
    (γ : Path a b) (N : ℕ) : ℝ :=
  ∑ k : Fin N,
    stepVal Ω ω (γ (gridFrac' N k.1 k.2.le)).1 (γ (gridFrac' N (k.1 + 1) k.2)).1

private def IsFine1D (Ω : Set R4) (ω : R4 → R4) {a b : Ω} (γ : Path a b) (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ k (hk : k < N), ∃ (c : R4) (r : ℝ) (pot : R4 → ℝ),
    0 < r ∧ Metric.ball c r ⊆ Ω ∧
    (∀ q ∈ Metric.ball c r, HasFDerivAt pot (linForm (ω q)) q) ∧
    ∀ t : I, (γ (gridSeg' N hN k hk t)).1 ∈ Metric.ball c r

private lemma exists_fine_1d (Ω : Set R4) (ω : R4 → R4)
    (hlocal : ∀ p ∈ Ω, ∃ r > 0, Metric.ball p r ⊆ Ω ∧
      ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p r, HasFDerivAt pot (linForm (ω q)) q)
    {a b : Ω} (γ : Path a b) :
    ∃ (N : ℕ) (hN : 0 < N), IsFine1D Ω ω γ N hN := by
  let rad (p : Ω) : ℝ := (hlocal p.1 p.2).choose
  have hrad_pos : ∀ p : Ω, 0 < rad p := fun p => (hlocal p.1 p.2).choose_spec.1
  have hrad_sub : ∀ p : Ω, Metric.ball p.1 (rad p) ⊆ Ω := fun p => (hlocal p.1 p.2).choose_spec.2.1
  have hcov : (Set.univ : Set I) ⊆ ⋃ p : Ω, (fun t => (γ t).1) ⁻¹' Metric.ball p.1 (rad p) := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨γ t, Metric.mem_ball_self (hrad_pos (γ t))⟩
  have hopen : ∀ p : Ω, IsOpen ((fun t => (γ t).1) ⁻¹' Metric.ball p.1 (rad p)) := fun p =>
    Metric.isOpen_ball.preimage (continuous_subtype_val.comp γ.continuous)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨N, hN, fun k hk => ?_⟩
  have hinv : 1 / (N : ℝ) < δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / δ) : ℝ) + 1 = (N : ℝ) := by simp [N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    have h3 : 2 / δ < (N : ℝ) := by linarith
    have h4 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h3
    linarith
  obtain ⟨p, hp⟩ := hleb (gridFrac' N k hk.le) (Set.mem_univ _)
  obtain ⟨pot, hpot⟩ := (hlocal p.1 p.2).choose_spec.2.2
  refine ⟨p.1, rad p, pot, hrad_pos p, hrad_sub p, hpot, fun t => hp ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have hsub : (gridSeg' N hN k hk t : ℝ) - (gridFrac' N k hk.le : ℝ) = (t : ℝ) / (N : ℝ) := by
    simp only [gridSeg', gridFrac']; ring
  rw [hsub, abs_of_nonneg (div_nonneg t.2.1 (Nat.cast_nonneg N))]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.2.2 (Nat.cast_nonneg N)) hinv

private lemma pathSum_refine (Ω : Set R4) (ω : R4 → R4) {a b : Ω}
    (γ : Path a b) (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hf : IsFine1D Ω ω γ N hN) :
    pathSum Ω ω γ (N * M) = pathSum Ω ω γ N := by
  unfold pathSum
  have hsplit : ∀ k : Fin N,
      ∑ j : Fin M,
        stepVal Ω ω
          (γ (gridFrac' (N * M) (k.1 * M + j.1) (by nlinarith [k.2, j.2]))).1
          (γ (gridFrac' (N * M) (k.1 * M + j.1 + 1) (by nlinarith [k.2, j.2]))).1 =
      stepVal Ω ω (γ (gridFrac' N k.1 k.2.le)).1 (γ (gridFrac' N (k.1 + 1) k.2)).1 := by
    intro k
    obtain ⟨c, r, pot, hr, hsub, hpot, hball⟩ := hf k.1 k.2
    have hpt_mem : ∀ j (hj : j ≤ M),
        (γ (gridFrac' (N * M) (k.1 * M + j) (by nlinarith [k.2]))).1 ∈ Metric.ball c r := by
      intro j hj
      let t : I := ⟨(j : ℝ) / M, div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg M),
        div_le_one_of_le₀ (Nat.cast_le.mpr hj) (Nat.cast_nonneg M)⟩
      have heq : gridFrac' (N * M) (k.1 * M + j) (by nlinarith [k.2]) = gridSeg' N hN k.1 k.2 t := by
        apply Subtype.ext
        simp only [gridFrac', gridSeg', t, Nat.cast_add, Nat.cast_mul]
        have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hM', hN']
      rw [heq]; exact hball t
    have hterm : ∀ j : Fin M,
        stepVal Ω ω
          (γ (gridFrac' (N * M) (k.1 * M + j.1) (by nlinarith [k.2, j.2]))).1
          (γ (gridFrac' (N * M) (k.1 * M + j.1 + 1) (by nlinarith [k.2, j.2]))).1 =
        pot (γ (gridFrac' (N * M) (k.1 * M + (j.1 + 1)) (by nlinarith [k.2, j.2]))).1 -
        pot (γ (gridFrac' (N * M) (k.1 * M + j.1) (by nlinarith [k.2, j.2]))).1 := fun j =>
      stepVal_eq Ω ω hr hsub hpot (hpt_mem j.1 j.2.le) (hpt_mem (j.1 + 1) j.2)
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    have htele : ∀ m (hm : m ≤ M),
        ∑ j : Fin m,
          (pot (γ (gridFrac' (N * M) (k.1 * M + (j.1 + 1)) (by nlinarith [k.2, j.2]))).1 -
           pot (γ (gridFrac' (N * M) (k.1 * M + j.1) (by nlinarith [k.2, j.2]))).1) =
        pot (γ (gridFrac' (N * M) (k.1 * M + m) (by nlinarith [k.2]))).1 -
        pot (γ (gridFrac' (N * M) (k.1 * M) (by nlinarith [k.2]))).1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihm (Nat.le_of_succ_le hm)]
        ring
    rw [htele M le_rfl]
    have h0 : gridFrac' (N * M) (k.1 * M) (by nlinarith [k.2]) = gridFrac' N k.1 k.2.le := by
      apply Subtype.ext; simp only [gridFrac', Nat.cast_mul]
      exact mul_div_mul_right (k.1 : ℝ) (N : ℝ) (Nat.cast_ne_zero.mpr hM.ne')
    have h1 : gridFrac' (N * M) (k.1 * M + M) (by nlinarith [k.2]) = gridFrac' N (k.1 + 1) k.2 := by
      apply Subtype.ext; simp only [gridFrac', Nat.cast_add, Nat.cast_mul]
      have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hM', hN']; ring
    have hpt0 : (γ (gridFrac' (N * M) (k.1 * M) (by nlinarith [k.2]))).1 ∈ Metric.ball c r := by
      simpa only [Nat.add_zero] using hpt_mem 0 (Nat.zero_le M)
    rw [← stepVal_eq Ω ω hr hsub hpot hpt0 (hpt_mem M le_rfl), h0, h1]
  have hreindex :
      ∑ i : Fin (N * M),
        stepVal Ω ω (γ (gridFrac' (N * M) i.1 i.2.le)).1 (γ (gridFrac' (N * M) (i.1 + 1) i.2)).1 =
      ∑ k : Fin N, ∑ j : Fin M,
        stepVal Ω ω
          (γ (gridFrac' (N * M) (k.1 * M + j.1) (by nlinarith [k.2, j.2]))).1
          (γ (gridFrac' (N * M) (k.1 * M + j.1 + 1) (by nlinarith [k.2, j.2]))).1 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finProdFinEquiv.symm) _ _ fun i => ?_
    have heq : (finProdFinEquiv.symm i).1.1 * M + (finProdFinEquiv.symm i).2.1 = i.1 := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
      change (finProdFinEquiv.symm i).2.1 + M * (finProdFinEquiv.symm i).1.1 = i.1 at h
      nlinarith
    have heq1 : (finProdFinEquiv.symm i).1.1 * M + (finProdFinEquiv.symm i).2.1 + 1 = i.1 + 1 := by
      omega
    have g0 : gridFrac' (N * M) i.1 i.2.le =
        gridFrac' (N * M) ((finProdFinEquiv.symm i).1.1 * M + (finProdFinEquiv.symm i).2.1)
          (by nlinarith [(finProdFinEquiv.symm i).1.2, (finProdFinEquiv.symm i).2.2]) := by
      apply Subtype.ext; dsimp [gridFrac']; rw [heq]
    have g1 : gridFrac' (N * M) (i.1 + 1) i.2 =
        gridFrac' (N * M) ((finProdFinEquiv.symm i).1.1 * M + (finProdFinEquiv.symm i).2.1 + 1)
          (by nlinarith [(finProdFinEquiv.symm i).1.2, (finProdFinEquiv.symm i).2.2]) := by
      apply Subtype.ext; dsimp [gridFrac']; rw [heq1]
    rw [g0, g1]
  rw [hreindex]
  exact Finset.sum_congr rfl fun k _ => hsplit k

private lemma path_extend_coe {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) (u : I) :
    γ.extend (u : ℝ) = γ u := by
  simp [Path.extend, Set.IccExtend_of_mem zero_le_one γ u.2]

private theorem locally_exact_hom
    (Ω : Set R4) (ω : R4 → R4)
    (hlocal : ∀ p ∈ Ω, ∃ r > 0, Metric.ball p r ⊆ Ω ∧
      ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p r, HasFDerivAt pot (linForm (ω q)) q)
    (a₀ : Ω) :
    ∃ Φ : FundamentalGroup Ω a₀ →* Multiplicative ℝ,
      ∀ (μ : Path a₀ a₀) (μf μ' : ℝ → R4),
        (∀ t : I, (μ t).1 = μf t) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 4, HasDerivAt (fun s => μf s k) (μ' t k) t) →
        ContinuousOn (fun t => dot4 (ω (μf t)) (μ' t)) (Set.Icc 0 1) →
        Multiplicative.toAdd (Φ (Path.Homotopic.Quotient.mk μ)) =
          ∫ t in (0 : ℝ)..1, dot4 (ω (μf t)) (μ' t) := by
  have hpathSum_eq : ∀ {a b : Ω} (γ : Path a b) (N₁ : ℕ) (hN₁ : 0 < N₁) (N₂ : ℕ) (hN₂ : 0 < N₂),
      IsFine1D Ω ω γ N₁ hN₁ → IsFine1D Ω ω γ N₂ hN₂ →
      pathSum Ω ω γ N₁ = pathSum Ω ω γ N₂ := by
    intro a b γ N₁ hN₁ N₂ hN₂ hf₁ hf₂
    rw [← pathSum_refine Ω ω γ N₁ N₂ hN₁ hN₂ hf₁, ← pathSum_refine Ω ω γ N₂ N₁ hN₂ hN₁ hf₂,
        Nat.mul_comm]
  let lineInt (γ : Path a₀ a₀) : ℝ :=
    pathSum Ω ω γ (exists_fine_1d Ω ω hlocal γ).choose
  have lineInt_eq : ∀ (γ : Path a₀ a₀) (N : ℕ) (hN : 0 < N),
      IsFine1D Ω ω γ N hN → lineInt γ = pathSum Ω ω γ N := fun γ N hN hf =>
    hpathSum_eq γ _ (exists_fine_1d Ω ω hlocal γ).choose_spec.choose N hN
      (exists_fine_1d Ω ω hlocal γ).choose_spec.choose_spec hf
  have lineInt_homotopic : ∀ {γ₀ γ₁ : Path a₀ a₀}, γ₀.Homotopic γ₁ → lineInt γ₀ = lineInt γ₁ := by
    intro γ₀ γ₁ ⟨H⟩
    let rad (p : Ω) : ℝ := (hlocal p.1 p.2).choose
    have hrad_pos : ∀ p : Ω, 0 < rad p := fun p => (hlocal p.1 p.2).choose_spec.1
    have hrad_sub : ∀ p : Ω, Metric.ball p.1 (rad p) ⊆ Ω := fun p => (hlocal p.1 p.2).choose_spec.2.1
    have hcov : (Set.univ : Set (I × I)) ⊆ ⋃ p : Ω, (fun st => (H st).1) ⁻¹' Metric.ball p.1 (rad p) := by
      intro st _; exact Set.mem_iUnion.mpr ⟨H st, Metric.mem_ball_self (hrad_pos (H st))⟩
    have hopen : ∀ p : Ω, IsOpen ((fun st => (H st).1) ⁻¹' Metric.ball p.1 (rad p)) := fun p =>
      Metric.isOpen_ball.preimage (continuous_subtype_val.comp H.continuous)
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
    let N : ℕ := Nat.ceil (2 / δ) + 1
    have hN : 0 < N := Nat.succ_pos _
    have hinv : 1 / (N : ℝ) < δ := by
      have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / δ) : ℝ) + 1 = (N : ℝ) := by simp [N]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_lt_iff₀ hNpos]
      have h3 : 2 / δ < (N : ℝ) := by linarith
      have h4 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h3
      linarith
    have hsq : ∀ (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N),
        ∃ (c : R4) (r : ℝ) (pot : R4 → ℝ),
          0 < r ∧ Metric.ball c r ⊆ Ω ∧
          (∀ q ∈ Metric.ball c r, HasFDerivAt pot (linForm (ω q)) q) ∧
          ∀ u v : I, (H (gridSeg' N hN j hj v, gridSeg' N hN i hi u)).1 ∈ Metric.ball c r := by
      intro i hi j hj
      obtain ⟨p, hp⟩ := hleb (gridFrac' N j hj.le, gridFrac' N i hi.le) (Set.mem_univ _)
      obtain ⟨pot, hpot⟩ := (hlocal p.1 p.2).choose_spec.2.2
      refine ⟨p.1, rad p, pot, hrad_pos p, hrad_sub p, hpot, fun u v => hp ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : (gridSeg' N hN j hj v : ℝ) - (gridFrac' N j hj.le : ℝ) = (v : ℝ) / (N : ℝ) := by
          simp only [gridSeg', gridFrac']; ring
        rw [hsub, abs_of_nonneg (div_nonneg v.2.1 (Nat.cast_nonneg N))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right v.2.2 (Nat.cast_nonneg N)) hinv
      · rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : (gridSeg' N hN i hi u : ℝ) - (gridFrac' N i hi.le : ℝ) = (u : ℝ) / (N : ℝ) := by
          simp only [gridSeg', gridFrac']; ring
        rw [hsub, abs_of_nonneg (div_nonneg u.2.1 (Nat.cast_nonneg N))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right u.2.2 (Nat.cast_nonneg N)) hinv
    have hf0 : IsFine1D Ω ω γ₀ N hN := fun i hi => by
      obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hsq i hi 0 hN
      refine ⟨c, r, pot, hr, hsub, hpot, fun u => ?_⟩
      have := hb u 0
      have h0 : gridSeg' N hN 0 hN 0 = 0 := by apply Subtype.ext; simp [gridSeg']
      rw [h0, H.apply_zero] at this; exact this
    have hf1 : IsFine1D Ω ω γ₁ N hN := fun i hi => by
      obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hsq i hi (N - 1) (Nat.sub_lt hN Nat.one_pos)
      refine ⟨c, r, pot, hr, hsub, hpot, fun u => ?_⟩
      have := hb u 1
      have h1 : gridSeg' N hN (N - 1) (Nat.sub_lt hN Nat.one_pos) 1 = 1 := by
        apply Subtype.ext; simp only [gridSeg', Set.Icc.coe_one]
        have : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (show N - 1 + 1 = N by omega)
        rw [this, div_self (Nat.cast_ne_zero (R := ℝ) |>.mpr hN.ne')]
      rw [h1, H.apply_one] at this; exact this
    rw [lineInt_eq γ₀ N hN hf0, lineInt_eq γ₁ N hN hf1]
    let pt (j i : ℕ) (hj : j ≤ N) (hi : i ≤ N) : R4 := (H (gridFrac' N j hj, gridFrac' N i hi)).1
    let rowSum (j : ℕ) (hj : j ≤ N) : ℝ :=
      ∑ i : Fin N, stepVal Ω ω (pt j i.1 hj i.2.le) (pt j (i.1 + 1) hj i.2)
    have hrow_step : ∀ j (hj : j < N), rowSum j hj.le = rowSum (j + 1) hj := by
      intro j hj
      have hsq_eq : ∀ i : Fin N,
          stepVal Ω ω (pt j i.1 hj.le i.2.le) (pt j (i.1 + 1) hj.le i.2) -
          stepVal Ω ω (pt (j + 1) i.1 hj i.2.le) (pt (j + 1) (i.1 + 1) hj i.2) =
          stepVal Ω ω (pt j i.1 hj.le i.2.le) (pt (j + 1) i.1 hj i.2.le) -
          stepVal Ω ω (pt j (i.1 + 1) hj.le i.2) (pt (j + 1) (i.1 + 1) hj i.2) := by
        intro i
        obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hsq i.1 i.2 j hj
        have hbl : pt j i.1 hj.le i.2.le ∈ Metric.ball c r := by
          have := hb 0 0
          have e1 : gridSeg' N hN j hj 0 = gridFrac' N j hj.le := by apply Subtype.ext; simp [gridSeg', gridFrac']
          have e2 : gridSeg' N hN i.1 i.2 0 = gridFrac' N i.1 i.2.le := by apply Subtype.ext; simp [gridSeg', gridFrac']
          rwa [e1, e2] at this
        have hbr : pt j (i.1 + 1) hj.le i.2 ∈ Metric.ball c r := by
          have := hb 1 0
          have e1 : gridSeg' N hN j hj 0 = gridFrac' N j hj.le := by apply Subtype.ext; simp [gridSeg', gridFrac']
          have e2 : gridSeg' N hN i.1 i.2 1 = gridFrac' N (i.1 + 1) i.2 := by apply Subtype.ext; simp [gridSeg', gridFrac']
          rwa [e1, e2] at this
        have htl : pt (j + 1) i.1 hj i.2.le ∈ Metric.ball c r := by
          have := hb 0 1
          have e1 : gridSeg' N hN j hj 1 = gridFrac' N (j + 1) hj := by apply Subtype.ext; simp [gridSeg', gridFrac']
          have e2 : gridSeg' N hN i.1 i.2 0 = gridFrac' N i.1 i.2.le := by apply Subtype.ext; simp [gridSeg', gridFrac']
          rwa [e1, e2] at this
        have htr : pt (j + 1) (i.1 + 1) hj i.2 ∈ Metric.ball c r := by
          have := hb 1 1
          have e1 : gridSeg' N hN j hj 1 = gridFrac' N (j + 1) hj := by apply Subtype.ext; simp [gridSeg', gridFrac']
          have e2 : gridSeg' N hN i.1 i.2 1 = gridFrac' N (i.1 + 1) i.2 := by apply Subtype.ext; simp [gridSeg', gridFrac']
          rwa [e1, e2] at this
        rw [stepVal_eq Ω ω hr hsub hpot hbl hbr, stepVal_eq Ω ω hr hsub hpot htl htr,
            stepVal_eq Ω ω hr hsub hpot hbl htl, stepVal_eq Ω ω hr hsub hpot hbr htr]
        ring
      have hdiff : rowSum j hj.le - rowSum (j + 1) hj = 0 := by
        dsimp [rowSum]
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hsq_eq i)]
        have htele : ∀ m (hm : m ≤ N),
            ∑ i : Fin m,
              (stepVal Ω ω (pt j i.1 hj.le (i.2.le.trans hm)) (pt (j + 1) i.1 hj (i.2.le.trans hm)) -
               stepVal Ω ω (pt j (i.1 + 1) hj.le (lt_of_lt_of_le i.2 hm)) (pt (j + 1) (i.1 + 1) hj (lt_of_lt_of_le i.2 hm))) =
            stepVal Ω ω (pt j 0 hj.le (Nat.zero_le N)) (pt (j + 1) 0 hj (Nat.zero_le N)) -
            stepVal Ω ω (pt j m hj.le hm) (pt (j + 1) m hj hm) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm (Nat.le_of_succ_le hm)]
            ring
        rw [htele N le_rfl]
        have hleft : pt j 0 hj.le (Nat.zero_le N) = a₀.1 ∧ pt (j + 1) 0 hj (Nat.zero_le N) = a₀.1 := by
          have e0 : gridFrac' N 0 (Nat.zero_le N) = 0 := by apply Subtype.ext; simp [gridFrac']
          constructor <;> (dsimp [pt]; rw [e0]; exact congrArg Subtype.val ((H.prop' _ 0 (Or.inl rfl)).trans γ₀.source))
        have hright : pt j N hj.le le_rfl = a₀.1 ∧ pt (j + 1) N hj le_rfl = a₀.1 := by
          have e1 : gridFrac' N N le_rfl = 1 := by
            apply Subtype.ext; simp [gridFrac', hN.ne']
          constructor <;> (dsimp [pt]; rw [e1]; exact congrArg Subtype.val ((H.prop' _ 1 (Or.inr rfl)).trans γ₀.target))
        rw [hleft.1, hleft.2, hright.1, hright.2, stepVal_self, sub_self]
      linarith
    have hrow_all : ∀ j (hj : j ≤ N), rowSum 0 (Nat.zero_le N) = rowSum j hj := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hrow_step j hj)
    have h0N := hrow_all N le_rfl
    have hr0 : rowSum 0 (Nat.zero_le N) = pathSum Ω ω γ₀ N := by
      dsimp [rowSum, pathSum, pt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e0 : gridFrac' N 0 (Nat.zero_le N) = 0 := by apply Subtype.ext; simp [gridFrac']
      rw [e0, H.apply_zero, H.apply_zero]; rfl
    have hrN : rowSum N le_rfl = pathSum Ω ω γ₁ N := by
      dsimp [rowSum, pathSum, pt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : gridFrac' N N le_rfl = 1 := by
        apply Subtype.ext; simp [gridFrac', hN.ne']
      rw [e1, H.apply_one, H.apply_one]; rfl
    rw [← hr0, ← hrN, h0N]
  have lineInt_trans : ∀ γ₁ γ₂ : Path a₀ a₀, lineInt (γ₁.trans γ₂) = lineInt γ₁ + lineInt γ₂ := by
    intro γ₁ γ₂
    obtain ⟨N₁, hN₁, hf₁⟩ := exists_fine_1d Ω ω hlocal γ₁
    obtain ⟨N₂, hN₂, hf₂⟩ := exists_fine_1d Ω ω hlocal γ₂
    let N := N₁ * N₂
    have hN : 0 < N := Nat.mul_pos hN₁ hN₂
    have h2N : 0 < N + N := by omega
    have hf1N : IsFine1D Ω ω γ₁ N hN := fun k hk => by
      let q := k / N₂; have hq : q < N₁ := (Nat.div_lt_iff_lt_mul hN₂).mpr hk
      let r := k % N₂; have hr : r < N₂ := Nat.mod_lt k hN₂
      have hk_eq : k = q * N₂ + r := by
        have hdm := Nat.div_add_mod k N₂
        dsimp [q, r]; linarith
      obtain ⟨c, rad, pot, hrad, hsub, hpot, hb⟩ := hf₁ q hq
      refine ⟨c, rad, pot, hrad, hsub, hpot, fun t => ?_⟩
      let t' : I := ⟨((r : ℝ) + t) / N₂, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg N₂),
        div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ N₂ := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg N₂)⟩
      have hseg : gridSeg' N hN k hk t = gridSeg' N₁ hN₁ q hq t' := by
        apply Subtype.ext; simp only [gridSeg', t', N, hk_eq, Nat.cast_add, Nat.cast_mul]
        have h1' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
        have h2' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
        field_simp [h1', h2']; ring
      rw [hseg]; exact hb t'
    have hf2N : IsFine1D Ω ω γ₂ N hN := fun k hk => by
      have hk' : k < N₂ * N₁ := by simpa [N, Nat.mul_comm] using hk
      let q := k / N₁; have hq : q < N₂ := (Nat.div_lt_iff_lt_mul hN₁).mpr hk'
      let r := k % N₁; have hr : r < N₁ := Nat.mod_lt k hN₁
      have hk_eq : k = q * N₁ + r := by
        have hdm := Nat.div_add_mod k N₁
        dsimp [q, r]; linarith
      obtain ⟨c, rad, pot, hrad, hsub, hpot, hb⟩ := hf₂ q hq
      refine ⟨c, rad, pot, hrad, hsub, hpot, fun t => ?_⟩
      let t' : I := ⟨((r : ℝ) + t) / N₁, div_nonneg (add_nonneg (Nat.cast_nonneg r) t.2.1) (Nat.cast_nonneg N₁),
        div_le_one_of_le₀ (by have : (r : ℝ) + 1 ≤ N₁ := (by exact_mod_cast Nat.succ_le_of_lt hr); linarith [t.2.2]) (Nat.cast_nonneg N₁)⟩
      have hseg : gridSeg' N hN k hk t = gridSeg' N₂ hN₂ q hq t' := by
        apply Subtype.ext; simp only [gridSeg', t', N, hk_eq, Nat.cast_add, Nat.cast_mul]
        have h1' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
        have h2' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
        field_simp [h1', h2']; ring
      rw [hseg]; exact hb t'
    have hsub1 : ∀ k (hk : k < N) t, (γ₁.trans γ₂) (gridSeg' (N + N) h2N k (by omega) t) = γ₁ (gridSeg' N hN k hk t) := by
      intro k hk t; dsimp [Path.trans]
      have hle : ((gridSeg' (N + N) h2N k (by omega) t : ℝ)) ≤ 1 / 2 := by
        simp only [gridSeg', Nat.cast_add]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [t.2.2]
      rw [if_pos hle]
      have h2t : 2 * (gridSeg' (N + N) h2N k (by omega) t : ℝ) = (gridSeg' N hN k hk t : ℝ) := by
        simp only [gridSeg', Nat.cast_add]
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN']; ring
      rw [h2t, path_extend_coe]
    have hsub2 : ∀ k (hk : k < N) t, (γ₁.trans γ₂) (gridSeg' (N + N) h2N (N + k) (by omega) t) = γ₂ (gridSeg' N hN k hk t) := by
      intro k hk t; dsimp [Path.trans]
      by_cases hle : ((gridSeg' (N + N) h2N (N + k) (by omega) t : ℝ)) ≤ 1 / 2
      · have h0 : k = 0 ∧ (t : ℝ) = 0 := by
          simp only [gridSeg', Nat.cast_add] at hle
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have ht0' : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hle
          exact ⟨(Nat.cast_eq_zero (R := ℝ)).mp (by linarith), by linarith⟩
        rw [if_pos hle]
        have h2t : 2 * (gridSeg' (N + N) h2N (N + k) (by omega) t : ℝ) = 1 := by
          simp only [gridSeg', h0.1, h0.2, Nat.cast_add, add_zero]
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN']; ring
        have h0s : gridSeg' N hN k hk t = 0 := by apply Subtype.ext; simp [gridSeg', h0.1, h0.2]
        rw [h2t, Path.extend_one, h0s, γ₂.source]
      · rw [if_neg hle]
        have h2t : 2 * (gridSeg' (N + N) h2N (N + k) (by omega) t : ℝ) - 1 = (gridSeg' N hN k hk t : ℝ) := by
          simp only [gridSeg', Nat.cast_add]
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN']; ring
        rw [h2t, path_extend_coe]
    have hf12 : IsFine1D Ω ω (γ₁.trans γ₂) (N + N) h2N := fun k hk => by
      by_cases hlt : k < N
      · obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hf1N k hlt
        exact ⟨c, r, pot, hr, hsub, hpot, fun t => by rw [hsub1 k hlt t]; exact hb t⟩
      · obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hf2N (k - N) (by omega)
        refine ⟨c, r, pot, hr, hsub, hpot, fun t => ?_⟩
        have hk' : k = N + (k - N) := by omega
        have heq : gridSeg' (N + N) h2N k hk t = gridSeg' (N + N) h2N (N + (k - N)) (by omega) t := by
          apply Subtype.ext; simp [gridSeg', ← hk']
        rw [heq, hsub2 (k - N) (by omega) t]; exact hb t
    rw [lineInt_eq (γ₁.trans γ₂) (N + N) h2N hf12, lineInt_eq γ₁ N hN hf1N, lineInt_eq γ₂ N hN hf2N]
    unfold pathSum
    rw [Fin.sum_univ_add]
    have g0 : ∀ D (hD : 0 < D) i (hi : i < D), gridSeg' D hD i hi 0 = gridFrac' D i hi.le :=
      fun _ _ _ _ => Subtype.ext (by simp [gridSeg', gridFrac'])
    have g1 : ∀ D (hD : 0 < D) i (hi : i < D), gridSeg' D hD i hi 1 = gridFrac' D (i + 1) hi :=
      fun _ _ _ _ => Subtype.ext (by simp [gridSeg', gridFrac'])
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have e0 := hsub1 k.1 k.2 0; rw [g0, g0] at e0
      have e1 := hsub1 k.1 k.2 1; rw [g1, g1] at e1
      simp only [Fin.val_castAdd]
      rw [e0, e1]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have e0 := hsub2 k.1 k.2 0; rw [g0, g0] at e0
      have e1 := hsub2 k.1 k.2 1; rw [g1, g1] at e1
      simp only [Fin.val_natAdd]
      rw [e0, e1]
  let Φ : FundamentalGroup Ω a₀ →* Multiplicative ℝ :=
    { toFun := Quotient.lift (fun γ => Multiplicative.ofAdd (lineInt γ))
        (fun _ _ h => congrArg Multiplicative.ofAdd (lineInt_homotopic h))
      map_one' := by
        change Multiplicative.ofAdd (lineInt (Path.refl a₀)) = Multiplicative.ofAdd (0 : ℝ)
        congr 1
        obtain ⟨r, hr, hsub, pot, hpot⟩ := hlocal a₀.1 a₀.2
        rw [lineInt_eq (Path.refl a₀) 1 Nat.one_pos (fun _ _ => ⟨a₀.1, r, pot, hr, hsub, hpot, fun _ => Metric.mem_ball_self hr⟩)]
        simp [pathSum, stepVal_self]
      map_mul' := fun x y => by
        induction x, y using Path.Homotopic.Quotient.ind₂ with
        | mk p q =>
          change Multiplicative.ofAdd (lineInt (q.trans p)) =
            Multiplicative.ofAdd (lineInt p) * Multiplicative.ofAdd (lineInt q)
          rw [lineInt_trans q p, ← ofAdd_add, add_comm] }
  refine ⟨Φ, fun μ μf μ' hμ hderiv hcont => ?_⟩
  change lineInt μ = ∫ t in (0 : ℝ)..1, dot4 (ω (μf t)) (μ' t)
  obtain ⟨N, hN, hf⟩ := exists_fine_1d Ω ω hlocal μ
  rw [lineInt_eq μ N hN hf]
  unfold pathSum
  have hpiece : ∀ k : Fin N,
      stepVal Ω ω (μ (gridFrac' N k.1 k.2.le)).1 (μ (gridFrac' N (k.1 + 1) k.2)).1 =
      ∫ t in ((k.1 : ℝ) / N)..(((k.1 + 1 : ℕ) : ℝ) / N), dot4 (ω (μf t)) (μ' t) := by
    intro k
    obtain ⟨c, r, pot, hr, hsub, hpot, hb⟩ := hf k.1 k.2
    have hmem_Icc : ∀ t ∈ Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N), μf t ∈ Metric.ball c r := by
      intro t ht
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let s : I := ⟨t * N - k.1,
        by have := (div_le_iff₀ hNpos).mp ht.1; linarith,
        by have := (le_div_iff₀ hNpos).mp ht.2; push_cast at this; linarith⟩
      have hseg : (gridSeg' N hN k.1 k.2 s : ℝ) = t := by
        simp [gridSeg', s, div_eq_iff hNpos.ne']
      have hb' := hb s
      rw [hμ (gridSeg' N hN k.1 k.2 s), hseg] at hb'
      exact hb'
    have h0 : (μ (gridFrac' N k.1 k.2.le)).1 = μf ((k.1 : ℝ) / N) := hμ (gridFrac' N k.1 k.2.le)
    have h1 : (μ (gridFrac' N (k.1 + 1) k.2)).1 = μf (((k.1 + 1 : ℕ) : ℝ) / N) := hμ (gridFrac' N (k.1 + 1) k.2)
    have hle : (k.1 : ℝ) / N ≤ ((k.1 + 1 : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
    rw [h0, h1, stepVal_eq Ω ω hr hsub hpot
      (hmem_Icc _ ⟨le_rfl, hle⟩) (hmem_Icc _ ⟨hle, le_rfl⟩)]
    have hftc : ∀ t ∈ Set.uIcc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N),
        HasDerivAt (fun s => pot (μf s)) (dot4 (ω (μf t)) (μ' t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (div_nonneg (Nat.cast_nonneg k.1) (Nat.cast_nonneg N)) ht.1,
         le_trans ht.2 (div_le_one_of_le₀ (Nat.cast_le.mpr k.2) (Nat.cast_nonneg N))⟩
      have hμ_d : HasDerivAt μf (μ' t) t := hasDerivAt_pi.mpr (hderiv t ht01)
      have hcomp := (hpot (μf t) (hmem_Icc t ht)).comp_hasDerivAt t hμ_d
      rw [linForm_apply] at hcomp
      exact hcomp
    have hint : IntervalIntegrable (fun t => dot4 (ω (μf t)) (μ' t)) volume
        ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N) := by
      have hsubI : Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
        ⟨le_trans (div_nonneg (Nat.cast_nonneg k.1) (Nat.cast_nonneg N)) ht.1,
         le_trans ht.2 (div_le_one_of_le₀ (Nat.cast_le.mpr k.2) (Nat.cast_nonneg N))⟩
      exact (hcont.mono hsubI).intervalIntegrable_of_Icc hle
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint).symm
  rw [Finset.sum_congr rfl fun k _ => hpiece k, Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∫ t in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), dot4 (ω (μf t)) (μ' t))]
  have hint_all : ∀ k < N,
      IntervalIntegrable (fun t => dot4 (ω (μf t)) (μ' t)) volume
        ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) := by
    intro k hk
    have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
    have hsubI : Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
      ⟨le_trans (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) ht.1,
       le_trans ht.2 (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg N))⟩
    exact (hcont.mono hsubI).intervalIntegrable_of_Icc hle
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t => dot4 (ω (μf t)) (μ' t)) (a := fun k : ℕ => (k : ℝ) / N) hint_all
  rw [hsum]
  simp [div_self (Nat.cast_ne_zero (R := ℝ) |>.mpr hN.ne')]

end OMA.Mo404719LineInt

namespace OMA.Mo404719Gauss

open Set Filter Topology MeasureTheory unitInterval OMA.Mo404719Shared

/- ============================================================================
   PART 3A: Algebraic Core & 2D Integrability
   ============================================================================ -/

private def normSq (q : R4) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

private lemma normSq_nonneg (q : R4) : 0 ≤ normSq q := by
  unfold normSq; positivity

private lemma normSq_pos_iff (q : R4) : 0 < normSq q ↔ q ≠ 0 := by
  constructor
  · intro h hq; subst hq; simp [normSq] at h
  · intro hq
    have : ∃ i : Fin 4, q i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq (funext hall)
    obtain ⟨i, hi⟩ := this
    fin_cases i <;>
      · dsimp at hi
        unfold normSq
        nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]

private def det4 (a b c d : R4) : ℝ :=
  (a 0 * b 1 - a 1 * b 0) * (c 2 * d 3 - c 3 * d 2) -
  (a 0 * b 2 - a 2 * b 0) * (c 1 * d 3 - c 3 * d 1) +
  (a 0 * b 3 - a 3 * b 0) * (c 1 * d 2 - c 2 * d 1) +
  (a 1 * b 2 - a 2 * b 1) * (c 0 * d 3 - c 3 * d 0) -
  (a 1 * b 3 - a 3 * b 1) * (c 0 * d 2 - c 2 * d 0) +
  (a 2 * b 3 - a 3 * b 2) * (c 0 * d 1 - c 1 * d 0)

private noncomputable def ker4 (q a b c : R4) : ℝ :=
  det4 q a b c / (normSq q) ^ 2

private def ker4Num (q a b c dq da db dc : R4) : ℝ :=
  (det4 dq a b c + det4 q da b c + det4 q a db c + det4 q a b dc) * normSq q -
    4 * dot4 q dq * det4 q a b c

private noncomputable def dker4 (q a b c dq da db dc : R4) : ℝ :=
  ker4Num q a b c dq da db dc / (normSq q) ^ 3

private lemma hasDerivAt_det4 {a b c d : ℝ → R4} {da db dc dd : R4} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (da i) t)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (db i) t)
    (hc : ∀ i, HasDerivAt (fun s => c s i) (dc i) t)
    (hd : ∀ i, HasDerivAt (fun s => d s i) (dd i) t) :
    HasDerivAt (fun s => det4 (a s) (b s) (c s) (d s))
      (det4 da (b t) (c t) (d t) + det4 (a t) db (c t) (d t) +
       det4 (a t) (b t) dc (d t) + det4 (a t) (b t) (c t) dd) t := by
  unfold det4
  have m2 : ∀ {f g p q : ℝ → ℝ} {df dg dp dq : ℝ},
      HasDerivAt f df t → HasDerivAt g dg t →
      HasDerivAt p dp t → HasDerivAt q dq t →
      HasDerivAt (fun s => f s * g s - p s * q s)
        ((df * g t + f t * dg) - (dp * q t + p t * dq)) t :=
    fun hf hg hp hq => (hf.mul hg).sub (hp.mul hq)
  have h1 := (m2 (ha 0) (hb 1) (ha 1) (hb 0)).mul (m2 (hc 2) (hd 3) (hc 3) (hd 2))
  have h2 := (m2 (ha 0) (hb 2) (ha 2) (hb 0)).mul (m2 (hc 1) (hd 3) (hc 3) (hd 1))
  have h3 := (m2 (ha 0) (hb 3) (ha 3) (hb 0)).mul (m2 (hc 1) (hd 2) (hc 2) (hd 1))
  have h4 := (m2 (ha 1) (hb 2) (ha 2) (hb 1)).mul (m2 (hc 0) (hd 3) (hc 3) (hd 0))
  have h5 := (m2 (ha 1) (hb 3) (ha 3) (hb 1)).mul (m2 (hc 0) (hd 2) (hc 2) (hd 0))
  have h6 := (m2 (ha 2) (hb 3) (ha 3) (hb 2)).mul (m2 (hc 0) (hd 1) (hc 1) (hd 0))
  have hall := ((((h1.sub h2).add h3).add h4).sub h5).add h6
  have heq :
      ((((da 0 * b t 1 + a t 0 * db 1 - (da 1 * b t 0 + a t 1 * db 0)) *
            (c t 2 * d t 3 - c t 3 * d t 2) +
          (a t 0 * b t 1 - a t 1 * b t 0) *
            (dc 2 * d t 3 + c t 2 * dd 3 - (dc 3 * d t 2 + c t 3 * dd 2))) -
        ((da 0 * b t 2 + a t 0 * db 2 - (da 2 * b t 0 + a t 2 * db 0)) *
            (c t 1 * d t 3 - c t 3 * d t 1) +
          (a t 0 * b t 2 - a t 2 * b t 0) *
            (dc 1 * d t 3 + c t 1 * dd 3 - (dc 3 * d t 1 + c t 3 * dd 1))) +
        ((da 0 * b t 3 + a t 0 * db 3 - (da 3 * b t 0 + a t 3 * db 0)) *
            (c t 1 * d t 2 - c t 2 * d t 1) +
          (a t 0 * b t 3 - a t 3 * b t 0) *
            (dc 1 * d t 2 + c t 1 * dd 2 - (dc 2 * d t 1 + c t 2 * dd 1))) +
        ((da 1 * b t 2 + a t 1 * db 2 - (da 2 * b t 1 + a t 2 * db 1)) *
            (c t 0 * d t 3 - c t 3 * d t 0) +
          (a t 1 * b t 2 - a t 2 * b t 1) *
            (dc 0 * d t 3 + c t 0 * dd 3 - (dc 3 * d t 0 + c t 3 * dd 0)))) -
        ((da 1 * b t 3 + a t 1 * db 3 - (da 3 * b t 1 + a t 3 * db 1)) *
            (c t 0 * d t 2 - c t 2 * d t 0) +
          (a t 1 * b t 3 - a t 3 * b t 1) *
            (dc 0 * d t 2 + c t 0 * dd 2 - (dc 2 * d t 0 + c t 2 * dd 0))) +
        ((da 2 * b t 3 + a t 2 * db 3 - (da 3 * b t 2 + a t 3 * db 2)) *
            (c t 0 * d t 1 - c t 1 * d t 0) +
          (a t 2 * b t 3 - a t 3 * b t 2) *
            (dc 0 * d t 1 + c t 0 * dd 1 - (dc 1 * d t 0 + c t 1 * dd 0)))) =
      ((da 0 * b t 1 - da 1 * b t 0) * (c t 2 * d t 3 - c t 3 * d t 2) -
        (da 0 * b t 2 - da 2 * b t 0) * (c t 1 * d t 3 - c t 3 * d t 1) +
        (da 0 * b t 3 - da 3 * b t 0) * (c t 1 * d t 2 - c t 2 * d t 1) +
        (da 1 * b t 2 - da 2 * b t 1) * (c t 0 * d t 3 - c t 3 * d t 0) -
        (da 1 * b t 3 - da 3 * b t 1) * (c t 0 * d t 2 - c t 2 * d t 0) +
        (da 2 * b t 3 - da 3 * b t 2) * (c t 0 * d t 1 - c t 1 * d t 0) +
        ((a t 0 * db 1 - a t 1 * db 0) * (c t 2 * d t 3 - c t 3 * d t 2) -
          (a t 0 * db 2 - a t 2 * db 0) * (c t 1 * d t 3 - c t 3 * d t 1) +
          (a t 0 * db 3 - a t 3 * db 0) * (c t 1 * d t 2 - c t 2 * d t 1) +
          (a t 1 * db 2 - a t 2 * db 1) * (c t 0 * d t 3 - c t 3 * d t 0) -
          (a t 1 * db 3 - a t 3 * db 1) * (c t 0 * d t 2 - c t 2 * d t 0) +
          (a t 2 * db 3 - a t 3 * db 2) * (c t 0 * d t 1 - c t 1 * d t 0)) +
        ((a t 0 * b t 1 - a t 1 * b t 0) * (dc 2 * d t 3 - dc 3 * d t 2) -
          (a t 0 * b t 2 - a t 2 * b t 0) * (dc 1 * d t 3 - dc 3 * d t 1) +
          (a t 0 * b t 3 - a t 3 * b t 0) * (dc 1 * d t 2 - dc 2 * d t 1) +
          (a t 1 * b t 2 - a t 2 * b t 1) * (dc 0 * d t 3 - dc 3 * d t 0) -
          (a t 1 * b t 3 - a t 3 * b t 1) * (dc 0 * d t 2 - dc 2 * d t 0) +
          (a t 2 * b t 3 - a t 3 * b t 2) * (dc 0 * d t 1 - dc 1 * d t 0)) +
        ((a t 0 * b t 1 - a t 1 * b t 0) * (c t 2 * dd 3 - c t 3 * dd 2) -
          (a t 0 * b t 2 - a t 2 * b t 0) * (c t 1 * dd 3 - c t 3 * dd 1) +
          (a t 0 * b t 3 - a t 3 * b t 0) * (c t 1 * dd 2 - c t 2 * dd 1) +
          (a t 1 * b t 2 - a t 2 * b t 1) * (c t 0 * dd 3 - c t 3 * dd 0) -
          (a t 1 * b t 3 - a t 3 * b t 1) * (c t 0 * dd 2 - c t 2 * dd 0) +
          (a t 2 * b t 3 - a t 3 * b t 2) * (c t 0 * dd 1 - c t 1 * dd 0))) := by ring
  rw [← heq]
  exact hall

private lemma hasDerivAt_normSq {q : ℝ → R4} {dq : R4} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (dq i) t) :
    HasDerivAt (fun s => normSq (q s)) (2 * dot4 (q t) dq) t := by
  unfold normSq dot4
  have h0 := (hq 0).pow 2
  have h1 := (hq 1).pow 2
  have h2 := (hq 2).pow 2
  have h3 := (hq 3).pow 2
  have hall := ((h0.add h1).add h2).add h3
  have heq :
      ↑2 * q t 0 ^ (2 - 1) * dq 0 + ↑2 * q t 1 ^ (2 - 1) * dq 1 +
        ↑2 * q t 2 ^ (2 - 1) * dq 2 + ↑2 * q t 3 ^ (2 - 1) * dq 3 =
      2 * (q t 0 * dq 0 + q t 1 * dq 1 + q t 2 * dq 2 + q t 3 * dq 3) := by ring
  rw [← heq]
  exact hall

private lemma hasDerivAt_ker4 {q a b c : ℝ → R4} {dq da db dc : R4} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (dq i) t)
    (ha : ∀ i, HasDerivAt (fun s => a s i) (da i) t)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (db i) t)
    (hc : ∀ i, HasDerivAt (fun s => c s i) (dc i) t)
    (hne : normSq (q t) ≠ 0) :
    HasDerivAt (fun s => ker4 (q s) (a s) (b s) (c s))
      (dker4 (q t) (a t) (b t) (c t) dq da db dc) t := by
  unfold ker4 dker4 ker4Num
  have hnum := hasDerivAt_det4 hq ha hb hc
  have hden := (hasDerivAt_normSq hq).pow 2
  have hden_ne : (normSq (q t)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hdiv := hnum.div hden hden_ne
  have heq :
      ((det4 dq (a t) (b t) (c t) + det4 (q t) da (b t) (c t) +
          det4 (q t) (a t) db (c t) + det4 (q t) (a t) (b t) dc) *
          normSq (q t) ^ 2 -
        det4 (q t) (a t) (b t) (c t) * (↑2 * normSq (q t) ^ (2 - 1) * (2 * dot4 (q t) dq))) /
        (normSq (q t) ^ 2) ^ 2 =
      ((det4 dq (a t) (b t) (c t) + det4 (q t) da (b t) (c t) +
          det4 (q t) (a t) db (c t) + det4 (q t) (a t) (b t) dc) * normSq (q t) -
        4 * dot4 (q t) dq * det4 (q t) (a t) (b t) (c t)) /
        normSq (q t) ^ 3 := by
    field_simp [hne]
    ring
  rw [← heq]
  exact hdiv

private lemma plucker_det4_zero (q v₀ v₁ v₂ v₃ : R4) :
    normSq q * det4 v₀ v₁ v₂ v₃ -
      dot4 q v₀ * det4 q v₁ v₂ v₃ +
      dot4 q v₁ * det4 q v₀ v₂ v₃ -
      dot4 q v₂ * det4 q v₀ v₁ v₃ +
      dot4 q v₃ * det4 q v₀ v₁ v₂ = 0 := by
  unfold normSq dot4 det4
  ring

private lemma det4_swap12 (a b c d : R4) : det4 a b c d = -det4 b a c d := by
  unfold det4; ring

private lemma det4_swap23 (a b c d : R4) : det4 a b c d = -det4 a c b d := by
  unfold det4; ring

private lemma det4_swap34 (a b c d : R4) : det4 a b c d = -det4 a b d c := by
  unfold det4; ring

private lemma master_div_zero (q v₀ v₁ v₂ v₃ w₀₁ w₀₂ w₀₃ w₁₂ w₁₃ w₂₃ : R4) :
    dker4 q v₁ v₂ v₃ v₀ w₀₁ w₀₂ w₀₃ -
    dker4 q v₀ v₂ v₃ v₁ w₀₁ w₁₂ w₁₃ +
    dker4 q v₀ v₁ v₃ v₂ w₀₂ w₁₂ w₂₃ -
    dker4 q v₀ v₁ v₂ v₃ w₀₃ w₁₃ w₂₃ = 0 := by
  unfold dker4 ker4Num
  have h1 : det4 v₀ v₁ v₂ v₃ - det4 v₁ v₀ v₂ v₃ + det4 v₂ v₀ v₁ v₃ - det4 v₃ v₀ v₁ v₂ =
      4 * det4 v₀ v₁ v₂ v₃ := by
    rw [det4_swap12 v₁ v₀ v₂ v₃]
    have c2 : det4 v₂ v₀ v₁ v₃ = det4 v₀ v₁ v₂ v₃ := by unfold det4; ring
    have c3 : det4 v₃ v₀ v₁ v₂ = -det4 v₀ v₁ v₂ v₃ := by unfold det4; ring
    rw [c2, c3]; ring
  have hw01 : det4 q w₀₁ v₂ v₃ - det4 q w₀₁ v₂ v₃ = 0 := sub_self _
  have hw02 : det4 q v₁ w₀₂ v₃ + det4 q w₀₂ v₁ v₃ = 0 := by rw [det4_swap23 q v₁ w₀₂ v₃]; ring
  have hw03 : det4 q v₁ v₂ w₀₃ - det4 q w₀₃ v₁ v₂ = 0 := by
    have : det4 q w₀₃ v₁ v₂ = det4 q v₁ v₂ w₀₃ := by unfold det4; ring
    rw [this]; ring
  have hw12 : -det4 q v₀ w₁₂ v₃ + det4 q v₀ w₁₂ v₃ = 0 := by ring
  have hw13 : -det4 q v₀ v₂ w₁₃ - det4 q v₀ w₁₃ v₂ = 0 := by rw [det4_swap34 q v₀ v₂ w₁₃]; ring
  have hw23 : det4 q v₀ v₁ w₂₃ - det4 q v₀ v₁ w₂₃ = 0 := sub_self _
  have hpl := plucker_det4_zero q v₀ v₁ v₂ v₃
  rw [← sub_div, ← add_div, ← sub_div]
  have htop :
      ((det4 v₀ v₁ v₂ v₃ + det4 q w₀₁ v₂ v₃ + det4 q v₁ w₀₂ v₃ + det4 q v₁ v₂ w₀₃) * normSq q -
        4 * dot4 q v₀ * det4 q v₁ v₂ v₃) -
      ((det4 v₁ v₀ v₂ v₃ + det4 q w₀₁ v₂ v₃ + det4 q v₀ w₁₂ v₃ + det4 q v₀ v₂ w₁₃) * normSq q -
        4 * dot4 q v₁ * det4 q v₀ v₂ v₃) +
      ((det4 v₂ v₀ v₁ v₃ + det4 q w₀₂ v₁ v₃ + det4 q v₀ w₁₂ v₃ + det4 q v₀ v₁ w₂₃) * normSq q -
        4 * dot4 q v₂ * det4 q v₀ v₁ v₃) -
      ((det4 v₃ v₀ v₁ v₂ + det4 q w₀₃ v₁ v₂ + det4 q v₀ w₁₃ v₂ + det4 q v₀ v₁ w₂₃) * normSq q -
        4 * dot4 q v₃ * det4 q v₀ v₁ v₂) = 0 := by
    linear_combination normSq q * (h1 + hw01 + hw02 + hw03 + hw12 + hw13 + hw23) + 4 * hpl
  rw [htop, zero_div]

private lemma integrable_inv_sq_prod :
    Integrable (fun x : ℝ × ℝ => ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹) (volume : Measure (ℝ × ℝ)) := by
  have hg : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) (volume : Measure ℝ) :=
    integrable_inv_one_add_sq
  have hprod : Integrable (fun x : ℝ × ℝ => (1 + x.1 ^ 2)⁻¹ * (1 + x.2 ^ 2)⁻¹)
      (volume : Measure (ℝ × ℝ)) := by
    simpa [Measure.volume_eq_prod] using hg.mul_prod hg
  refine hprod.mono' ?_ ?_
  · exact (Continuous.inv₀ (by fun_prop) (fun x => by positivity)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/- ============================================================================
   PART 3C: Modular Gauss Linking 1-Form, Closedness, and Meridian Nonvanishing
   ============================================================================ -/

private lemma det4_std (q ξ : R4) :
    det4 q ξ ![1, 0, 0, 0] ![0, 1, 0, 0] = q 2 * ξ 3 - q 3 * ξ 2 := by
  unfold det4; simp

private lemma det4_zero2 (q b c : R4) : det4 q 0 b c = 0 := by
  unfold det4; simp

private lemma ker4_zero2 (q b c : R4) : ker4 q 0 b c = 0 := by
  simp [ker4, det4_zero2]

private lemma det4_expand2 (q v b c : R4) :
    det4 q v b c = ∑ a : Fin 4, det4 q (Pi.single a 1) b c * v a := by
  unfold det4
  simp [Fin.sum_univ_four, Pi.single_apply]
  ring

private lemma ker4_expand2 (q v b c : R4) :
    ker4 q v b c = ∑ a : Fin 4, ker4 q (Pi.single a 1) b c * v a := by
  unfold ker4
  rw [det4_expand2, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma abs_det4_le (q a b c : R4) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ i, |q i| ≤ M) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    |det4 q a b c| ≤ 24 * M := by
  have m1 : ∀ i j, |q i * a j - q j * a i| ≤ 2 * M := fun i j => by
    calc |q i * a j - q j * a i|
        ≤ |q i * a j| + |q j * a i| := abs_sub _ _
      _ = |q i| * |a j| + |q j| * |a i| := by rw [abs_mul, abs_mul]
      _ ≤ M * 1 + M * 1 := add_le_add (mul_le_mul (hq i) (ha j) (abs_nonneg _) hM)
          (mul_le_mul (hq j) (ha i) (abs_nonneg _) hM)
      _ = 2 * M := by ring
  have m2 : ∀ i j, |b i * c j - b j * c i| ≤ 2 := fun i j => by
    calc |b i * c j - b j * c i|
        ≤ |b i * c j| + |b j * c i| := abs_sub _ _
      _ = |b i| * |c j| + |b j| * |c i| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul (hb i) (hc j) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hb j) (hc i) (abs_nonneg _) zero_le_one)
      _ = 2 := by ring
  have p4 : ∀ i j k l, |(q i * a j - q j * a i) * (b k * c l - b l * c k)| ≤ 4 * M := fun i j k l => by
    rw [abs_mul]
    calc |q i * a j - q j * a i| * |b k * c l - b l * c k|
        ≤ (2 * M) * 2 := mul_le_mul (m1 i j) (m2 k l) (abs_nonneg _) (by linarith)
      _ = 4 * M := by ring
  unfold det4
  have h1 := p4 0 1 2 3; have h2 := p4 0 2 1 3; have h3 := p4 0 3 1 2
  have h4 := p4 1 2 0 3; have h5 := p4 1 3 0 2; have h6 := p4 2 3 0 1
  have hab : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := abs_add_le
  have hsb : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := abs_sub
  linarith [hab ((q 0 * a 1 - q 1 * a 0) * (b 2 * c 3 - b 3 * c 2) -
      (q 0 * a 2 - q 2 * a 0) * (b 1 * c 3 - b 3 * c 1) +
      (q 0 * a 3 - q 3 * a 0) * (b 1 * c 2 - b 2 * c 1) +
      (q 1 * a 2 - q 2 * a 1) * (b 0 * c 3 - b 3 * c 0) -
      (q 1 * a 3 - q 3 * a 1) * (b 0 * c 2 - b 2 * c 0))
      ((q 2 * a 3 - q 3 * a 2) * (b 0 * c 1 - b 1 * c 0)),
    hsb ((q 0 * a 1 - q 1 * a 0) * (b 2 * c 3 - b 3 * c 2) -
      (q 0 * a 2 - q 2 * a 0) * (b 1 * c 3 - b 3 * c 1) +
      (q 0 * a 3 - q 3 * a 0) * (b 1 * c 2 - b 2 * c 1) +
      (q 1 * a 2 - q 2 * a 1) * (b 0 * c 3 - b 3 * c 0))
      ((q 1 * a 3 - q 3 * a 1) * (b 0 * c 2 - b 2 * c 0)),
    hab ((q 0 * a 1 - q 1 * a 0) * (b 2 * c 3 - b 3 * c 2) -
      (q 0 * a 2 - q 2 * a 0) * (b 1 * c 3 - b 3 * c 1) +
      (q 0 * a 3 - q 3 * a 0) * (b 1 * c 2 - b 2 * c 1))
      ((q 1 * a 2 - q 2 * a 1) * (b 0 * c 3 - b 3 * c 0)),
    hab ((q 0 * a 1 - q 1 * a 0) * (b 2 * c 3 - b 3 * c 2) -
      (q 0 * a 2 - q 2 * a 0) * (b 1 * c 3 - b 3 * c 1))
      ((q 0 * a 3 - q 3 * a 0) * (b 1 * c 2 - b 2 * c 1)),
    hsb ((q 0 * a 1 - q 1 * a 0) * (b 2 * c 3 - b 3 * c 2))
      ((q 0 * a 2 - q 2 * a 0) * (b 1 * c 3 - b 3 * c 1))]

private lemma clm_eq_of_single_g {L₁ L₂ : R4 →L[ℝ] ℝ}
    (h : ∀ b : Fin 4, L₁ (Pi.single b 1) = L₂ (Pi.single b 1)) : L₁ = L₂ := by
  ext v
  have hv : v = ∑ b : Fin 4, v b • Pi.single b (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, h]

private noncomputable def dker4P (q v₁ v₂ v₃ : R4) : R4 →L[ℝ] ℝ :=
  ∑ b : Fin 4, (dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0) • ContinuousLinearMap.proj (R := ℝ) b

private lemma dker4P_single (q v₁ v₂ v₃ : R4) (b : Fin 4) :
    dker4P q v₁ v₂ v₃ (Pi.single b 1) = dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0 := by
  unfold dker4P
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma norm_dker4P_le (q v₁ v₂ v₃ : R4) :
    ‖dker4P q v₁ v₂ v₃‖ ≤ ∑ b : Fin 4, |dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0| := by
  unfold dker4P
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    simpa using norm_le_pi_norm v b
  calc |dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b‖
      ≤ |dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0| * 1 :=
        mul_le_mul_of_nonneg_left hproj (abs_nonneg _)
    _ = |dker4 q v₁ v₂ v₃ (-Pi.single b 1) 0 0 0| := mul_one _


private lemma continuous_normSq {α : Type*} [TopologicalSpace α] {q : α → R4} (hq : Continuous q) :
    Continuous (fun x => normSq (q x)) := by
  unfold normSq
  have h : ∀ i : Fin 4, Continuous (fun x => q x i) := fun i => (continuous_apply i).comp hq
  exact (((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).add ((h 3).pow 2))

private lemma continuous_dot4 {α : Type*} [TopologicalSpace α] {a b : α → R4}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => dot4 (a x) (b x)) := by
  unfold dot4
  have ha' : ∀ i : Fin 4, Continuous (fun x => a x i) := fun i => (continuous_apply i).comp ha
  have hb' : ∀ i : Fin 4, Continuous (fun x => b x i) := fun i => (continuous_apply i).comp hb
  exact (((((ha' 0).mul (hb' 0)).add ((ha' 1).mul (hb' 1))).add ((ha' 2).mul (hb' 2))).add ((ha' 3).mul (hb' 3)))

private lemma continuous_det4 {α : Type*} [TopologicalSpace α] {a b c d : α → R4}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => det4 (a x) (b x) (c x) (d x)) := by
  unfold det4
  have ha' : ∀ i : Fin 4, Continuous (fun x => a x i) := fun i => (continuous_apply i).comp ha
  have hb' : ∀ i : Fin 4, Continuous (fun x => b x i) := fun i => (continuous_apply i).comp hb
  have hc' : ∀ i : Fin 4, Continuous (fun x => c x i) := fun i => (continuous_apply i).comp hc
  have hd' : ∀ i : Fin 4, Continuous (fun x => d x i) := fun i => (continuous_apply i).comp hd
  have m := fun (f g p q : α → ℝ) (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) (hq : Continuous q) =>
    (hf.mul hg).sub (hp.mul hq)
  exact (((((m _ _ _ _ (ha' 0) (hb' 1) (ha' 1) (hb' 0)).mul (m _ _ _ _ (hc' 2) (hd' 3) (hc' 3) (hd' 2))).sub
    ((m _ _ _ _ (ha' 0) (hb' 2) (ha' 2) (hb' 0)).mul (m _ _ _ _ (hc' 1) (hd' 3) (hc' 3) (hd' 1)))).add
    ((m _ _ _ _ (ha' 0) (hb' 3) (ha' 3) (hb' 0)).mul (m _ _ _ _ (hc' 1) (hd' 2) (hc' 2) (hd' 1)))).add
    ((m _ _ _ _ (ha' 1) (hb' 2) (ha' 2) (hb' 1)).mul (m _ _ _ _ (hc' 0) (hd' 3) (hc' 3) (hd' 0)))).sub
    ((m _ _ _ _ (ha' 1) (hb' 3) (ha' 3) (hb' 1)).mul (m _ _ _ _ (hc' 0) (hd' 2) (hc' 2) (hd' 0))) |>.add
    ((m _ _ _ _ (ha' 2) (hb' 3) (ha' 3) (hb' 2)).mul (m _ _ _ _ (hc' 0) (hd' 1) (hc' 1) (hd' 0)))

private lemma continuous_ker4Num {α : Type*} [TopologicalSpace α] {q a b c dq da db dc : α → R4}
    (hq : Continuous q) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hdq : Continuous dq) (hda : Continuous da) (hdb : Continuous db) (hdc : Continuous dc) :
    Continuous (fun x => ker4Num (q x) (a x) (b x) (c x) (dq x) (da x) (db x) (dc x)) := by
  unfold ker4Num
  exact (((((continuous_det4 hdq ha hb hc).add (continuous_det4 hq hda hb hc)).add
    (continuous_det4 hq ha hdb hc)).add (continuous_det4 hq ha hb hdc)).mul (continuous_normSq hq)).sub
    ((continuous_const.mul (continuous_dot4 hq hdq)).mul (continuous_det4 hq ha hb hc))

private lemma continuousOn_ker4 {α : Type*} [TopologicalSpace α] {s : Set α} {q a b c : α → R4}
    (hq : Continuous q) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hne : ∀ x ∈ s, normSq (q x) ≠ 0) :
    ContinuousOn (fun x => ker4 (q x) (a x) (b x) (c x)) s :=
  (continuous_det4 hq ha hb hc).continuousOn.div ((continuous_normSq hq).pow 2).continuousOn
    (fun x hx => pow_ne_zero 2 (hne x hx))

private lemma continuousOn_dker4 {α : Type*} [TopologicalSpace α] {s : Set α} {q a b c dq da db dc : α → R4}
    (hq : Continuous q) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hdq : Continuous dq) (hda : Continuous da) (hdb : Continuous db) (hdc : Continuous dc)
    (hne : ∀ x ∈ s, normSq (q x) ≠ 0) :
    ContinuousOn (fun x => dker4 (q x) (a x) (b x) (c x) (dq x) (da x) (db x) (dc x)) s :=
  (continuous_ker4Num hq ha hb hc hdq hda hdb hdc).continuousOn.div ((continuous_normSq hq).pow 3).continuousOn
    (fun x hx => pow_ne_zero 3 (hne x hx))

private lemma continuousOn_dker4P {α : Type*} [TopologicalSpace α] {s : Set α} {q v₁ v₂ v₃ : α → R4}
    (hq : Continuous q) (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (hv₃ : Continuous v₃)
    (hne : ∀ x ∈ s, normSq (q x) ≠ 0) :
    ContinuousOn (fun x => dker4P (q x) (v₁ x) (v₂ x) (v₃ x)) s := by
  unfold dker4P
  refine continuousOn_finsetSum _ fun b _ => ?_
  exact (continuousOn_dker4 hq hv₁ hv₂ hv₃ continuous_const continuous_const continuous_const continuous_const hne).smul
    continuousOn_const

private lemma hasFDerivAt_ker4_sub (y v₁ v₂ v₃ p : R4) (hne : normSq (y - p) ≠ 0) :
    HasFDerivAt (fun q => ker4 (y - q) v₁ v₂ v₃) (dker4P (y - p) v₁ v₂ v₃) p := by
  have hcoord : ∀ i : Fin 4, DifferentiableAt ℝ (fun q : R4 => (y - q) i) p := fun i =>
    (differentiableAt_const (y i)).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt)
  have hnum : DifferentiableAt ℝ (fun q : R4 => det4 (y - q) v₁ v₂ v₃) p := by
    unfold det4
    have hc := hcoord
    fun_prop
  have hden : DifferentiableAt ℝ (fun q : R4 => (normSq (y - q)) ^ 2) p := by
    unfold normSq
    have hc := hcoord
    fun_prop
  have hdiff : DifferentiableAt ℝ (fun q : R4 => ker4 (y - q) v₁ v₂ v₃) p := by
    have hinv : DifferentiableAt ℝ (fun q : R4 => ((normSq (y - q)) ^ 2)⁻¹) p :=
      (hasDerivAt_inv (pow_ne_zero 2 hne)).differentiableAt.comp p hden
    exact (hnum.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp [ker4, div_eq_mul_inv])
  have hfd : HasFDerivAt (fun q : R4 => ker4 (y - q) v₁ v₂ v₃)
      (fderiv ℝ (fun q : R4 => ker4 (y - q) v₁ v₂ v₃) p) p := hdiff.hasFDerivAt
  have heq : fderiv ℝ (fun q : R4 => ker4 (y - q) v₁ v₂ v₃) p = dker4P (y - p) v₁ v₂ v₃ := by
    apply clm_eq_of_single_g
    intro b
    rw [dker4P_single]
    let eb : R4 := Pi.single b (1 : ℝ)
    have hline : HasDerivAt (fun s : ℝ => p + s • eb) eb 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eb).const_add p
    have h0p : p + (0 : ℝ) • eb = p := by simp
    have hfd0 : HasFDerivAt (fun q : R4 => ker4 (y - q) v₁ v₂ v₃)
        (fderiv ℝ (fun q : R4 => ker4 (y - q) v₁ v₂ v₃) p) (p + (0 : ℝ) • eb) := by
      rw [h0p]; exact hfd
    have hd1 := hfd0.comp_hasDerivAt 0 hline
    have hd2 : HasDerivAt (fun s : ℝ => ker4 (y - (p + s • eb)) v₁ v₂ v₃)
        (dker4 (y - p) v₁ v₂ v₃ (-eb) 0 0 0) 0 := by
      have hq : ∀ i : Fin 4, HasDerivAt (fun s : ℝ => (y - (p + s • eb)) i) ((-eb) i) 0 := fun i => by
        have h1 : HasDerivAt (fun s : ℝ => y i - (p i + s * eb i))
            (0 - (0 + 1 * eb i)) 0 :=
          (hasDerivAt_const (0 : ℝ) (y i)).sub
            ((hasDerivAt_const (0 : ℝ) (p i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (eb i)))
        have hv : (0 : ℝ) - (0 + 1 * eb i) = (-eb) i := by simp [Pi.neg_apply]
        rw [hv] at h1
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have h0 : y - (p + (0 : ℝ) • eb) = y - p := by simp
      have hne0 : normSq (y - (p + (0 : ℝ) • eb)) ≠ 0 := by rwa [h0]
      have hres := hasDerivAt_ker4 (a := fun _ => v₁) (b := fun _ => v₂) (c := fun _ => v₃)
        hq (fun i => hasDerivAt_const (0 : ℝ) (v₁ i))
        (fun i => hasDerivAt_const (0 : ℝ) (v₂ i)) (fun i => hasDerivAt_const (0 : ℝ) (v₃ i)) hne0
      rw [h0] at hres
      exact hres
    exact hd1.unique hd2
  rwa [heq] at hfd

private noncomputable def FstdCLM : (ℝ × ℝ) →L[ℝ] R4 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ, 0, 0]

private lemma FstdCLM_apply (x : ℝ × ℝ) : FstdCLM x = ![x.1, x.2, 0, 0] := by
  ext i; fin_cases i <;> simp [FstdCLM]

private lemma FstdCLM_e1 : FstdCLM (1, 0) = ![1, 0, 0, 0] := by
  simpa using FstdCLM_apply (1, 0)

private lemma FstdCLM_e2 : FstdCLM (0, 1) = ![0, 1, 0, 0] := by
  simpa using FstdCLM_apply (0, 1)

private lemma isCompact_disk (R : ℝ) : IsCompact {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) |R|) ?_ ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · intro x hx
    change x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 at hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : x.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg x.2]
    have h2 : x.2 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg x.1]
    exact ⟨sq_le_sq.mp h1, sq_le_sq.mp h2⟩

private noncomputable def gF₁ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := fderiv ℝ F x (1, 0)
private noncomputable def gF₂ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := fderiv ℝ F x (0, 1)
private noncomputable def gF₁₂ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := fderiv ℝ (gF₁ F) x (0, 1)
private noncomputable def gF₂₁ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := fderiv ℝ (gF₂ F) x (1, 0)

private noncomputable def gIntω (F : ℝ × ℝ → R4) (p : R4) (a : Fin 4) (x : ℝ × ℝ) : ℝ :=
  ker4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)

private noncomputable def gIntdω (F : ℝ × ℝ → R4) (p : R4) (a : Fin 4) (x : ℝ × ℝ) : R4 →L[ℝ] ℝ :=
  dker4P (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)

private noncomputable def gω (F : ℝ × ℝ → R4) (p : R4) : R4 :=
  fun a => ∫ x : ℝ × ℝ, gIntω F p a x

private noncomputable def gdω (F : ℝ × ℝ → R4) (p : R4) (a : Fin 4) : R4 →L[ℝ] ℝ :=
  ∫ x : ℝ × ℝ, gIntdω F p a x

private noncomputable def evalE1 : ((ℝ × ℝ) →L[ℝ] R4) →L[ℝ] R4 :=
  ContinuousLinearMap.apply ℝ R4 ((1 : ℝ), (0 : ℝ))

private noncomputable def evalE2 : ((ℝ × ℝ) →L[ℝ] R4) →L[ℝ] R4 :=
  ContinuousLinearMap.apply ℝ R4 ((0 : ℝ), (1 : ℝ))

private lemma gF₁_cd1 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (gF₁ F) :=
  evalE1.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))

private lemma gF₂_cd1 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (gF₂ F) :=
  evalE2.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))

private lemma gF₁_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : Continuous (gF₁ F) :=
  (gF₁_cd1 hF).continuous

private lemma gF₂_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : Continuous (gF₂ F) :=
  (gF₂_cd1 hF).continuous

private lemma gF₁₂_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : Continuous (gF₁₂ F) :=
  evalE2.continuous.comp ((gF₁_cd1 hF).fderiv_right (m := 0) le_rfl).continuous

private lemma gF₂₁_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) : Continuous (gF₂₁ F) :=
  evalE1.continuous.comp ((gF₂_cd1 hF).fderiv_right (m := 0) le_rfl).continuous

private lemma gF₁₂_eq_gF₂₁ {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) (x : ℝ × ℝ) :
    gF₁₂ F x = gF₂₁ F x := by
  have hdf : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd1 : HasFDerivAt (gF₁ F) (evalE1.comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    evalE1.hasFDerivAt.comp x (hdf x).hasFDerivAt
  have hd2 : HasFDerivAt (gF₂ F) (evalE2.comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    evalE2.hasFDerivAt.comp x (hdf x).hasFDerivAt
  have h1 : gF₁₂ F x = fderiv ℝ (fderiv ℝ F) x (0, 1) (1, 0) := by
    dsimp [gF₁₂]; rw [hd1.fderiv]; rfl
  have h2 : gF₂₁ F x = fderiv ℝ (fderiv ℝ F) x (1, 0) (0, 1) := by
    dsimp [gF₂₁]; rw [hd2.fderiv]; rfl
  rw [h1, h2]
  exact ((hF.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private lemma gF₁_outer {F : ℝ × ℝ → R4}
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {x : ℝ × ℝ} (hx : 1 < x.1 ^ 2 + x.2 ^ 2) : gF₁ F x = ![1, 0, 0, 0] := by
  have hopen : IsOpen {y : ℝ × ℝ | 1 < y.1 ^ 2 + y.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hev : F =ᶠ[𝓝 x] (FstdCLM : ℝ × ℝ → R4) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hF_std y (le_of_lt hy), FstdCLM_apply]
  dsimp [gF₁]
  rw [hev.fderiv_eq, FstdCLM.fderiv, FstdCLM_e1]

private lemma gF₂_outer {F : ℝ × ℝ → R4}
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {x : ℝ × ℝ} (hx : 1 < x.1 ^ 2 + x.2 ^ 2) : gF₂ F x = ![0, 1, 0, 0] := by
  have hopen : IsOpen {y : ℝ × ℝ | 1 < y.1 ^ 2 + y.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hev : F =ᶠ[𝓝 x] (FstdCLM : ℝ × ℝ → R4) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hF_std y (le_of_lt hy), FstdCLM_apply]
  dsimp [gF₂]
  rw [hev.fderiv_eq, FstdCLM.fderiv, FstdCLM_e2]

private lemma hasDerivAt_F_x1 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) (x y : ℝ) (k : Fin 4) :
    HasDerivAt (fun s => F (s, y) k) (gF₁ F (x, y) k) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 := ((hF.differentiable (by norm_num)) (x, y)).hasFDerivAt.comp_hasDerivAt x h1
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp_hasDerivAt x h2

private lemma hasDerivAt_F_x2 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) (x y : ℝ) (k : Fin 4) :
    HasDerivAt (fun t => F (x, t) k) (gF₂ F (x, y) k) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h2 := ((hF.differentiable (by norm_num)) (x, y)).hasFDerivAt.comp_hasDerivAt y h1
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp_hasDerivAt y h2

private lemma hasDerivAt_F1_x2 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) (x y : ℝ) (k : Fin 4) :
    HasDerivAt (fun t => gF₁ F (x, t) k) (gF₁₂ F (x, y) k) y := by
  have hd : Differentiable ℝ (gF₁ F) := (gF₁_cd1 hF).differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h2 := (hd (x, y)).hasFDerivAt.comp_hasDerivAt y h1
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp_hasDerivAt y h2

private lemma hasDerivAt_F2_x1 {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F) (x y : ℝ) (k : Fin 4) :
    HasDerivAt (fun s => gF₂ F (s, y) k) (gF₂₁ F (x, y) k) x := by
  have hd : Differentiable ℝ (gF₂ F) := (gF₂_cd1 hF).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 := (hd (x, y)).hasFDerivAt.comp_hasDerivAt x h1
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp_hasDerivAt x h2

private lemma gauss_isOpen_compl {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0]) :
    IsOpen (Set.range F)ᶜ := by
  rw [isOpen_compl_iff]
  have hrange : Set.range F =
      (F '' {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ (1 : ℝ) ^ 2}) ∪
      {q : R4 | 1 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 2 = 0 ∧ q 3 = 0} := by
    ext q; constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x.1 ^ 2 + x.2 ^ 2 ≤ 1
      · exact Or.inl ⟨x, by simpa using hx, rfl⟩
      · push Not at hx
        refine Or.inr ?_
        rw [hF_std x (le_of_lt hx)]
        exact ⟨le_of_lt hx, rfl, rfl⟩
    · rintro (⟨x, _, rfl⟩ | ⟨hq, h2, h3⟩)
      · exact ⟨x, rfl⟩
      · refine ⟨(q 0, q 1), ?_⟩
        rw [hF_std (q 0, q 1) hq]
        ext i; fin_cases i <;> simp [h2, h3]
  rw [hrange]
  refine ((isCompact_disk 1).image hF.continuous).isClosed.union ?_
  have hc1 : IsClosed {q : R4 | 1 ≤ q 0 ^ 2 + q 1 ^ 2} :=
    isClosed_le continuous_const (by fun_prop)
  have hc2 : IsClosed {q : R4 | q 2 = 0} := isClosed_eq (continuous_apply 2) continuous_const
  have hc3 : IsClosed {q : R4 | q 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
  simpa [Set.ofPred_and] using hc1.inter (hc2.inter hc3)

private lemma gauss_normSq_lb {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (p₀ : R4) (r : ℝ) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ (Set.range F)ᶜ) :
    ∃ c > 0, ∀ p ∈ Metric.closedBall p₀ r, ∀ x : ℝ × ℝ,
      c * (1 + x.1 ^ 2 + x.2 ^ 2) ≤ normSq (F x - p) := by
  let R₀ : ℝ := max 2 (4 * (‖p₀‖ + r) + 4)
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left _ _
  have hR₀_ge : 4 * (‖p₀‖ + r) + 4 ≤ R₀ := le_max_right _ _
  let D : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ R₀ ^ 2}
  have hK_comp : IsCompact (Metric.closedBall p₀ r ×ˢ D) :=
    (isCompact_closedBall p₀ r).prod (isCompact_disk R₀)
  have hK_ne : (Metric.closedBall p₀ r ×ˢ D).Nonempty :=
    ⟨(p₀, (0, 0)), Metric.mem_closedBall_self hr, by dsimp [D]; simp [sq_nonneg R₀]⟩
  have hcont_ns : Continuous (fun z : R4 × (ℝ × ℝ) => normSq (F z.2 - z.1)) := by
    have hFc := hF.continuous
    unfold normSq; fun_prop
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_ns.continuousOn
  have hm_pos : 0 < normSq (F z₀.2 - z₀.1) := by
    rw [normSq_pos_iff, sub_ne_zero]
    intro heq
    exact hsub hz₀_mem.1 ⟨z₀.2, heq⟩
  let m := normSq (F z₀.2 - z₀.1)
  let c := min (1 / 8 : ℝ) (m / (1 + R₀ ^ 2))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hm_pos (by positivity))
  refine ⟨c, hc_pos, fun p hp x => ?_⟩
  by_cases hx : x.1 ^ 2 + x.2 ^ 2 ≤ R₀ ^ 2
  · have hge : m ≤ normSq (F x - p) := hz₀_min (show (p, x) ∈ Metric.closedBall p₀ r ×ˢ D from ⟨hp, hx⟩)
    have hc_le : c ≤ m / (1 + R₀ ^ 2) := min_le_right _ _
    calc c * (1 + x.1 ^ 2 + x.2 ^ 2)
        ≤ (m / (1 + R₀ ^ 2)) * (1 + R₀ ^ 2) :=
          mul_le_mul hc_le (by linarith) (by positivity) (div_nonneg hm_pos.le (by positivity))
      _ = m := div_mul_cancel₀ m (by positivity)
      _ ≤ normSq (F x - p) := hge
  · push Not at hx
    have hx1 : 1 ≤ x.1 ^ 2 + x.2 ^ 2 := by nlinarith [hR₀_ge2]
    have hFx : F x = ![x.1, x.2, 0, 0] := hF_std x hx1
    have hp_norm : ‖p‖ ≤ ‖p₀‖ + r := by
      calc ‖p‖ = ‖(p - p₀) + p₀‖ := by ring_nf
        _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ r + ‖p₀‖ := by linarith [Metric.mem_closedBall.mp hp, dist_eq_norm p p₀]
        _ = ‖p₀‖ + r := add_comm _ _
    have hp0 : |p 0| ≤ ‖p₀‖ + r := (norm_le_pi_norm p 0).trans hp_norm
    have hp1 : |p 1| ≤ ‖p₀‖ + r := (norm_le_pi_norm p 1).trans hp_norm
    have hp0_sq : p 0 ^ 2 ≤ (‖p₀‖ + r) ^ 2 := by
      rw [← sq_abs (p 0)]; exact sq_le_sq' (by linarith [abs_nonneg (p 0), norm_nonneg p₀]) hp0
    have hp1_sq : p 1 ^ 2 ≤ (‖p₀‖ + r) ^ 2 := by
      rw [← sq_abs (p 1)]; exact sq_le_sq' (by linarith [abs_nonneg (p 1), norm_nonneg p₀]) hp1
    have hns : (x.1 - p 0) ^ 2 + (x.2 - p 1) ^ 2 ≤ normSq (F x - p) := by
      rw [hFx]; unfold normSq; simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (0 - p 2), sq_nonneg (0 - p 3)]
    have hhalf1 : x.1 ^ 2 / 2 - p 0 ^ 2 ≤ (x.1 - p 0) ^ 2 := by nlinarith [sq_nonneg (x.1 - 2 * p 0)]
    have hhalf2 : x.2 ^ 2 / 2 - p 1 ^ 2 ≤ (x.2 - p 1) ^ 2 := by nlinarith [sq_nonneg (x.2 - 2 * p 1)]
    have hR0_sq : 8 * (‖p₀‖ + r) ^ 2 + 4 ≤ R₀ ^ 2 := by
      have hP : 0 ≤ ‖p₀‖ + r := add_nonneg (norm_nonneg p₀) hr
      nlinarith
    have hbig : 4 * (p 0 ^ 2 + p 1 ^ 2) + 4 ≤ x.1 ^ 2 + x.2 ^ 2 := by linarith
    have hmid : (1 / 8 : ℝ) * (1 + x.1 ^ 2 + x.2 ^ 2) ≤ normSq (F x - p) := by linarith
    have hc_le : c ≤ 1 / 8 := min_le_left _ _
    have hmul : c * (1 + x.1 ^ 2 + x.2 ^ 2) ≤ (1 / 8) * (1 + x.1 ^ 2 + x.2 ^ 2) :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    linarith

private lemma gauss_det_outer {F : ℝ × ℝ → R4}
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p₀ : R4} {r : ℝ} (hr : 0 ≤ r) (a : Fin 4)
    {p : R4} (hp : p ∈ Metric.closedBall p₀ r) {x : ℝ × ℝ} (hx1 : 1 < x.1 ^ 2 + x.2 ^ 2) :
    |det4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)| ≤ 2 * (‖p₀‖ + r) := by
  have hP_nonneg : 0 ≤ ‖p₀‖ + r := add_nonneg (norm_nonneg p₀) hr
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + r := by
    calc ‖p‖ = ‖(p - p₀) + p₀‖ := by ring_nf
      _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ r + ‖p₀‖ := by linarith [Metric.mem_closedBall.mp hp, dist_eq_norm p p₀]
      _ = ‖p₀‖ + r := add_comm _ _
  rw [gF₁_outer hF_std hx1, gF₂_outer hF_std hx1, det4_std, hF_std x (le_of_lt hx1)]
  simp only [Pi.sub_apply, Matrix.cons_val]
  have h2 : |p 2| ≤ ‖p₀‖ + r := (norm_le_pi_norm p 2).trans hp_norm
  have h3 : |p 3| ≤ ‖p₀‖ + r := (norm_le_pi_norm p 3).trans hp_norm
  have ha2 : |(Pi.single a (1 : ℝ) : R4) 2| ≤ 1 := by
    by_cases h : (2 : Fin 4) = a <;> simp [h]
  have ha3 : |(Pi.single a (1 : ℝ) : R4) 3| ≤ 1 := by
    by_cases h : (3 : Fin 4) = a <;> simp [h]
  calc |(0 - p 2) * (Pi.single a (1 : ℝ) : R4) 3 - (0 - p 3) * (Pi.single a (1 : ℝ) : R4) 2|
      ≤ |(0 - p 2) * (Pi.single a (1 : ℝ) : R4) 3| + |(0 - p 3) * (Pi.single a (1 : ℝ) : R4) 2| := abs_sub _ _
    _ = |p 2| * |(Pi.single a (1 : ℝ) : R4) 3| + |p 3| * |(Pi.single a (1 : ℝ) : R4) 2| := by simp [abs_mul]
    _ ≤ (‖p₀‖ + r) * 1 + (‖p₀‖ + r) * 1 := add_le_add (mul_le_mul h2 ha3 (abs_nonneg _) hP_nonneg)
        (mul_le_mul h3 ha2 (abs_nonneg _) hP_nonneg)
    _ = 2 * (‖p₀‖ + r) := by ring

private lemma gauss_dom_ω {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (p₀ : R4) (r : ℝ) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ (Set.range F)ᶜ) (a : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Metric.closedBall p₀ r, ∀ x : ℝ × ℝ,
        ‖gIntω F p a x‖ ≤ C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  obtain ⟨c, hc_pos, hlb⟩ := gauss_normSq_lb hF hF_std p₀ r hr hsub
  let D2 : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ (2 : ℝ) ^ 2}
  have hK2 : IsCompact (Metric.closedBall p₀ r ×ˢ D2) := (isCompact_closedBall p₀ r).prod (isCompact_disk 2)
  have hK2_ne : (Metric.closedBall p₀ r ×ˢ D2).Nonempty :=
    ⟨(p₀, (0, 0)), Metric.mem_closedBall_self hr, by dsimp [D2]; norm_num⟩
  have hne_K : ∀ z ∈ Metric.closedBall p₀ r ×ˢ D2, normSq (F z.2 - z.1) ≠ 0 := fun z hz =>
    (lt_of_lt_of_le (by positivity) (hlb z.1 hz.1 z.2)).ne'
  have hcont_intω : ContinuousOn (fun z : R4 × (ℝ × ℝ) => ‖gIntω F z.1 a z.2‖)
      (Metric.closedBall p₀ r ×ˢ D2) :=
    (continuousOn_ker4 ((hFc.comp continuous_snd).sub continuous_fst) continuous_const
      (hF1c.comp continuous_snd) (hF2c.comp continuous_snd) hne_K).norm
  obtain ⟨M₀, hM₀_nn, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z ∈ Metric.closedBall p₀ r ×ˢ D2, ‖gIntω F z.1 a z.2‖ ≤ M₀ := by
    obtain ⟨z₁, _, hz₁⟩ := hK2.exists_isMaxOn hK2_ne hcont_intω
    exact ⟨‖gIntω F z₁.1 a z₁.2‖, norm_nonneg _, fun w hw => hz₁ hw⟩
  have hP_nonneg : 0 ≤ ‖p₀‖ + r := add_nonneg (norm_nonneg p₀) hr
  refine ⟨max (25 * M₀) (2 * (‖p₀‖ + r) / c ^ 2), le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro p hp x
  by_cases hx : x.1 ^ 2 + x.2 ^ 2 ≤ (2 : ℝ) ^ 2
  · have hle : ‖gIntω F p a x‖ ≤ M₀ := hM₀ (p, x) ⟨hp, hx⟩
    have hsq : (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2 ≤ 25 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖gIntω F p a x‖ * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2
        ≤ M₀ * 25 := mul_le_mul hle hsq (by positivity) hM₀_nn
      _ = 25 * M₀ := mul_comm _ _
      _ ≤ max (25 * M₀) (2 * (‖p₀‖ + r) / c ^ 2) := le_max_left _ _
  · push Not at hx
    have hx1 : 1 < x.1 ^ 2 + x.2 ^ 2 := by nlinarith
    have hlbx := hlb p hp x
    have hns_pos : 0 < normSq (F x - p) := lt_of_lt_of_le (by positivity) hlbx
    have hden : c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2 ≤ (normSq (F x - p)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlbx 2
      linarith [mul_pow c (1 + x.1 ^ 2 + x.2 ^ 2) 2]
    rw [Real.norm_eq_abs]; dsimp [gIntω, ker4]; rw [abs_div, abs_of_pos (pow_pos hns_pos 2)]
    calc |det4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)| / normSq (F x - p) ^ 2
        ≤ (2 * (‖p₀‖ + r)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2) :=
          div_le_div₀ (by positivity) (gauss_det_outer hF_std hr a hp hx1) (by positivity) hden
      _ = (2 * (‖p₀‖ + r) / c ^ 2) * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ := by
          rw [← div_div, div_eq_mul_inv (2 * (‖p₀‖ + r) / c ^ 2)]
      _ ≤ max (25 * M₀) (2 * (‖p₀‖ + r) / c ^ 2) * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma gauss_dom_dω {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (p₀ : R4) (r : ℝ) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ (Set.range F)ᶜ) (a : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Metric.closedBall p₀ r, ∀ x : ℝ × ℝ,
        ‖gIntdω F p a x‖ ≤ C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  obtain ⟨c, hc_pos, hlb⟩ := gauss_normSq_lb hF hF_std p₀ r hr hsub
  let D2 : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ (2 : ℝ) ^ 2}
  have hK2 : IsCompact (Metric.closedBall p₀ r ×ˢ D2) := (isCompact_closedBall p₀ r).prod (isCompact_disk 2)
  have hK2_ne : (Metric.closedBall p₀ r ×ˢ D2).Nonempty :=
    ⟨(p₀, (0, 0)), Metric.mem_closedBall_self hr, by dsimp [D2]; norm_num⟩
  have hne_K : ∀ z ∈ Metric.closedBall p₀ r ×ˢ D2, normSq (F z.2 - z.1) ≠ 0 := fun z hz =>
    (lt_of_lt_of_le (by positivity) (hlb z.1 hz.1 z.2)).ne'
  have hcont_intdω : ContinuousOn (fun z : R4 × (ℝ × ℝ) => ‖gIntdω F z.1 a z.2‖)
      (Metric.closedBall p₀ r ×ˢ D2) :=
    (continuousOn_dker4P ((hFc.comp continuous_snd).sub continuous_fst) continuous_const
      (hF1c.comp continuous_snd) (hF2c.comp continuous_snd) hne_K).norm
  obtain ⟨M₁, hM₁_nn, hM₁⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z ∈ Metric.closedBall p₀ r ×ˢ D2, ‖gIntdω F z.1 a z.2‖ ≤ M₁ := by
    obtain ⟨z₂, _, hz₂⟩ := hK2.exists_isMaxOn hK2_ne hcont_intdω
    exact ⟨‖gIntdω F z₂.1 a z₂.2‖, norm_nonneg _, fun w hw => hz₂ hw⟩
  have hP_nonneg : 0 ≤ ‖p₀‖ + r := add_nonneg (norm_nonneg p₀) hr
  let Cout2 : ℝ := 4 * (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / c ^ 2
  refine ⟨max (25 * M₁) Cout2, le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro p hp x
  by_cases hx : x.1 ^ 2 + x.2 ^ 2 ≤ (2 : ℝ) ^ 2
  · have hle : ‖gIntdω F p a x‖ ≤ M₁ := hM₁ (p, x) ⟨hp, hx⟩
    have hsq : (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2 ≤ 25 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖gIntdω F p a x‖ * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2
        ≤ M₁ * 25 := mul_le_mul hle hsq (by positivity) hM₁_nn
      _ = 25 * M₁ := mul_comm _ _
      _ ≤ max (25 * M₁) Cout2 := le_max_left _ _
  · push Not at hx
    have hx1 : 1 < x.1 ^ 2 + x.2 ^ 2 := by nlinarith
    have hlbx := hlb p hp x
    have hns_pos : 0 < normSq (F x - p) := lt_of_lt_of_le (by positivity) hlbx
    have hdet_q := gauss_det_outer hF_std hr a hp hx1
    have heach : ∀ b : Fin 4,
        |dker4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) (-Pi.single b 1) 0 0 0| ≤
        (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2) := by
      intro b
      have hdet_b : |det4 (-Pi.single b 1) (Pi.single a 1) (gF₁ F x) (gF₂ F x)| ≤ 2 := by
        rw [gF₁_outer hF_std hx1, gF₂_outer hF_std hx1, det4_std]
        have ha2 : |(Pi.single a (1 : ℝ) : R4) 2| ≤ 1 := by by_cases h : (2 : Fin 4) = a <;> simp [h]
        have ha3 : |(Pi.single a (1 : ℝ) : R4) 3| ≤ 1 := by by_cases h : (3 : Fin 4) = a <;> simp [h]
        have hb2 : |((-Pi.single b (1 : ℝ)) : R4) 2| ≤ 1 := by by_cases h : (2 : Fin 4) = b <;> simp [h]
        have hb3 : |((-Pi.single b (1 : ℝ)) : R4) 3| ≤ 1 := by by_cases h : (3 : Fin 4) = b <;> simp [h]
        calc |((-Pi.single b (1 : ℝ)) : R4) 2 * (Pi.single a (1 : ℝ) : R4) 3 -
                ((-Pi.single b (1 : ℝ)) : R4) 3 * (Pi.single a (1 : ℝ) : R4) 2|
            ≤ |((-Pi.single b (1 : ℝ)) : R4) 2 * (Pi.single a (1 : ℝ) : R4) 3| +
              |((-Pi.single b (1 : ℝ)) : R4) 3 * (Pi.single a (1 : ℝ) : R4) 2| := abs_sub _ _
          _ = |((-Pi.single b (1 : ℝ)) : R4) 2| * |(Pi.single a (1 : ℝ) : R4) 3| +
              |((-Pi.single b (1 : ℝ)) : R4) 3| * |(Pi.single a (1 : ℝ) : R4) 2| := by simp [abs_mul]
          _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul hb2 ha3 (abs_nonneg _) zero_le_one)
              (mul_le_mul hb3 ha2 (abs_nonneg _) zero_le_one)
          _ = 2 := by ring
      have hdot_le : |dot4 (F x - p) (-Pi.single b 1)| ≤ (1 / c + 1) * normSq (F x - p) := by
        have hdot_eq : dot4 (F x - p) (-Pi.single b 1) = -((F x - p) b) := by
          unfold dot4; fin_cases b <;> simp
        rw [hdot_eq, abs_neg]
        have hsq_le : ((F x - p) b) ^ 2 ≤ normSq (F x - p) := by
          unfold normSq
          have h0 := sq_nonneg ((F x - p) 0); have h1 := sq_nonneg ((F x - p) 1)
          have h2 := sq_nonneg ((F x - p) 2); have h3 := sq_nonneg ((F x - p) 3)
          fin_cases b
          · change ((F x - p) 0) ^ 2 ≤ _; linarith
          · change ((F x - p) 1) ^ 2 ≤ _; linarith
          · change ((F x - p) 2) ^ 2 ≤ _; linarith
          · change ((F x - p) 3) ^ 2 ≤ _; linarith
        have h1_le : 1 ≤ (1 / c) * normSq (F x - p) := by
          have hcl : c ≤ normSq (F x - p) := by nlinarith [sq_nonneg x.1, sq_nonneg x.2, hlbx]
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos, one_mul]; exact hcl
        have habs_le : |(F x - p) b| ≤ 1 + ((F x - p) b) ^ 2 :=
          abs_le.mpr ⟨by nlinarith [sq_nonneg ((F x - p) b + 1)], by nlinarith [sq_nonneg ((F x - p) b - 1)]⟩
        linarith
      have hnum_le : |ker4Num (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) (-Pi.single b 1) 0 0 0| ≤
          (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) * normSq (F x - p) := by
        unfold ker4Num
        have hz1 : det4 (F x - p) 0 (gF₁ F x) (gF₂ F x) = 0 := by unfold det4; simp
        have hz2 : det4 (F x - p) (Pi.single a 1) 0 (gF₂ F x) = 0 := by unfold det4; simp
        have hz3 : det4 (F x - p) (Pi.single a 1) (gF₁ F x) 0 = 0 := by unfold det4; simp
        rw [hz1, hz2, hz3, add_zero, add_zero, add_zero]
        have hterm1 : |det4 (-Pi.single b 1) (Pi.single a 1) (gF₁ F x) (gF₂ F x) * normSq (F x - p)| ≤
            2 * normSq (F x - p) := by
          rw [abs_mul, abs_of_pos hns_pos]
          exact mul_le_mul_of_nonneg_right hdet_b hns_pos.le
        have hterm2 : |4 * dot4 (F x - p) (-Pi.single b 1) * det4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)| ≤
            (8 * (‖p₀‖ + r) * (1 / c + 1)) * normSq (F x - p) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have := mul_le_mul hdot_le hdet_q (abs_nonneg _) (by positivity)
          linarith
        calc |det4 (-Pi.single b 1) (Pi.single a 1) (gF₁ F x) (gF₂ F x) * normSq (F x - p) -
                4 * dot4 (F x - p) (-Pi.single b 1) * det4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)|
            ≤ |det4 (-Pi.single b 1) (Pi.single a 1) (gF₁ F x) (gF₂ F x) * normSq (F x - p)| +
              |4 * dot4 (F x - p) (-Pi.single b 1) * det4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x)| := abs_sub _ _
          _ ≤ 2 * normSq (F x - p) + (8 * (‖p₀‖ + r) * (1 / c + 1)) * normSq (F x - p) := add_le_add hterm1 hterm2
          _ = (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) * normSq (F x - p) := by ring
      unfold dker4
      rw [abs_div, abs_of_pos (pow_pos hns_pos 3)]
      have hden : c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2 ≤ (normSq (F x - p)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hlbx 2
        linarith [mul_pow c (1 + x.1 ^ 2 + x.2 ^ 2) 2]
      calc |ker4Num (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) (-Pi.single b 1) 0 0 0| / normSq (F x - p) ^ 3
          ≤ ((2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) * normSq (F x - p)) / normSq (F x - p) ^ 3 :=
            div_le_div_of_nonneg_right hnum_le (pow_nonneg hns_pos.le 3)
        _ = (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / normSq (F x - p) ^ 2 := by field_simp [hns_pos.ne']
        _ ≤ (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hsum_le : ‖gIntdω F p a x‖ ≤
        4 * ((2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)) := by
      calc ‖gIntdω F p a x‖
          ≤ ∑ b : Fin 4, |dker4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) (-Pi.single b 1) 0 0 0| :=
            norm_dker4P_le _ _ _ _
        _ ≤ ∑ _b : Fin 4, (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2) :=
            Finset.sum_le_sum fun b _ => heach b
        _ = 4 * ((2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)) := by simp
    calc ‖gIntdω F p a x‖
        ≤ 4 * ((2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / (c ^ 2 * (1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)) := hsum_le
      _ = Cout2 * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ := by
          dsimp [Cout2]
          rw [← mul_div_assoc, ← div_div, div_eq_mul_inv (4 * (2 + 8 * (‖p₀‖ + r) * (1 / c + 1)) / c ^ 2)]
      _ ≤ max (25 * M₁) Cout2 * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma gauss_dom_bounds {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (p₀ : R4) (r : ℝ) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ (Set.range F)ᶜ) (a : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ p ∈ Metric.closedBall p₀ r, ∀ x : ℝ × ℝ,
        ‖gIntω F p a x‖ ≤ C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹) ∧
      (∀ p ∈ Metric.closedBall p₀ r, ∀ x : ℝ × ℝ,
        ‖gIntdω F p a x‖ ≤ C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹) := by
  obtain ⟨C₁, hC₁, h1⟩ := gauss_dom_ω hF hF_std p₀ r hr hsub a
  obtain ⟨C₂, hC₂, h2⟩ := gauss_dom_dω hF hF_std p₀ r hr hsub a
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro p hp x; exact (h1 p hp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro p hp x; exact (h2 p hp x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma gIntω_cont_x {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a : Fin 4) : Continuous (gIntω F p a) :=
  continuousOn_univ.mp (continuousOn_ker4 (hF.continuous.sub continuous_const) continuous_const
    (gF₁_cont hF) (gF₂_cont hF)
    (fun x _ => ((normSq_pos_iff _).mpr (sub_ne_zero.mpr fun h => hp ⟨x, h⟩)).ne'))

private lemma gIntdω_cont_x {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a : Fin 4) : Continuous (gIntdω F p a) :=
  continuousOn_univ.mp (continuousOn_dker4P (hF.continuous.sub continuous_const) continuous_const
    (gF₁_cont hF) (gF₂_cont hF)
    (fun x _ => ((normSq_pos_iff _).mpr (sub_ne_zero.mpr fun h => hp ⟨x, h⟩)).ne'))

private lemma gIntω_int {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a : Fin 4) : Integrable (gIntω F p a) (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨C, _, hC, _⟩ := gauss_dom_bounds hF hF_std p 0 le_rfl (by simpa using hp) a
  exact (integrable_inv_sq_prod.const_mul C).mono' (gIntω_cont_x hF hp a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC p (Metric.mem_closedBall_self le_rfl) x)

private lemma gIntdω_int {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a : Fin 4) : Integrable (gIntdω F p a) (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨C, _, _, hC⟩ := gauss_dom_bounds hF hF_std p 0 le_rfl (by simpa using hp) a
  exact (integrable_inv_sq_prod.const_mul C).mono' (gIntdω_cont_x hF hp a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC p (Metric.mem_closedBall_self le_rfl) x)

private lemma gauss_hasFDerivAt {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a : Fin 4) :
    HasFDerivAt (fun q => gω F q a) (gdω F p a) p := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (gauss_isOpen_compl hF hF_std) p hp
  have hcb : Metric.closedBall p (r / 2) ⊆ (Set.range F)ᶜ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  obtain ⟨C, _, _, hCd⟩ := gauss_dom_bounds hF hF_std p (r / 2) (by linarith) hcb a
  have hball_nhds : Metric.ball p (r / 2) ∈ 𝓝 p := Metric.ball_mem_nhds p (by linarith)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p (r / 2)) (bound := fun x => C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹)
    hball_nhds
    (Filter.eventually_of_mem hball_nhds fun q hq =>
      (gIntω_cont_x hF (hcb (Metric.ball_subset_closedBall hq)) a).aestronglyMeasurable)
    (gIntω_int hF hF_std hp a)
    (gIntdω_cont_x hF hp a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x q hq => hCd q (Metric.ball_subset_closedBall hq) x)
    (integrable_inv_sq_prod.const_mul C)
    (Filter.Eventually.of_forall fun x q hq =>
      hasFDerivAt_ker4_sub (F x) (Pi.single a 1) (gF₁ F x) (gF₂ F x) q
        ((normSq_pos_iff _).mpr (sub_ne_zero.mpr fun h =>
          hcb (Metric.ball_subset_closedBall hq) ⟨x, h⟩)).ne')

private lemma gauss_dω_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (a : Fin 4) : ContinuousOn (fun p => gdω F p a) (Set.range F)ᶜ := by
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (gauss_isOpen_compl hF hF_std) p hp
  have hcb : Metric.closedBall p (r / 2) ⊆ (Set.range F)ᶜ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  obtain ⟨C, _, _, hCd⟩ := gauss_dom_bounds hF hF_std p (r / 2) (by linarith) hcb a
  have hcont_ball : ContinuousOn (fun q => gdω F q a) (Metric.closedBall p (r / 2)) := by
    refine continuousOn_of_dominated
      (bound := fun x => C * ((1 + x.1 ^ 2 + x.2 ^ 2) ^ 2)⁻¹) ?_ ?_
      (integrable_inv_sq_prod.const_mul C) ?_
    · intro q hq; exact (gIntdω_cont_x hF (hcb hq) a).aestronglyMeasurable
    · intro q hq; exact Filter.Eventually.of_forall fun x => hCd q hq x
    · refine Filter.Eventually.of_forall fun x => ?_
      exact continuousOn_dker4P (continuous_const.sub continuous_id) continuous_const
        continuous_const continuous_const
        (fun q hq => ((normSq_pos_iff _).mpr (sub_ne_zero.mpr fun h => hcb hq ⟨x, h⟩)).ne')
  exact (hcont_ball.continuousAt (Metric.closedBall_mem_nhds p (by linarith))).continuousWithinAt

private lemma gauss_dω_apply {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a b : Fin 4) :
    gdω F p a (Pi.single b 1) =
    ∫ x : ℝ × ℝ, dker4 (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) (-Pi.single b 1) 0 0 0 := by
  change (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)) (∫ x : ℝ × ℝ, gIntdω F p a x) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).integral_comp_comm (gIntdω_int hF hF_std hp a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact dker4P_single (F x - p) (Pi.single a 1) (gF₁ F x) (gF₂ F x) b

private lemma gauss_closed {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {p : R4} (hp : p ∈ (Set.range F)ᶜ) (a b : Fin 4) :
    gdω F p a (Pi.single b 1) = gdω F p b (Pi.single a 1) := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  have hF12c := gF₁₂_cont hF; have hF21c := gF₂₁_cont hF
  let ea : R4 := Pi.single a 1
  let eb : R4 := Pi.single b 1
  let diffF (x : ℝ × ℝ) : ℝ :=
    dker4 (F x - p) ea (gF₁ F x) (gF₂ F x) (-eb) 0 0 0 -
    dker4 (F x - p) eb (gF₁ F x) (gF₂ F x) (-ea) 0 0 0
  have ha_int : Integrable (fun x => dker4 (F x - p) ea (gF₁ F x) (gF₂ F x) (-eb) 0 0 0)
      (volume : Measure (ℝ × ℝ)) := by
    have := (ContinuousLinearMap.apply ℝ ℝ eb).integrable_comp (gIntdω_int hF hF_std hp a)
    simpa [gIntdω, dker4P_single, ea, eb] using this
  have hb_int : Integrable (fun x => dker4 (F x - p) eb (gF₁ F x) (gF₂ F x) (-ea) 0 0 0)
      (volume : Measure (ℝ × ℝ)) := by
    have := (ContinuousLinearMap.apply ℝ ℝ ea).integrable_comp (gIntdω_int hF hF_std hp b)
    simpa [gIntdω, dker4P_single, ea, eb] using this
  have hdiff_int : Integrable diffF (volume : Measure (ℝ × ℝ)) := ha_int.sub hb_int
  have hdiff_eq : gdω F p a eb - gdω F p b ea = ∫ x : ℝ × ℝ, diffF x := by
    rw [gauss_dω_apply hF hF_std hp a b, gauss_dω_apply hF hF_std hp b a, ← integral_sub ha_int hb_int]
  let W₁ (x : ℝ × ℝ) : ℝ := ker4 (F x - p) ea eb (gF₂ F x)
  let W₂ (x : ℝ × ℝ) : ℝ := ker4 (F x - p) ea eb (gF₁ F x)
  let dW₁ (x : ℝ × ℝ) : ℝ := dker4 (F x - p) ea eb (gF₂ F x) (gF₁ F x) 0 0 (gF₂₁ F x)
  let dW₂ (x : ℝ × ℝ) : ℝ := dker4 (F x - p) ea eb (gF₁ F x) (gF₂ F x) 0 0 (gF₁₂ F x)
  have hptwise : ∀ x : ℝ × ℝ, diffF x = dW₂ x - dW₁ x := fun x => by
    have hm := master_div_zero (F x - p) (-ea) (-eb) (gF₁ F x) (gF₂ F x) 0 0 0 0 0 (gF₁₂ F x)
    dsimp [diffF, dW₁, dW₂]
    rw [← gF₁₂_eq_gF₂₁ hF x]
    have h1 : dker4 (F x - p) (-eb) (gF₁ F x) (gF₂ F x) (-ea) 0 0 0 =
        -dker4 (F x - p) eb (gF₁ F x) (gF₂ F x) (-ea) 0 0 0 := by
      unfold dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have h2 : dker4 (F x - p) (-ea) (gF₁ F x) (gF₂ F x) (-eb) 0 0 0 =
        -dker4 (F x - p) ea (gF₁ F x) (gF₂ F x) (-eb) 0 0 0 := by
      unfold dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have h3 : dker4 (F x - p) (-ea) (-eb) (gF₂ F x) (gF₁ F x) 0 0 (gF₁₂ F x) =
        dker4 (F x - p) ea eb (gF₂ F x) (gF₁ F x) 0 0 (gF₁₂ F x) := by
      unfold dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have h4 : dker4 (F x - p) (-ea) (-eb) (gF₁ F x) (gF₂ F x) 0 0 (gF₁₂ F x) =
        dker4 (F x - p) ea eb (gF₁ F x) (gF₂ F x) 0 0 (gF₁₂ F x) := by
      unfold dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    rw [h1, h2, h3, h4] at hm
    linarith
  let box (N : ℕ) : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)
  have htend1 : Tendsto (fun N : ℕ => ∫ x in box N, diffF x) atTop (𝓝 (∫ x : ℝ × ℝ, diffF x)) := by
    have hrewrite : ∀ N : ℕ, ∫ x in box N, diffF x = ∫ x : ℝ × ℝ, (box N).indicator diffF x :=
      fun N => (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖diffF x‖) ?_ hdiff_int.norm ?_ ?_
    · intro N; exact hdiff_int.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc)
    · intro N; filter_upwards with x
      by_cases hx : x ∈ box N
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · filter_upwards with x
      have hev : ∀ᶠ N : ℕ in atTop, x ∈ box N := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max |x.1| |x.2|)
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have h1 : |x.1| ≤ N := le_trans (le_max_left _ _) (le_trans hN₀.le (Nat.cast_le.mpr hN))
        have h2 : |x.2| ≤ N := le_trans (le_max_right _ _) (le_trans hN₀.le (Nat.cast_le.mpr hN))
        exact ⟨abs_le.mp h1, abs_le.mp h2⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with N hN
      exact (Set.indicator_of_mem hN diffF).symm
  obtain ⟨c, hc_pos, hlb⟩ := gauss_normSq_lb hF hF_std p 0 le_rfl (by simpa using hp)
  have hlb_p : ∀ x : ℝ × ℝ, c * (1 + x.1 ^ 2 + x.2 ^ 2) ≤ normSq (F x - p) :=
    fun x => hlb p (Metric.mem_closedBall_self le_rfl) x
  have hne_all : ∀ x : ℝ × ℝ, normSq (F x - p) ≠ 0 := fun x =>
    (lt_of_lt_of_le (by positivity) (hlb_p x)).ne'
  have hdW₁_cont : Continuous dW₁ :=
    continuousOn_univ.mp (continuousOn_dker4 (hFc.sub continuous_const) continuous_const continuous_const
      hF2c hF1c continuous_const continuous_const hF21c (fun x _ => hne_all x))
  have hdW₂_cont : Continuous dW₂ :=
    continuousOn_univ.mp (continuousOn_dker4 (hFc.sub continuous_const) continuous_const continuous_const
      hF1c hF2c continuous_const continuous_const hF12c (fun x _ => hne_all x))
  have hbox_eq : ∀ N : ℕ, 2 ≤ N →
      |∫ x in box N, diffF x| ≤ 192 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 3) := by
    intro N hN
    have hR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hR_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hbox_comp : IsCompact (box N) := isCompact_Icc.prod isCompact_Icc
    have h1_int : IntegrableOn dW₁ (box N) := hdW₁_cont.continuousOn.integrableOn_compact hbox_comp
    have h2_int : IntegrableOn dW₂ (box N) := hdW₂_cont.continuousOn.integrableOn_compact hbox_comp
    have hsplit : ∫ x in box N, diffF x = (∫ x in box N, dW₂ x) - (∫ x in box N, dW₁ x) := by
      rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun x _ => hptwise x),
          integral_sub h2_int h1_int]
    have hle_R : -(N : ℝ) ≤ (N : ℝ) := by linarith
    have hint_W₂ : ∫ x in box N, dW₂ x =
        ∫ s in (-(N : ℝ))..(N : ℝ), (W₂ (s, N) - W₂ (s, -N)) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
          setIntegral_prod dW₂ h2_int]
      have hIcc_eq_Ioc : ∀ f : ℝ → ℝ, ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ), f t =
          ∫ t in (-(N : ℝ))..(N : ℝ), f t := fun f => by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle_R]
      simp_rw [hIcc_eq_Ioc]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hftc : ∀ t ∈ Set.uIcc (-(N : ℝ)) (N : ℝ), HasDerivAt (fun y => W₂ (s, y)) (dW₂ (s, t)) t := by
        intro t _; dsimp [W₂, dW₂]
        exact hasDerivAt_ker4 (fun k => (hasDerivAt_F_x2 hF s t k).sub_const (p k))
          (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
          (fun k => hasDerivAt_F1_x2 hF s t k) (hne_all (s, t))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        ((hdW₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have hint_W₁ : ∫ x in box N, dW₁ x =
        ∫ t in (-(N : ℝ))..(N : ℝ), (W₁ (N, t) - W₁ (-N, t)) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
          ← setIntegral_prod_swap,
          setIntegral_prod (fun z : ℝ × ℝ => dW₁ z.swap)
            ((hdW₁_cont.comp continuous_swap).continuousOn.integrableOn_compact hbox_comp)]
      have hIcc_eq_Ioc : ∀ f : ℝ → ℝ, ∫ s in Set.Icc (-(N : ℝ)) (N : ℝ), f s =
          ∫ s in (-(N : ℝ))..(N : ℝ), f s := fun f => by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle_R]
      simp_rw [hIcc_eq_Ioc]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hftc : ∀ s ∈ Set.uIcc (-(N : ℝ)) (N : ℝ), HasDerivAt (fun x => W₁ (x, t)) (dW₁ (s, t)) s := by
        intro s _; dsimp [W₁, dW₁]
        exact hasDerivAt_ker4 (fun k => (hasDerivAt_F_x1 hF s t k).sub_const (p k))
          (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
          (fun k => hasDerivAt_F2_x1 hF s t k) (hne_all (s, t))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        ((hdW₁_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    have hbd_pt : ∀ x : ℝ × ℝ, |x.1| ≤ N → |x.2| ≤ N → (N : ℝ) ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 →
        |W₁ x| ≤ 24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) ∧
        |W₂ x| ≤ 24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) := by
      intro x hx1 hx2 hrad
      have hrad1 : 1 < x.1 ^ 2 + x.2 ^ 2 := by nlinarith
      have hFx : F x = ![x.1, x.2, 0, 0] := hF_std x (le_of_lt hrad1)
      have hq_le : ∀ i : Fin 4, |(F x - p) i| ≤ (N : ℝ) + ‖p‖ := fun i => by
        rw [hFx]
        fin_cases i
        · have hpi : |p 0| ≤ ‖p‖ := norm_le_pi_norm p 0
          change |x.1 - p 0| ≤ (N : ℝ) + ‖p‖; exact (abs_sub _ _).trans (add_le_add hx1 hpi)
        · have hpi : |p 1| ≤ ‖p‖ := norm_le_pi_norm p 1
          change |x.2 - p 1| ≤ (N : ℝ) + ‖p‖; exact (abs_sub _ _).trans (add_le_add hx2 hpi)
        · have hpi : |p 2| ≤ ‖p‖ := norm_le_pi_norm p 2
          change |0 - p 2| ≤ (N : ℝ) + ‖p‖; rw [zero_sub, abs_neg]; linarith [hpi, hR_pos]
        · have hpi : |p 3| ≤ ‖p‖ := norm_le_pi_norm p 3
          change |0 - p 3| ≤ (N : ℝ) + ‖p‖; rw [zero_sub, abs_neg]; linarith [hpi, hR_pos]
      have hea_le : ∀ i : Fin 4, |ea i| ≤ 1 := fun i => by dsimp [ea]; by_cases h : i = a <;> simp [h]
      have heb_le : ∀ i : Fin 4, |eb i| ≤ 1 := fun i => by dsimp [eb]; by_cases h : i = b <;> simp [h]
      have hF1_le : ∀ i : Fin 4, |gF₁ F x i| ≤ 1 := fun i => by rw [gF₁_outer hF_std hrad1]; fin_cases i <;> norm_num
      have hF2_le : ∀ i : Fin 4, |gF₂ F x i| ≤ 1 := fun i => by rw [gF₂_outer hF_std hrad1]; fin_cases i <;> norm_num
      have hns_lb : c * (N : ℝ) ^ 2 ≤ normSq (F x - p) := by have := hlb_p x; nlinarith
      have hns_pos : 0 < normSq (F x - p) := lt_of_lt_of_le (by positivity) hns_lb
      have hden : c ^ 2 * (N : ℝ) ^ 4 ≤ (normSq (F x - p)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hns_lb 2
        linarith [show (c * (N : ℝ) ^ 2) ^ 2 = c ^ 2 * (N : ℝ) ^ 4 by ring]
      constructor
      · dsimp [W₁, ker4]; rw [abs_div, abs_of_pos (pow_pos hns_pos 2)]
        exact div_le_div₀ (by positivity) (abs_det4_le _ _ _ _ (by positivity) hq_le hea_le heb_le hF2_le)
          (by positivity) hden
      · dsimp [W₂, ker4]; rw [abs_div, abs_of_pos (pow_pos hns_pos 2)]
        exact div_le_div₀ (by positivity) (abs_det4_le _ _ _ _ (by positivity) hq_le hea_le heb_le hF1_le)
          (by positivity) hden
    let Bval : ℝ := 48 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4)
    have hI2 : |∫ s in (-(N : ℝ))..(N : ℝ), (W₂ (s, N) - W₂ (s, -N))| ≤ Bval * |(N : ℝ) - -(N : ℝ)| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := Bval) fun s hs => by
        rw [Set.uIoc_of_le hle_R] at hs
        have hs_abs : |s| ≤ N := abs_le.mpr ⟨le_of_lt hs.1, hs.2⟩
        have hp1 := (hbd_pt (s, N) hs_abs (by simp [abs_of_pos hR_pos]) (by nlinarith [sq_nonneg s])).2
        have hp2 := (hbd_pt (s, -N) hs_abs (by simp [abs_of_pos hR_pos]) (by nlinarith [sq_nonneg s])).2
        rw [Real.norm_eq_abs]
        calc |W₂ (s, N) - W₂ (s, -N)| ≤ |W₂ (s, N)| + |W₂ (s, -N)| := abs_sub _ _
          _ ≤ 24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) +
              24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) := add_le_add hp1 hp2
          _ = Bval := by dsimp [Bval]; ring
    have hI1 : |∫ t in (-(N : ℝ))..(N : ℝ), (W₁ (N, t) - W₁ (-N, t))| ≤ Bval * |(N : ℝ) - -(N : ℝ)| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := Bval) fun t ht => by
        rw [Set.uIoc_of_le hle_R] at ht
        have ht_abs : |t| ≤ N := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
        have hp1 := (hbd_pt (N, t) (by simp [abs_of_pos hR_pos]) ht_abs (by nlinarith [sq_nonneg t])).1
        have hp2 := (hbd_pt (-N, t) (by simp [abs_of_pos hR_pos]) ht_abs (by nlinarith [sq_nonneg t])).1
        rw [Real.norm_eq_abs]
        calc |W₁ (N, t) - W₁ (-N, t)| ≤ |W₁ (N, t)| + |W₁ (-N, t)| := abs_sub _ _
          _ ≤ 24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) +
              24 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 4) := add_le_add hp1 hp2
          _ = Bval := by dsimp [Bval]; ring
    rw [hsplit, hint_W₂, hint_W₁]
    have hlen : |(N : ℝ) - -(N : ℝ)| = 2 * (N : ℝ) := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hI1 hI2
    calc |(∫ s in (-(N : ℝ))..(N : ℝ), (W₂ (s, N) - W₂ (s, -N))) -
          (∫ t in (-(N : ℝ))..(N : ℝ), (W₁ (N, t) - W₁ (-N, t)))|
        ≤ |∫ s in (-(N : ℝ))..(N : ℝ), (W₂ (s, N) - W₂ (s, -N))| +
          |∫ t in (-(N : ℝ))..(N : ℝ), (W₁ (N, t) - W₁ (-N, t))| := abs_sub _ _
      _ ≤ Bval * (2 * N) + Bval * (2 * N) := add_le_add hI2 hI1
      _ = 192 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 3) := by
          dsimp [Bval]; field_simp [hR_pos.ne', hc_pos.ne']; ring
  have htend0 : Tendsto (fun N : ℕ => ∫ x in box N, diffF x) atTop (𝓝 0) := by
    have hbound0 : Tendsto (fun N : ℕ => 192 * ((N : ℝ) + ‖p‖) / (c ^ 2 * (N : ℝ) ^ 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (192 / c ^ 2) * (1 / ((N : ℝ) ^ 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp
          tendsto_natCast_atTop_atTop |>.const_mul (192 / c ^ 2)
      have h2 : Tendsto (fun N : ℕ => (192 * ‖p‖ / c ^ 2) * (1 / ((N : ℝ) ^ 3))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))).comp
          tendsto_natCast_atTop_atTop |>.const_mul (192 * ‖p‖ / c ^ 2)
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNpos, hc_pos.ne']
    refine squeeze_zero_norm' ?_ hbound0
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    simpa [Real.norm_eq_abs] using hbox_eq N hN
  have hzero : ∫ x : ℝ × ℝ, diffF x = 0 := tendsto_nhds_unique htend1 htend0
  linarith [hdiff_eq]

private noncomputable def homH (F : ℝ × ℝ → R4) (s : ℝ) (x : ℝ × ℝ) : R4 :=
  (1 - s) • F x + s • ![x.1, x.2, 0, 0]

private noncomputable def homH₁ (F : ℝ × ℝ → R4) (s : ℝ) (x : ℝ × ℝ) : R4 :=
  (1 - s) • gF₁ F x + s • ![1, 0, 0, 0]

private noncomputable def homH₂ (F : ℝ × ℝ → R4) (s : ℝ) (x : ℝ × ℝ) : R4 :=
  (1 - s) • gF₂ F x + s • ![0, 1, 0, 0]

private lemma homH_ne_merF {F : ℝ × ℝ → R4}
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1)
    {t₀ : ℝ} (ht₀ : 1 < t₀ ^ 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (x : ℝ × ℝ) :
    homH F s x ≠ merF t₀ t := by
  intro heq
  by_cases hx : 1 ≤ x.1 ^ 2 + x.2 ^ 2
  · have hHx : homH F s x = ![x.1, x.2, 0, 0] := by
      dsimp [homH]; rw [hF_std x hx]
      ext i; fin_cases i <;> simp <;> ring
    have h2 := congrFun (hHx.symm.trans heq) 2
    have h3 := congrFun (hHx.symm.trans heq) 3
    simp [merF] at h2 h3
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    nlinarith
  · push Not at hx
    have hcyl := hF_cyl x hx
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp [homH, merF] at h0 h1
    have hconv0 : ((1 - s) * F x 0 + s * x.1) ^ 2 ≤ (1 - s) * F x 0 ^ 2 + s * x.1 ^ 2 := by
      have : 0 ≤ s * (1 - s) * (F x 0 - x.1) ^ 2 := mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) (sq_nonneg _)
      nlinarith
    have hconv1 : ((1 - s) * F x 1 + s * x.2) ^ 2 ≤ (1 - s) * F x 1 ^ 2 + s * x.2 ^ 2 := by
      have : 0 ≤ s * (1 - s) * (F x 1 - x.2) ^ 2 := mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) (sq_nonneg _)
      nlinarith
    have hlt1 : ((1 - s) * F x 0 + s * x.1) ^ 2 + ((1 - s) * F x 1 + s * x.2) ^ 2 < 1 := by
      by_cases hs0 : s = 0
      · subst hs0; linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        nlinarith [hs.1, hs.2, hs_pos]
    rw [h0, h1] at hlt1
    nlinarith

private lemma cont3_iter_integrable {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2,
      IntervalIntegrable (fun x₂ => f t x₁ x₂) volume (-2) 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x₁ => ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) volume (-2) 2) ∧
    IntervalIntegrable (fun t => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) volume 0 1 := by
  let K₀ : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨z0, _, hz0⟩ := hK₀_comp.exists_isMaxOn
    ⟨(0, (0, 0)), ⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hf.norm
  let Mf := ‖f z0.1 z0.2.1 z0.2.2‖
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2,
      IntervalIntegrable (fun x₂ => f t x₁ x₂) volume (-2) 2 := fun t ht x₁ hx₁ =>
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun x₂ hx₂ => ⟨ht, hx₁, hx₂⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in (-2 : ℝ)..2, f p.1 p.2 x₂)
      (Set.Icc 0 1 ×ˢ Set.Icc (-2) 2) := by
    have hrw : ∀ p : ℝ × ℝ, ∫ x₂ in (-2 : ℝ)..2, f p.1 p.2 x₂ = ∫ x₂ in Set.Ioc (-2 : ℝ) 2, f p.1 p.2 x₂ :=
      fun p => intervalIntegral.integral_of_le (by norm_num)
    simp_rw [hrw]
    refine continuousOn_of_dominated (bound := fun _ => Mf) ?_ ?_ (integrable_const Mf) ?_
    · intro p hp
      exact ((hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun x₂ hx₂ => ⟨hp.1, hp.2, hx₂⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro p hp
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₂ hx₂ =>
        hz0 (show (p.1, (p.2, x₂)) ∈ K₀ from ⟨hp.1, hp.2, Set.Ioc_subset_Icc_self hx₂⟩)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₂ hx₂ =>
        hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          (fun p hp => ⟨hp.1, hp.2, Set.Ioc_subset_Icc_self hx₂⟩)
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x₁ => ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) volume (-2) 2 := fun t ht =>
    (hc1.comp (continuous_const.prodMk continuous_id).continuousOn (fun x₁ hx₁ => ⟨ht, hx₁⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hc2 : ContinuousOn (fun t => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) (Set.Icc 0 1) := by
    have hrw : ∀ t : ℝ, (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) =
        ∫ x₁ in Set.Ioc (-2 : ℝ) 2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂ :=
      fun t => intervalIntegral.integral_of_le (by norm_num)
    simp_rw [hrw]
    refine continuousOn_of_dominated (bound := fun _ => 4 * Mf) ?_ ?_ (integrable_const (4 * Mf)) ?_
    · intro t ht
      exact (((hc1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x₁ hx₁ => ⟨ht, hx₁⟩)).mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x₁ hx₁ => ?_
      have hu2 : Set.uIoc (-2 : ℝ) 2 = Set.Ioc (-2) 2 := Set.uIoc_of_le (by norm_num)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf) fun x₂ hx₂ =>
        hz0 (show (t, (x₁, x₂)) ∈ K₀ from ⟨ht, Set.Ioc_subset_Icc_self hx₁, Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₂)⟩)
      have h4 : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
      rw [h4] at hle; linarith
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₁ hx₁ =>
        hc1.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hx₁⟩)
  exact ⟨h1, h2, hc2.intervalIntegrable_of_Icc zero_le_one⟩

private noncomputable def boxdH (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := ![x.1, x.2, 0, 0] - F x
private noncomputable def boxdH₁ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := ![1, 0, 0, 0] - gF₁ F x
private noncomputable def boxdH₂ (F : ℝ × ℝ → R4) (x : ℝ × ℝ) : R4 := ![0, 1, 0, 0] - gF₂ F x
private noncomputable def boxH₁₂ (F : ℝ × ℝ → R4) (s : ℝ) (x : ℝ × ℝ) : R4 := (1 - s) • gF₁₂ F x

private noncomputable def boxK (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  ker4 (homH F s (x₁, x₂) - merF t₀ t) (merD t) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))

private noncomputable def boxdKs (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  dker4 (homH F s (x₁, x₂) - merF t₀ t) (merD t) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))
    (boxdH F (x₁, x₂)) 0 (boxdH₁ F (x₁, x₂)) (boxdH₂ F (x₁, x₂))

private lemma continuous_merF (t₀ : ℝ) : Continuous (merF t₀) := by
  unfold merF; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop

private lemma continuous_merD : Continuous merD := by
  unfold merD; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop

private lemma continuous_stdPlane : Continuous (fun x : ℝ × ℝ => (![x.1, x.2, 0, 0] : R4)) := by
  refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop

private lemma intervalIntegral_neg_sub_add {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) :
    (∫ x in a..b, -f x - g x + h x) = -(∫ x in a..b, f x) - (∫ x in a..b, g x) + (∫ x in a..b, h x) := by
  have h1 : IntervalIntegrable (fun x => -f x) volume a b := hf.neg
  have h2 : IntervalIntegrable (fun x => -f x - g x) volume a b := h1.sub hg
  rw [intervalIntegral.integral_add h2 hh, intervalIntegral.integral_sub h1 hg, intervalIntegral.integral_neg]

private lemma box_int1_cont {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in (-2 : ℝ)..2, f p.1 p.2 x₂)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2) := by
  have hK₀ : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)).Nonempty :=
    ⟨(0, (0, 0)), ⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨z0, _, hz0⟩ := hK₀.exists_isMaxOn hne hf.norm
  let M : ℝ := ‖f z0.1 z0.2.1 z0.2.2‖
  have hM : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2), ‖f z.1 z.2.1 z.2.2‖ ≤ M :=
    fun w hw => hz0 hw
  have hrw : ∀ p : ℝ × ℝ, (∫ x₂ in (-2 : ℝ)..2, f p.1 p.2 x₂) = ∫ x₂ in Set.Ioc (-2 : ℝ) 2, f p.1 p.2 x₂ :=
    fun p => intervalIntegral.integral_of_le (by norm_num)
  simp_rw [hrw]
  refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro p hp
    exact ((hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun x₂ hx₂ => ⟨hp.1, hp.2, hx₂⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro p hp
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₂ hx₂ =>
      hM (p.1, (p.2, x₂)) ⟨hp.1, hp.2, Set.Ioc_subset_Icc_self hx₂⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₂ hx₂ =>
      hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        (fun p hp => ⟨hp.1, hp.2, Set.Ioc_subset_Icc_self hx₂⟩)

private lemma box_int2_cont {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2)) :
    ContinuousOn (fun t : ℝ => ∫ x₁ in (-2 : ℝ)..2, g t x₁) (Set.Icc (0 : ℝ) 1) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p0, _, hp0⟩ := hK.exists_isMaxOn hne hg.norm
  let M : ℝ := ‖g p0.1 p0.2‖
  have hM : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2, ‖g p.1 p.2‖ ≤ M := fun w hw => hp0 hw
  have hrw : ∀ t : ℝ, (∫ x₁ in (-2 : ℝ)..2, g t x₁) = ∫ x₁ in Set.Ioc (-2 : ℝ) 2, g t x₁ :=
    fun t => intervalIntegral.integral_of_le (by norm_num)
  simp_rw [hrw]
  refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro t ht
    exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x₁ hx₁ => ⟨ht, hx₁⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro t ht
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₁ hx₁ =>
      hM (t, x₁) ⟨ht, Set.Ioc_subset_Icc_self hx₁⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x₁ hx₁ =>
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hx₁⟩)

private lemma cont3_swap_23 {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) =
    ∫ x₂ in (-2 : ℝ)..2, ∫ x₁ in (-2 : ℝ)..2, f t x₁ x₂ := by
  have hc : ContinuousOn (Function.uncurry (fun x₁ x₂ => f t x₁ x₂))
      (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨ht, hp.1, hp.2⟩)
  have hsub : Set.uIoc (-2 : ℝ) 2 ×ˢ Set.uIoc (-2 : ℝ) 2 ⊆ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact intervalIntegral_intervalIntegral_swap
    ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub)

private lemma cont3_swap_12 {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) =
    ∫ x₁ in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..1, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂ := by
  have hc1 := box_int1_cont hf
  have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-2 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2 := by
    rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le (by norm_num)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact intervalIntegral_intervalIntegral_swap
    ((hc1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub)

private lemma cont3_swap_13 {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)))
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-2 : ℝ) 2) :
    (∫ t in (0 : ℝ)..1, ∫ x₂ in (-2 : ℝ)..2, f t x₁ x₂) =
    ∫ x₂ in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..1, f t x₁ x₂ := by
  have hc : ContinuousOn (Function.uncurry (fun t x₂ => f t x₁ x₂))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2) :=
    hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, hx₁, hp.2⟩)
  have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-2 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2 := by
    rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le (by norm_num)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact intervalIntegral_intervalIntegral_swap
    ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub)

private noncomputable def boxA (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  ker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))

private noncomputable def boxB (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  ker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (merD t) (homH₂ F s (x₁, x₂))

private noncomputable def boxC (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  ker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (merD t) (homH₁ F s (x₁, x₂))

private noncomputable def boxdAt (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  dker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))
    (-merD t) 0 0 0

private noncomputable def boxdBx1 (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  dker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (merD t) (homH₂ F s (x₁, x₂))
    (homH₁ F s (x₁, x₂)) (boxdH₁ F (x₁, x₂)) 0 (boxH₁₂ F s (x₁, x₂))

private noncomputable def boxdCx2 (F : ℝ × ℝ → R4) (t₀ s t x₁ x₂ : ℝ) : ℝ :=
  dker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (merD t) (homH₁ F s (x₁, x₂))
    (homH₂ F s (x₁, x₂)) (boxdH₂ F (x₁, x₂)) 0 (boxH₁₂ F s (x₁, x₂))

private lemma continuous_pos_extend {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {Φ : ℝ → α → ℝ} (hΦ : Continuous (fun p : ℝ × α => Φ p.1 p.2))
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ K, 0 < Φ s a) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ s ∈ Set.Icc (-δ') (1 + δ'), ∀ a ∈ K, 0 < Φ s a := by
  have hopen : IsOpen {p : ℝ × α | 0 < Φ p.1 p.2} := isOpen_lt continuous_const hΦ
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ K ⊆ {p : ℝ × α | 0 < Φ p.1 p.2} := fun p hp => hpos p.1 hp.1 p.2 hp.2
  obtain ⟨U, V, hU, _, hIU, hKV, hUV⟩ := generalized_tube_lemma isCompact_Icc hK hopen hsub
  obtain ⟨δ₀, hδ₀, hB₀⟩ := Metric.isOpen_iff.mp hU 0 (hIU ⟨le_rfl, zero_le_one⟩)
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU 1 (hIU ⟨zero_le_one, le_rfl⟩)
  refine ⟨min (δ₀ / 2) (δ₁ / 2), lt_min (by linarith) (by linarith), fun s hs a ha => ?_⟩
  have hsU : s ∈ U := by
    by_cases h0 : s < 0
    · exact hB₀ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]; linarith [hs.1, min_le_left (δ₀ / 2) (δ₁ / 2)])
    · push Not at h0
      by_cases h1 : s ≤ 1
      · exact hIU ⟨h0, h1⟩
      · push Not at h1
        exact hB₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2, min_le_right (δ₀ / 2) (δ₁ / 2)])
  exact hUV (show (s, a) ∈ U ×ˢ V from ⟨hsU, hKV ha⟩)

private lemma gauss_box_ext_pos {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1)
    {t₀ : ℝ} (ht₀ : 1 < t₀ ^ 2) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ s ∈ Set.Icc (-δ') (1 + δ'), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
          0 < normSq (homH F s (x₁, x₂) - merF t₀ t) := by
  have hFc := hF.continuous
  let K₀ : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hH_c : Continuous (fun z : ℝ × (ℝ × (ℝ × ℝ)) => homH F z.1 z.2.2 - merF t₀ z.2.1) :=
    (((continuous_const.sub continuous_fst).smul (hFc.comp (continuous_snd.comp continuous_snd))).add
      (continuous_fst.smul (continuous_stdPlane.comp (continuous_snd.comp continuous_snd)))).sub
      ((continuous_merF t₀).comp (continuous_fst.comp continuous_snd))
  have hΦ_cont : Continuous (fun z : ℝ × (ℝ × (ℝ × ℝ)) => normSq (homH F z.1 z.2.2 - merF t₀ z.2.1)) :=
    continuous_normSq hH_c
  obtain ⟨δ', hδ', hall⟩ := continuous_pos_extend hK₀_comp
    (Φ := fun s (a : ℝ × (ℝ × ℝ)) => normSq (homH F s a.2 - merF t₀ a.1)) hΦ_cont
    (fun s hs a _ => (normSq_pos_iff _).mpr (sub_ne_zero.mpr (homH_ne_merF hF_std hF_cyl ht₀ hs a.1 a.2)))
  exact ⟨δ', hδ', fun s hs t ht x₁ hx₁ x₂ hx₂ => hall s hs (t, (x₁, x₂)) ⟨ht, hx₁, hx₂⟩⟩

private lemma gauss_box_K_cont {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    {t₀ δ' : ℝ}
    (hH_pos_ext : ∀ s ∈ Set.Icc (-δ') (1 + δ'), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
        0 < normSq (homH F s (x₁, x₂) - merF t₀ t)) :
    ContinuousOn (fun z : ℝ × (ℝ × (ℝ × ℝ)) => boxK F t₀ z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Set.Icc (-δ') (1 + δ') ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) ∧
    ContinuousOn (fun z : ℝ × (ℝ × (ℝ × ℝ)) => boxdKs F t₀ z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Set.Icc (-δ') (1 + δ') ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  have hH_c : Continuous (fun z : ℝ × (ℝ × (ℝ × ℝ)) => homH F z.1 z.2.2 - merF t₀ z.2.1) :=
    (((continuous_const.sub continuous_fst).smul (hFc.comp (continuous_snd.comp continuous_snd))).add
      (continuous_fst.smul (continuous_stdPlane.comp (continuous_snd.comp continuous_snd)))).sub
      ((continuous_merF t₀).comp (continuous_fst.comp continuous_snd))
  have hH1_c : Continuous (fun z : ℝ × (ℝ × (ℝ × ℝ)) => homH₁ F z.1 z.2.2) :=
    ((continuous_const.sub continuous_fst).smul (hF1c.comp (continuous_snd.comp continuous_snd))).add
      (continuous_fst.smul continuous_const)
  have hH2_c : Continuous (fun z : ℝ × (ℝ × (ℝ × ℝ)) => homH₂ F z.1 z.2.2) :=
    ((continuous_const.sub continuous_fst).smul (hF2c.comp (continuous_snd.comp continuous_snd))).add
      (continuous_fst.smul continuous_const)
  have hdH_c : Continuous (boxdH F) := continuous_stdPlane.sub hFc
  have hdH1_c : Continuous (boxdH₁ F) := continuous_const.sub hF1c
  have hdH2_c : Continuous (boxdH₂ F) := continuous_const.sub hF2c
  refine ⟨?_, ?_⟩
  · exact continuousOn_ker4 hH_c (continuous_merD.comp (continuous_fst.comp continuous_snd)) hH1_c hH2_c
      (fun z hz => (hH_pos_ext z.1 hz.1 z.2.1 hz.2.1 z.2.2.1 hz.2.2.1 z.2.2.2 hz.2.2.2).ne')
  · exact continuousOn_dker4 hH_c (continuous_merD.comp (continuous_fst.comp continuous_snd)) hH1_c hH2_c
      (hdH_c.comp (continuous_snd.comp continuous_snd)) continuous_const
      (hdH1_c.comp (continuous_snd.comp continuous_snd)) (hdH2_c.comp (continuous_snd.comp continuous_snd))
      (fun z hz => (hH_pos_ext z.1 hz.1 z.2.1 hz.2.1 z.2.2.1 hz.2.2.1 z.2.2.2 hz.2.2.2).ne')

private lemma gauss_box_K_deriv_s {F : ℝ × ℝ → R4} {t₀ s t x₁ x₂ : ℝ}
    (hne : normSq (homH F s (x₁, x₂) - merF t₀ t) ≠ 0) :
    HasDerivAt (fun u => boxK F t₀ u t x₁ x₂) (boxdKs F t₀ s t x₁ x₂) s := by
  unfold boxK boxdKs
  refine hasDerivAt_ker4 ?_ (fun _ => hasDerivAt_const _ _) ?_ ?_ hne
  · intro k
    have hfun : (fun u => (homH F u (x₁, x₂) - merF t₀ t) k) =
        fun u => (1 - u) * F (x₁, x₂) k + u * (![x₁, x₂, 0, 0] : R4) k - merF t₀ t k := by
      funext u; simp only [homH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    have h1 := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (F (x₁, x₂) k)).add
      ((hasDerivAt_id s).mul_const ((![x₁, x₂, 0, 0] : R4) k))).sub_const (merF t₀ t k)
    have heq : (0 - 1) * F (x₁, x₂) k + 1 * (![x₁, x₂, 0, 0] : R4) k = boxdH F (x₁, x₂) k := by
      simp only [boxdH, Pi.sub_apply]; ring
    rw [heq] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  · intro k
    have hfun : (fun u => homH₁ F u (x₁, x₂) k) =
        fun u => (1 - u) * gF₁ F (x₁, x₂) k + u * (![1, 0, 0, 0] : R4) k := by
      funext u; simp only [homH₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (gF₁ F (x₁, x₂) k)).add
      ((hasDerivAt_id s).mul_const ((![1, 0, 0, 0] : R4) k))
    have heq : (0 - 1) * gF₁ F (x₁, x₂) k + 1 * (![1, 0, 0, 0] : R4) k = boxdH₁ F (x₁, x₂) k := by
      simp only [boxdH₁, Pi.sub_apply]; ring
    rw [heq] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  · intro k
    have hfun : (fun u => homH₂ F u (x₁, x₂) k) =
        fun u => (1 - u) * gF₂ F (x₁, x₂) k + u * (![0, 1, 0, 0] : R4) k := by
      funext u; simp only [homH₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (gF₂ F (x₁, x₂) k)).add
      ((hasDerivAt_id s).mul_const ((![0, 1, 0, 0] : R4) k))
    have heq : (0 - 1) * gF₂ F (x₁, x₂) k + 1 * (![0, 1, 0, 0] : R4) k = boxdH₂ F (x₁, x₂) k := by
      simp only [boxdH₂, Pi.sub_apply]; ring
    rw [heq] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma box_deriv_step {K dK : ℝ → ℝ → ℝ → ℝ → ℝ} {δ' M : ℝ}
    (hK_cont : ContinuousOn (fun z : ℝ × (ℝ × (ℝ × ℝ)) => K z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Set.Icc (-δ') (1 + δ') ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))))
    (hdK_cont : ContinuousOn (fun z : ℝ × (ℝ × (ℝ × ℝ)) => dK z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Set.Icc (-δ') (1 + δ') ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))))
    (hMdK : ∀ z ∈ Set.Icc (-δ') (1 + δ') ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)),
      ‖dK z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ M)
    (hK_deriv : ∀ s ∈ Set.Icc (-δ') (1 + δ'), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
        HasDerivAt (fun u => K u t x₁ x₂) (dK s t x₁ x₂) s)
    {s : ℝ} (hs : s ∈ Set.Ioo (-δ') (1 + δ')) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K u t x₁ x₂)
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, dK s t x₁ x₂) s := by
  have hIoo_sub : Set.Ioo (-δ') (1 + δ') ⊆ Set.Icc (-δ') (1 + δ') := Set.Ioo_subset_Icc_self
  have hu2 : Set.uIoc (-2 : ℝ) 2 = Set.Ioc (-2) 2 := Set.uIoc_of_le (by norm_num)
  have hu01 : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hK_slice : ∀ v ∈ Set.Icc (-δ') (1 + δ'),
      ContinuousOn (fun z : ℝ × (ℝ × ℝ) => K v z.1 z.2.1 z.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    fun v hv => hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hv, hz⟩)
  have hdK_slice : ∀ v ∈ Set.Icc (-δ') (1 + δ'),
      ContinuousOn (fun z : ℝ × (ℝ × ℝ) => dK v z.1 z.2.1 z.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    fun v hv => hdK_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hv, hz⟩)
  have hd_lvl1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ u ∈ Set.Ioo (-δ') (1 + δ'),
      HasDerivAt (fun v => ∫ x₂ in (-2 : ℝ)..2, K v t x₁ x₂) (∫ x₂ in (-2 : ℝ)..2, dK u t x₁ x₂) u := by
    intro t ht x₁ hx₁ u hu
    have hnhds_u : Set.Ioo (-δ') (1 + δ') ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    have hK_c : ∀ v ∈ Set.Ioo (-δ') (1 + δ'), ContinuousOn (fun x₂ => K v t x₁ x₂) (Set.Icc (-2) 2) :=
      fun v hv => (hK_slice v (hIoo_sub hv)).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun x₂ hx₂ => ⟨ht, hx₁, hx₂⟩)
    have hdK_c : ContinuousOn (fun x₂ => dK u t x₁ x₂) (Set.Icc (-2) 2) :=
      (hdK_slice u (hIoo_sub hu)).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun x₂ hx₂ => ⟨ht, hx₁, hx₂⟩)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.Ioo (-δ') (1 + δ')) (bound := fun _ => M) hnhds_u
      (Filter.eventually_of_mem hnhds_u fun v hv =>
        ((hK_c v hv).mono (by rw [hu2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable (by rw [hu2]; exact measurableSet_Ioc))
      ((hK_c u hu).intervalIntegrable_of_Icc (by norm_num))
      ((hdK_c.mono (by rw [hu2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable (by rw [hu2]; exact measurableSet_Ioc))
      (Filter.Eventually.of_forall fun x₂ hx₂ v hv =>
        hMdK (v, (t, (x₁, x₂))) ⟨hIoo_sub hv, ht, hx₁, Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₂)⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x₂ hx₂ v hv =>
        hK_deriv v (hIoo_sub hv) t ht x₁ hx₁ x₂ (Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₂)))).2
  have hK_int1_cont : ∀ v ∈ Set.Icc (-δ') (1 + δ'),
      ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in (-2 : ℝ)..2, K v p.1 p.2 x₂) (Set.Icc 0 1 ×ˢ Set.Icc (-2) 2) :=
    fun v hv => box_int1_cont (hK_slice v hv)
  have hdK_int1_cont : ∀ v ∈ Set.Icc (-δ') (1 + δ'),
      ContinuousOn (fun p : ℝ × ℝ => ∫ x₂ in (-2 : ℝ)..2, dK v p.1 p.2 x₂) (Set.Icc 0 1 ×ˢ Set.Icc (-2) 2) :=
    fun v hv => box_int1_cont (hdK_slice v hv)
  have hd_lvl2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Ioo (-δ') (1 + δ'),
      HasDerivAt (fun v => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K v t x₁ x₂)
        (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, dK u t x₁ x₂) u := by
    intro t ht u hu
    have hnhds_u : Set.Ioo (-δ') (1 + δ') ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    have hK1_c : ∀ v ∈ Set.Ioo (-δ') (1 + δ'),
        ContinuousOn (fun x₁ => ∫ x₂ in (-2 : ℝ)..2, K v t x₁ x₂) (Set.Icc (-2) 2) :=
      fun v hv => (hK_int1_cont v (hIoo_sub hv)).comp (continuous_const.prodMk continuous_id).continuousOn (fun x₁ hx₁ => ⟨ht, hx₁⟩)
    have hdK1_c : ContinuousOn (fun x₁ => ∫ x₂ in (-2 : ℝ)..2, dK u t x₁ x₂) (Set.Icc (-2) 2) :=
      (hdK_int1_cont u (hIoo_sub hu)).comp (continuous_const.prodMk continuous_id).continuousOn (fun x₁ hx₁ => ⟨ht, hx₁⟩)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.Ioo (-δ') (1 + δ')) (bound := fun _ => 4 * M) hnhds_u
      (Filter.eventually_of_mem hnhds_u fun v hv =>
        ((hK1_c v hv).mono (by rw [hu2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable (by rw [hu2]; exact measurableSet_Ioc))
      ((hK1_c u hu).intervalIntegrable_of_Icc (by norm_num))
      ((hdK1_c.mono (by rw [hu2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable (by rw [hu2]; exact measurableSet_Ioc))
      (Filter.Eventually.of_forall fun x₁ hx₁ v hv => by
        have hx₁' : x₁ ∈ Set.Icc (-2 : ℝ) 2 := Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₁)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun x₂ hx₂ =>
          hMdK (v, (t, (x₁, x₂))) ⟨hIoo_sub hv, ht, hx₁', Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₂)⟩
        have h4 : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
        rw [h4] at hle; linarith)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x₁ hx₁ v hv =>
        hd_lvl1 t ht x₁ (Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₁)) v hv)).2
  have hK_int2_cont : ∀ v ∈ Set.Icc (-δ') (1 + δ'),
      ContinuousOn (fun t => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K v t x₁ x₂) (Set.Icc 0 1) :=
    fun v hv => box_int2_cont (hK_int1_cont v hv)
  have hdK_int2_cont : ContinuousOn (fun t => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, dK s t x₁ x₂)
      (Set.Icc 0 1) :=
    box_int2_cont (hdK_int1_cont s (hIoo_sub hs))
  have hnhds : Set.Ioo (-δ') (1 + δ') ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-δ') (1 + δ')) (bound := fun _ => 16 * M) hnhds
    (Filter.eventually_of_mem hnhds fun v hv =>
      ((hK_int2_cont v (hIoo_sub hv)).mono (by rw [hu01]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        (by rw [hu01]; exact measurableSet_Ioc))
    ((hK_int2_cont s (hIoo_sub hs)).intervalIntegrable_of_Icc zero_le_one)
    ((hdK_int2_cont.mono (by rw [hu01]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      (by rw [hu01]; exact measurableSet_Ioc))
    (Filter.Eventually.of_forall fun t ht v hv => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (by rwa [hu01] at ht)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * M) fun x₁ hx₁ => by
        have hx₁' : x₁ ∈ Set.Icc (-2 : ℝ) 2 := Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₁)
        have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun x₂ hx₂ =>
          hMdK (v, (t, (x₁, x₂))) ⟨hIoo_sub hv, ht', hx₁', Set.Ioc_subset_Icc_self (by rwa [hu2] at hx₂)⟩
        have h4 : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
        rw [h4] at hle2; linarith
      have h4 : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
      rw [h4] at hle; linarith)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht v hv =>
      hd_lvl2 t (Set.Ioc_subset_Icc_self (by rwa [hu01] at ht)) v hv)).2

private lemma gauss_box_deriv {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    {t₀ δ' : ℝ} (hδ'_pos : 0 < δ')
    (hH_pos_ext : ∀ s ∈ Set.Icc (-δ') (1 + δ'), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
        0 < normSq (homH F s (x₁, x₂) - merF t₀ t)) :
    ∀ s ∈ Set.Ioo (-δ') (1 + δ'),
      HasDerivAt (fun u => ∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxK F t₀ u t x₁ x₂)
        (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdKs F t₀ s t x₁ x₂) s := by
  obtain ⟨hK_cont, hdKs_cont⟩ := gauss_box_K_cont hF hH_pos_ext
  have hS_comp : IsCompact (Set.Icc (-δ') (1 + δ') ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hS_ne : (Set.Icc (-δ') (1 + δ') ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))).Nonempty :=
    ⟨(0, (0, (0, 0))), ⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨z0, _, hz0⟩ := hS_comp.exists_isMaxOn hS_ne hdKs_cont.norm
  intro s hs
  exact box_deriv_step hK_cont hdKs_cont (fun w hw => hz0 hw)
    (fun s' hs' t ht x₁ hx₁ x₂ hx₂ => gauss_box_K_deriv_s (hH_pos_ext s' hs' t ht x₁ hx₁ x₂ hx₂).ne') hs

private lemma gauss_box_termC {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {t₀ s : ℝ}
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
      0 < normSq (homH F s (x₁, x₂) - merF t₀ t))
    (hC1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2,
      IntervalIntegrable (fun x₂ => boxdCx2 F t₀ s t x₁ x₂) volume (-2) 2) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) = 0 := by
  have hinner : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ x₁ ∈ Set.uIcc (-2 : ℝ) 2,
      (∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) = 0 := by
    intro t ht x₁ hx₁
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [Set.uIcc_of_le (by norm_num)] at hx₁
    have hftc : ∀ x₂ ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt (fun y => boxC F t₀ s t x₁ y) (boxdCx2 F t₀ s t x₁ x₂) x₂ := by
      intro x₂ hx₂; rw [Set.uIcc_of_le (by norm_num)] at hx₂
      unfold boxC boxdCx2
      refine hasDerivAt_ker4 ?_ ?_ (fun _ => hasDerivAt_const _ _) ?_
        (hH_pos t ht x₁ hx₁ x₂ hx₂).ne'
      · intro k
        have hstd_y : HasDerivAt (fun y : ℝ => (![x₁, y, 0, 0] : R4) k) ((![0, 1, 0, 0] : R4) k) x₂ := by
          fin_cases k <;> simp [hasDerivAt_const, hasDerivAt_id']
        have hfun : (fun y => (homH F s (x₁, y) - merF t₀ t) k) =
            fun y => (1 - s) * F (x₁, y) k + s * (![x₁, y, 0, 0] : R4) k - merF t₀ t k := by
          funext y; simp only [homH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun]
        have hval : (1 - s) * gF₂ F (x₁, x₂) k + s * (![0, 1, 0, 0] : R4) k = homH₂ F s (x₁, x₂) k := by
          simp only [homH₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hval]
        exact (((hasDerivAt_F_x2 hF x₁ x₂ k).const_mul (1 - s)).add (hstd_y.const_mul s)).sub_const _
      · intro k
        have hstd_y : HasDerivAt (fun y : ℝ => (![x₁, y, 0, 0] : R4) k) ((![0, 1, 0, 0] : R4) k) x₂ := by
          fin_cases k <;> simp [hasDerivAt_const, hasDerivAt_id']
        have hfun : (fun y => boxdH F (x₁, y) k) = fun y => (![x₁, y, 0, 0] : R4) k - F (x₁, y) k := by
          funext y; simp only [boxdH, Pi.sub_apply]
        rw [hfun]
        have hval : (![0, 1, 0, 0] : R4) k - gF₂ F (x₁, x₂) k = boxdH₂ F (x₁, x₂) k := by
          simp only [boxdH₂, Pi.sub_apply]
        rw [← hval]
        exact hstd_y.sub (hasDerivAt_F_x2 hF x₁ x₂ k)
      · intro k
        have hfun : (fun y => homH₁ F s (x₁, y) k) = fun y => (1 - s) * gF₁ F (x₁, y) k + (s • (![1, 0, 0, 0] : R4)) k := by
          funext y; simp only [homH₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun]
        have hval : (1 - s) * gF₁₂ F (x₁, x₂) k = boxH₁₂ F s (x₁, x₂) k := by
          simp only [boxH₁₂, Pi.smul_apply, smul_eq_mul]
        rw [← hval]
        exact ((hasDerivAt_F1_x2 hF x₁ x₂ k).const_mul (1 - s)).add_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hC1 t ht x₁ hx₁)]
    have hp : boxdH F (x₁, 2) = 0 := by unfold boxdH; rw [hF_std (x₁, 2) (by nlinarith [sq_nonneg x₁]), sub_self]
    have hm : boxdH F (x₁, -2) = 0 := by unfold boxdH; rw [hF_std (x₁, -2) (by nlinarith [sq_nonneg x₁]), sub_self]
    simp [boxC, hp, hm, ker4_zero2]
  have hmid : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) = 0 :=
    fun t ht => by rw [intervalIntegral.integral_congr (hinner t ht), intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hmid, intervalIntegral.integral_zero]

private lemma gauss_box_termB {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {t₀ s : ℝ}
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
      0 < normSq (homH F s (x₁, x₂) - merF t₀ t))
    (hdBx1_cont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => boxdBx1 F t₀ s z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) = 0 := by
  have hmid : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) = 0 := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    rw [cont3_swap_23 hdBx1_cont ht]
    have hinner : ∀ x₂ ∈ Set.uIcc (-2 : ℝ) 2, (∫ x₁ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) = 0 := by
      intro x₂ hx₂; rw [Set.uIcc_of_le (by norm_num)] at hx₂
      have hftc : ∀ x₁ ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt (fun x => boxB F t₀ s t x x₂) (boxdBx1 F t₀ s t x₁ x₂) x₁ := by
        intro x₁ hx₁; rw [Set.uIcc_of_le (by norm_num)] at hx₁
        unfold boxB boxdBx1
        refine hasDerivAt_ker4 ?_ ?_ (fun _ => hasDerivAt_const _ _) ?_
          (hH_pos t ht x₁ hx₁ x₂ hx₂).ne'
        · intro k
          have hstd_x : HasDerivAt (fun x : ℝ => (![x, x₂, 0, 0] : R4) k) ((![1, 0, 0, 0] : R4) k) x₁ := by
            fin_cases k <;> simp [hasDerivAt_const, hasDerivAt_id']
          have hfun : (fun x => (homH F s (x, x₂) - merF t₀ t) k) =
              fun x => (1 - s) * F (x, x₂) k + s * (![x, x₂, 0, 0] : R4) k - merF t₀ t k := by
            funext x; simp only [homH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hfun]
          have hval : (1 - s) * gF₁ F (x₁, x₂) k + s * (![1, 0, 0, 0] : R4) k = homH₁ F s (x₁, x₂) k := by
            simp only [homH₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hval]
          exact (((hasDerivAt_F_x1 hF x₁ x₂ k).const_mul (1 - s)).add (hstd_x.const_mul s)).sub_const _
        · intro k
          have hstd_x : HasDerivAt (fun x : ℝ => (![x, x₂, 0, 0] : R4) k) ((![1, 0, 0, 0] : R4) k) x₁ := by
            fin_cases k <;> simp [hasDerivAt_const, hasDerivAt_id']
          have hfun : (fun x => boxdH F (x, x₂) k) = fun x => (![x, x₂, 0, 0] : R4) k - F (x, x₂) k := by
            funext x; simp only [boxdH, Pi.sub_apply]
          rw [hfun]
          have hval : (![1, 0, 0, 0] : R4) k - gF₁ F (x₁, x₂) k = boxdH₁ F (x₁, x₂) k := by
            simp only [boxdH₁, Pi.sub_apply]
          rw [← hval]
          exact hstd_x.sub (hasDerivAt_F_x1 hF x₁ x₂ k)
        · intro k
          have h21 := hasDerivAt_F2_x1 hF x₁ x₂ k
          rw [← gF₁₂_eq_gF₂₁ hF (x₁, x₂)] at h21
          have hfun : (fun x => homH₂ F s (x, x₂) k) = fun x => (1 - s) * gF₂ F (x, x₂) k + (s • (![0, 1, 0, 0] : R4)) k := by
            funext x; simp only [homH₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hfun]
          have hval : (1 - s) * gF₁₂ F (x₁, x₂) k = boxH₁₂ F s (x₁, x₂) k := by
            simp only [boxH₁₂, Pi.smul_apply, smul_eq_mul]
          rw [← hval]
          exact (h21.const_mul (1 - s)).add_const _
      have hint : IntervalIntegrable (fun x₁ => boxdBx1 F t₀ s t x₁ x₂) volume (-2) 2 :=
        (hdBx1_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x₁ hx₁ => ⟨ht, hx₁, hx₂⟩)).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
      have hp : boxdH F (2, x₂) = 0 := by unfold boxdH; rw [hF_std (2, x₂) (by nlinarith [sq_nonneg x₂]), sub_self]
      have hm : boxdH F (-2, x₂) = 0 := by unfold boxdH; rw [hF_std (-2, x₂) (by nlinarith [sq_nonneg x₂]), sub_self]
      simp [boxB, hp, hm, ker4_zero2]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hmid, intervalIntegral.integral_zero]

private lemma gauss_box_termA {F : ℝ × ℝ → R4} {t₀ s : ℝ}
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
      0 < normSq (homH F s (x₁, x₂) - merF t₀ t))
    (hdAt_cont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => boxdAt F t₀ s z.1 z.2.1 z.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdAt F t₀ s t x₁ x₂) = 0 := by
  rw [cont3_swap_12 hdAt_cont]
  have hmid : ∀ x₁ ∈ Set.uIcc (-2 : ℝ) 2, (∫ t in (0 : ℝ)..1, ∫ x₂ in (-2 : ℝ)..2, boxdAt F t₀ s t x₁ x₂) = 0 := by
    intro x₁ hx₁; rw [Set.uIcc_of_le (by norm_num)] at hx₁
    rw [cont3_swap_13 hdAt_cont hx₁]
    have hinner : ∀ x₂ ∈ Set.uIcc (-2 : ℝ) 2, (∫ t in (0 : ℝ)..1, boxdAt F t₀ s t x₁ x₂) = 0 := by
      intro x₂ hx₂; rw [Set.uIcc_of_le (by norm_num)] at hx₂
      have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => boxA F t₀ s u x₁ x₂) (boxdAt F t₀ s t x₁ x₂) t := by
        intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
        unfold boxA boxdAt
        refine hasDerivAt_ker4 ?_ (fun _ => hasDerivAt_const _ _)
          (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
          (hH_pos t ht x₁ hx₁ x₂ hx₂).ne'
        intro k
        have hμd : HasDerivAt (fun u => merF t₀ u k) (merD t k) t := by
          fin_cases k
          · simpa [merF, merD] using hasDerivAt_const t t₀
          · simpa [merF, merD] using hasDerivAt_const t (0 : ℝ)
          · have h1 := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
              (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
            have hval : -Real.sin (2 * Real.pi * t) * (2 * Real.pi) = merD t 2 := by
              simp [merD]; ring
            rw [hval] at h1
            exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
          · have h1 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
              (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
            have hval : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = merD t 3 := by
              simp [merD]; ring
            rw [hval] at h1
            exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        have hsub := (hasDerivAt_const t (homH F s (x₁, x₂) k)).sub hμd
        rw [zero_sub] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hint : IntervalIntegrable (fun t => boxdAt F t₀ s t x₁ x₂) volume 0 1 :=
        (hdAt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
          (fun t ht => ⟨ht, hx₁, hx₂⟩)).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
      have hper : merF t₀ 1 = merF t₀ 0 := by
        ext k; fin_cases k <;> simp [merF, Real.cos_two_pi, Real.sin_two_pi]
      simp [boxA, hper]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hmid, intervalIntegral.integral_zero]

private lemma gauss_box_div_zero {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    {t₀ s : ℝ}
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ x₂ ∈ Set.Icc (-2 : ℝ) 2,
      0 < normSq (homH F s (x₁, x₂) - merF t₀ t)) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdKs F t₀ s t x₁ x₂) = 0 := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  have hF12c := gF₁₂_cont hF
  let K₀ : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hdH_c : Continuous (boxdH F) := continuous_stdPlane.sub hFc
  have hdH1_c : Continuous (boxdH₁ F) := continuous_const.sub hF1c
  have hdH2_c : Continuous (boxdH₂ F) := continuous_const.sub hF2c
  have hHs_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH F s z.2 - merF t₀ z.1) :=
    (((continuous_const (y := (1 - s : ℝ))).smul (hFc.comp continuous_snd)).add
      ((continuous_const (y := s)).smul (continuous_stdPlane.comp continuous_snd))).sub
      ((continuous_merF t₀).comp continuous_fst)
  have hH1s_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH₁ F s z.2) :=
    ((continuous_const (y := (1 - s : ℝ))).smul (hF1c.comp continuous_snd)).add
      (continuous_const (y := s • (![1, 0, 0, 0] : R4)))
  have hH2s_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH₂ F s z.2) :=
    ((continuous_const (y := (1 - s : ℝ))).smul (hF2c.comp continuous_snd)).add
      (continuous_const (y := s • (![0, 1, 0, 0] : R4)))
  have hH12s_c : Continuous (fun z : ℝ × (ℝ × ℝ) => boxH₁₂ F s z.2) :=
    (continuous_const (y := (1 - s : ℝ))).smul (hF12c.comp continuous_snd)
  have hsplit_pt : ∀ t x₁ x₂, boxdKs F t₀ s t x₁ x₂ =
      -boxdAt F t₀ s t x₁ x₂ - boxdBx1 F t₀ s t x₁ x₂ + boxdCx2 F t₀ s t x₁ x₂ := by
    intro t x₁ x₂
    have hm := master_div_zero (homH F s (x₁, x₂) - merF t₀ t)
      (boxdH F (x₁, x₂)) (-merD t) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))
      0 (boxdH₁ F (x₁, x₂)) (boxdH₂ F (x₁, x₂)) 0 0 (boxH₁₂ F s (x₁, x₂))
    have h1 : dker4 (homH F s (x₁, x₂) - merF t₀ t) (-merD t) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))
        (boxdH F (x₁, x₂)) 0 (boxdH₁ F (x₁, x₂)) (boxdH₂ F (x₁, x₂)) = -boxdKs F t₀ s t x₁ x₂ := by
      unfold boxdKs dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have h3 : dker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (-merD t) (homH₂ F s (x₁, x₂))
        (homH₁ F s (x₁, x₂)) (boxdH₁ F (x₁, x₂)) 0 (boxH₁₂ F s (x₁, x₂)) = -boxdBx1 F t₀ s t x₁ x₂ := by
      unfold boxdBx1 dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have h4 : dker4 (homH F s (x₁, x₂) - merF t₀ t) (boxdH F (x₁, x₂)) (-merD t) (homH₁ F s (x₁, x₂))
        (homH₂ F s (x₁, x₂)) (boxdH₂ F (x₁, x₂)) 0 (boxH₁₂ F s (x₁, x₂)) = -boxdCx2 F t₀ s t x₁ x₂ := by
      unfold boxdCx2 dker4 ker4Num det4; simp only [Pi.neg_apply, Pi.zero_apply]; ring
    rw [h1, h3, h4] at hm
    unfold boxdAt
    linarith
  have hdAt_cont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => boxdAt F t₀ s z.1 z.2.1 z.2.2) K₀ :=
    continuousOn_dker4 hHs_c (hdH_c.comp continuous_snd) hH1s_c hH2s_c
      (continuous_merD.comp continuous_fst).neg continuous_const continuous_const continuous_const
      (fun z hz => (hH_pos z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2).ne')
  have hdBx1_cont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => boxdBx1 F t₀ s z.1 z.2.1 z.2.2) K₀ :=
    continuousOn_dker4 hHs_c (hdH_c.comp continuous_snd) (continuous_merD.comp continuous_fst) hH2s_c
      hH1s_c (hdH1_c.comp continuous_snd) continuous_const hH12s_c
      (fun z hz => (hH_pos z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2).ne')
  have hdCx2_cont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => boxdCx2 F t₀ s z.1 z.2.1 z.2.2) K₀ :=
    continuousOn_dker4 hHs_c (hdH_c.comp continuous_snd) (continuous_merD.comp continuous_fst) hH1s_c
      hH2s_c (hdH2_c.comp continuous_snd) continuous_const hH12s_c
      (fun z hz => (hH_pos z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2).ne')
  obtain ⟨hA1, hA2, hA3⟩ := cont3_iter_integrable hdAt_cont
  obtain ⟨hB1, hB2, hB3⟩ := cont3_iter_integrable hdBx1_cont
  obtain ⟨hC1, hC2, hC3⟩ := cont3_iter_integrable hdCx2_cont
  have hsplit3 :
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdKs F t₀ s t x₁ x₂) =
      -(∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdAt F t₀ s t x₁ x₂) -
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) +
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) := by
    have hinner1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdKs F t₀ s t x₁ x₂) =
        -(∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdAt F t₀ s t x₁ x₂) -
        (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) +
        (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hinner2 : ∀ x₁ ∈ Set.uIcc (-2 : ℝ) 2,
          (∫ x₂ in (-2 : ℝ)..2, boxdKs F t₀ s t x₁ x₂) =
          -(∫ x₂ in (-2 : ℝ)..2, boxdAt F t₀ s t x₁ x₂) -
          (∫ x₂ in (-2 : ℝ)..2, boxdBx1 F t₀ s t x₁ x₂) +
          (∫ x₂ in (-2 : ℝ)..2, boxdCx2 F t₀ s t x₁ x₂) := by
        intro x₁ hx₁; rw [Set.uIcc_of_le (by norm_num)] at hx₁
        simp_rw [hsplit_pt t x₁]
        exact intervalIntegral_neg_sub_add (hA1 t ht x₁ hx₁) (hB1 t ht x₁ hx₁) (hC1 t ht x₁ hx₁)
      rw [intervalIntegral.integral_congr hinner2]
      exact intervalIntegral_neg_sub_add (hA2 t ht) (hB2 t ht) (hC2 t ht)
    rw [intervalIntegral.integral_congr hinner1]
    exact intervalIntegral_neg_sub_add hA3 hB3 hC3
  rw [hsplit3, gauss_box_termA hH_pos hdAt_cont, gauss_box_termB hF hF_std hH_pos hdBx1_cont,
      gauss_box_termC hF hF_std hH_pos hC1]
  ring

private lemma gauss_box_homotopy_eq {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1)
    {t₀ : ℝ} (ht₀ : 1 < t₀ ^ 2) :
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2,
      ker4 (homH F 0 (x₁, x₂) - merF t₀ t) (merD t) (homH₁ F 0 (x₁, x₂)) (homH₂ F 0 (x₁, x₂))) =
    (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2,
      ker4 (homH F 1 (x₁, x₂) - merF t₀ t) (merD t) (homH₁ F 1 (x₁, x₂)) (homH₂ F 1 (x₁, x₂))) := by
  obtain ⟨δ', hδ'_pos, hH_pos_ext⟩ := gauss_box_ext_pos hF hF_std hF_cyl ht₀
  have hderiv := gauss_box_deriv hF hδ'_pos hH_pos_ext
  have hIbox_deriv_zero : ∀ s ∈ Set.Ioo (-δ') (1 + δ'),
      HasDerivAt (fun u => ∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxK F t₀ u t x₁ x₂) 0 s := by
    intro s hs
    have hhd := hderiv s hs
    have hzero := gauss_box_div_zero hF hF_std (hH_pos_ext s (Set.Ioo_subset_Icc_self hs))
    rwa [hzero] at hhd
  exact (convex_Ioo (-δ') (1 + δ')).is_const_of_fderivWithin_eq_zero
    (f := fun u => ∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, boxK F t₀ u t x₁ x₂)
    (fun s hs => (hIbox_deriv_zero s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs) (hIbox_deriv_zero s hs).differentiableAt,
          (hIbox_deriv_zero s hs).hasFDerivAt.fderiv]
      ext; simp)
    (show (0 : ℝ) ∈ Set.Ioo (-δ') (1 + δ') from ⟨by linarith, by linarith⟩)
    (show (1 : ℝ) ∈ Set.Ioo (-δ') (1 + δ') from ⟨by linarith, by linarith⟩)

private lemma gauss_meridian_ne_zero {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1)
    {t₀ : ℝ} (ht₀ : 1 < t₀ ^ 2) :
    (∀ t : ℝ, merF t₀ t ∈ (Set.range F)ᶜ) ∧
    (∫ t in (0 : ℝ)..1, dot4 (gω F (merF t₀ t)) (merD t)) ≠ 0 := by
  have hFc := hF.continuous; have hF1c := gF₁_cont hF; have hF2c := gF₂_cont hF
  have hμ_mem : ∀ t : ℝ, merF t₀ t ∈ (Set.range F)ᶜ := fun t ⟨x, hx⟩ =>
    homH_ne_merF hF_std hF_cyl ht₀ ⟨le_rfl, zero_le_one⟩ t x (by simpa [homH] using hx)
  refine ⟨hμ_mem, ?_⟩
  have hdot_eq : ∀ t : ℝ, dot4 (gω F (merF t₀ t)) (merD t) =
      ∫ x : ℝ × ℝ, ker4 (F x - merF t₀ t) (merD t) (gF₁ F x) (gF₂ F x) := by
    intro t
    unfold dot4
    have hsum : gω F (merF t₀ t) 0 * merD t 0 + gω F (merF t₀ t) 1 * merD t 1 +
        gω F (merF t₀ t) 2 * merD t 2 + gω F (merF t₀ t) 3 * merD t 3 =
        ∑ a : Fin 4, ∫ x : ℝ × ℝ, gIntω F (merF t₀ t) a x * merD t a := by
      simp only [Fin.sum_univ_four, gω, integral_mul_const]
    rw [hsum, ← integral_finsetSum _ (fun a _ => (gIntω_int hF hF_std (hμ_mem t) a).mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (ker4_expand2 (F x - merF t₀ t) (merD t) (gF₁ F x) (gF₂ F x)).symm
  have hstd_ker : ∀ (t : ℝ) (x : ℝ × ℝ),
      ker4 (![x.1, x.2, 0, 0] - merF t₀ t) (merD t) ![1, 0, 0, 0] ![0, 1, 0, 0] =
      (-2 * Real.pi) * (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹ := by
    intro t x; unfold ker4; rw [det4_std]
    have hns : normSq (![x.1, x.2, 0, 0] - merF t₀ t) = (x.1 - t₀) ^ 2 + x.2 ^ 2 + 1 := by
      unfold normSq; simp only [merF, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t); nlinarith
    have hnum : (![x.1, x.2, 0, 0] - merF t₀ t) 2 * merD t 3 - (![x.1, x.2, 0, 0] - merF t₀ t) 3 * merD t 2 = -2 * Real.pi := by
      simp only [merF, merD, Pi.sub_apply, Matrix.cons_val]
      calc (0 - Real.cos (2 * Real.pi * t)) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) -
            (0 - Real.sin (2 * Real.pi * t)) * (-2 * Real.pi * Real.sin (2 * Real.pi * t))
          = -2 * Real.pi * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
        _ = -2 * Real.pi := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hnum, hns, div_eq_mul_inv]
  have hstd_int : Integrable (fun x : ℝ × ℝ => (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹)
      (volume : Measure (ℝ × ℝ)) := by
    have hshift := integrable_inv_sq_prod.comp_sub_left (t₀, (0 : ℝ))
    exact hshift.congr (Filter.Eventually.of_forall fun x => by
      simp only [Prod.fst_sub, Prod.snd_sub, zero_sub]; congr 1; congr 1; ring)
  let K (s t x₁ x₂ : ℝ) : ℝ := ker4 (homH F s (x₁, x₂) - merF t₀ t) (merD t) (homH₁ F s (x₁, x₂)) (homH₂ F s (x₁, x₂))
  let B2 : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
  have hdiff_t : ∀ t : ℝ,
      dot4 (gω F (merF t₀ t)) (merD t) -
        (-2 * Real.pi) * (∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) =
      (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K 0 t x₁ x₂) -
      (∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K 1 t x₁ x₂) := by
    intro t
    rw [hdot_eq t, ← integral_const_mul]
    have hstd_eq : (∫ x : ℝ × ℝ, (-2 * Real.pi) * (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) =
        ∫ x : ℝ × ℝ, ker4 (![x.1, x.2, 0, 0] - merF t₀ t) (merD t) ![1, 0, 0, 0] ![0, 1, 0, 0] :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (hstd_ker t x).symm)
    rw [hstd_eq]
    have hf_int : Integrable (fun x : ℝ × ℝ => ker4 (F x - merF t₀ t) (merD t) (gF₁ F x) (gF₂ F x))
        (volume : Measure (ℝ × ℝ)) := by
      have : (fun x : ℝ × ℝ => ker4 (F x - merF t₀ t) (merD t) (gF₁ F x) (gF₂ F x)) =
          fun x => ∑ a : Fin 4, gIntω F (merF t₀ t) a x * merD t a := by funext x; exact ker4_expand2 _ _ _ _
      rw [this]; exact integrable_finsetSum _ fun a _ => (gIntω_int hF hF_std (hμ_mem t) a).mul_const _
    have hg_int : Integrable (fun x : ℝ × ℝ => ker4 (![x.1, x.2, 0, 0] - merF t₀ t) (merD t) ![1, 0, 0, 0] ![0, 1, 0, 0])
        (volume : Measure (ℝ × ℝ)) :=
      (hstd_int.const_mul (-2 * Real.pi)).congr (Filter.Eventually.of_forall fun x => (hstd_ker t x).symm)
    rw [← integral_sub hf_int hg_int]
    have hsupp : ∀ x ∉ B2,
        ker4 (F x - merF t₀ t) (merD t) (gF₁ F x) (gF₂ F x) -
        ker4 (![x.1, x.2, 0, 0] - merF t₀ t) (merD t) ![1, 0, 0, 0] ![0, 1, 0, 0] = 0 := by
      intro x hx
      have hx1 : 1 < x.1 ^ 2 + x.2 ^ 2 := by
        by_contra hle; push Not at hle
        have ha : |x.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.2], by nlinarith [sq_nonneg x.2]⟩
        have hb : |x.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.1], by nlinarith [sq_nonneg x.1]⟩
        exact hx ⟨abs_le.mp ha, abs_le.mp hb⟩
      rw [hF_std x (le_of_lt hx1), gF₁_outer hF_std hx1, gF₂_outer hF_std hx1, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        integral_sub hf_int.integrableOn hg_int.integrableOn]
    have hbox_to_iter : ∀ (g : ℝ × ℝ → ℝ), IntegrableOn g B2 →
        (∫ x in B2, g x) = ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, g (x₁, x₂) := fun g hg => by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
          setIntegral_prod g hg]
      simp_rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    rw [hbox_to_iter _ hf_int.integrableOn, hbox_to_iter _ hg_int.integrableOn]
    have hK0 : ∀ x₁ x₂, ker4 (F (x₁, x₂) - merF t₀ t) (merD t) (gF₁ F (x₁, x₂)) (gF₂ F (x₁, x₂)) = K 0 t x₁ x₂ :=
      fun _ _ => by simp only [K, homH, homH₁, homH₂, sub_zero, one_smul, zero_smul, add_zero]
    have hK1 : ∀ x₁ x₂, ker4 (![x₁, x₂, 0, 0] - merF t₀ t) (merD t) ![1, 0, 0, 0] ![0, 1, 0, 0] = K 1 t x₁ x₂ :=
      fun _ _ => by simp only [K, homH, homH₁, homH₂, sub_self, one_smul, zero_smul, zero_add]
    simp only [hK0, hK1]
  have hω_cont : ContinuousOn (gω F) (Set.range F)ᶜ := by
    rw [continuousOn_pi]; intro a p hp
    exact (gauss_hasFDerivAt hF hF_std hp a).continuousAt.continuousWithinAt
  have hint_dot : IntervalIntegrable (fun t => dot4 (gω F (merF t₀ t)) (merD t)) volume 0 1 := by
    have hc : ContinuousOn (fun t => dot4 (gω F (merF t₀ t)) (merD t)) (Set.Icc 0 1) := by
      have hmerF_c : Continuous (merF t₀) := by
        unfold merF; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop
      have hωμ : ContinuousOn (fun t => gω F (merF t₀ t)) (Set.Icc 0 1) :=
        hω_cont.comp hmerF_c.continuousOn (fun t _ => hμ_mem t)
      unfold dot4
      have hμ'c : ∀ i : Fin 4, ContinuousOn (fun t => merD t i) (Set.Icc 0 1) := fun i => by
        fin_cases i <;> dsimp [merD] <;> exact (Continuous.continuousOn (by fun_prop))
      have hωc : ∀ i : Fin 4, ContinuousOn (fun t => gω F (merF t₀ t) i) (Set.Icc 0 1) := fun i =>
        (continuous_apply i).comp_continuousOn hωμ
      exact ((((hωc 0).mul (hμ'c 0)).add ((hωc 1).mul (hμ'c 1))).add
        ((hωc 2).mul (hμ'c 2))).add ((hωc 3).mul (hμ'c 3))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hK_ii : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun t => ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K s t x₁ x₂) volume 0 1 := by
    intro s hs
    have hKc : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => K s z.1 z.2.1 z.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) := by
      have hmerF_c : Continuous (merF t₀) := by
        unfold merF; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop
      have hmerD_c : Continuous merD := by
        unfold merD; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop
      have hstd_c : Continuous (fun x : ℝ × ℝ => (![x.1, x.2, 0, 0] : R4)) := by
        refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop
      have hH_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH F s (z.2.1, z.2.2) - merF t₀ z.1) :=
        (((continuous_const (y := (1 - s : ℝ))).smul (hFc.comp continuous_snd)).add
          ((continuous_const (y := s)).smul (hstd_c.comp continuous_snd))).sub
          (hmerF_c.comp continuous_fst)
      have hH1_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH₁ F s (z.2.1, z.2.2)) :=
        ((continuous_const (y := (1 - s : ℝ))).smul (hF1c.comp continuous_snd)).add
          (continuous_const (y := s • (![1, 0, 0, 0] : R4)))
      have hH2_c : Continuous (fun z : ℝ × (ℝ × ℝ) => homH₂ F s (z.2.1, z.2.2)) :=
        ((continuous_const (y := (1 - s : ℝ))).smul (hF2c.comp continuous_snd)).add
          (continuous_const (y := s • (![0, 1, 0, 0] : R4)))
      exact continuousOn_ker4 hH_c (hmerD_c.comp continuous_fst) hH1_c hH2_c
        (fun z _ => ((normSq_pos_iff _).mpr (sub_ne_zero.mpr (homH_ne_merF hF_std hF_cyl ht₀ hs z.1 z.2))).ne')
    exact (cont3_iter_integrable hKc).2.2
  have hsub_int : (∫ t in (0 : ℝ)..1, dot4 (gω F (merF t₀ t)) (merD t)) -
      (-2 * Real.pi) * (∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) =
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K 0 t x₁ x₂) -
      (∫ t in (0 : ℝ)..1, ∫ x₁ in (-2 : ℝ)..2, ∫ x₂ in (-2 : ℝ)..2, K 1 t x₁ x₂) := by
    have h1 : (∫ t in (0 : ℝ)..1, dot4 (gω F (merF t₀ t)) (merD t)) -
        (-2 * Real.pi) * (∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) =
        ∫ t in (0 : ℝ)..1, (dot4 (gω F (merF t₀ t)) (merD t) -
          (-2 * Real.pi) * (∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹)) := by
      rw [intervalIntegral.integral_sub hint_dot intervalIntegrable_const, intervalIntegral.integral_const]; simp
    rw [h1]; simp_rw [hdiff_t]
    exact intervalIntegral.integral_sub (hK_ii 0 ⟨le_rfl, zero_le_one⟩) (hK_ii 1 ⟨zero_le_one, le_rfl⟩)
  have hmain_eq : (∫ t in (0 : ℝ)..1, dot4 (gω F (merF t₀ t)) (merD t)) =
      (-2 * Real.pi) * (∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) := by
    linarith [hsub_int, gauss_box_homotopy_eq hF hF_std hF_cyl ht₀]
  have hpos_int : 0 < ∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹ := by
    let Q : Set (ℝ × ℝ) := Set.Icc t₀ (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hvol : (volume Q).toReal = 1 := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
          Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; simp
    have hvol_lt : volume Q < ⊤ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
          Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hge_Q : (1 / 9 : ℝ) ≤ ∫ x in Q, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹ := by
      have hconst : (1 / 9 : ℝ) = ∫ _x in Q, (1 / 9 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const hvol_lt.ne) hstd_int.integrableOn hQ_meas fun x hx => ?_
      have hx1 : (x.1 - t₀) ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
      have hx2 : x.2 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
      have hle9 : ((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (x.1 - t₀), sq_nonneg x.2]
      rw [one_div]; exact inv_anti₀ (by positivity) hle9
    have hmono : (∫ x in Q, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹) ≤
        ∫ x : ℝ × ℝ, (((x.1 - t₀) ^ 2 + x.2 ^ 2 + 1) ^ 2)⁻¹ :=
      setIntegral_le_integral hstd_int (Filter.Eventually.of_forall fun x => by positivity)
    linarith
  rw [hmain_eq]
  exact ne_of_lt (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hpos_int)

private lemma gauss_closed_form_meridian
    (F : ℝ × ℝ → R4) (hF : ContDiff ℝ 2 F)
    (hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0])
    (hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1)
    (t₀ : ℝ) (ht₀ : 1 < t₀ ^ 2) :
    let Ω : Set R4 := (Set.range F)ᶜ
    IsOpen Ω ∧
    ∃ (ω : R4 → R4) (dω : R4 → Fin 4 → R4 →L[ℝ] ℝ),
      ContinuousOn ω Ω ∧
      (∀ p ∈ Ω, ∀ a : Fin 4, HasFDerivAt (fun q => ω q a) (dω p a) p) ∧
      (∀ a : Fin 4, ContinuousOn (fun p => dω p a) Ω) ∧
      (∀ p ∈ Ω, ∀ a b : Fin 4, dω p a (Pi.single b 1) = dω p b (Pi.single a 1)) ∧
      (∀ t : ℝ, merF t₀ t ∈ Ω) ∧
      (∫ t in (0 : ℝ)..1, dot4 (ω (merF t₀ t)) (merD t)) ≠ 0 := by
  intro Ω
  have hω_cont : ContinuousOn (gω F) Ω := by
    rw [continuousOn_pi]; intro a p hp
    exact (gauss_hasFDerivAt hF hF_std hp a).continuousAt.continuousWithinAt
  obtain ⟨hmem, hne⟩ := gauss_meridian_ne_zero hF hF_std hF_cyl ht₀
  exact ⟨gauss_isOpen_compl hF hF_std, gω F, gdω F, hω_cont,
    fun _ hp a => gauss_hasFDerivAt hF hF_std hp a,
    fun a => gauss_dω_cont hF hF_std a,
    fun _ hp a b => gauss_closed hF hF_std hp a b,
    hmem, hne⟩

end OMA.Mo404719Gauss

namespace OMA.Mo404719Part4

open Set Filter Topology unitInterval OMA.S_mo_404719 OMA.Mo404719Shared
open scoped ContDiff

private abbrev Exterior (f : Plane → Ambient) := {x : Ambient // x ∉ Set.range f}

/- ============================================================================
   PART 4: Geometric Gluing and Final Proof of H1
   ============================================================================ -/

private lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma plane_abs_zero_le (x : Plane) : |x 0| ≤ ‖x‖ := by
  have hsq := plane_norm_sq x
  have hn := norm_nonneg x
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩

private noncomputable def toPlane : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private lemma toPlane_apply_zero (u v : ℝ) : (toPlane (u, v)) 0 = u := rfl
private lemma toPlane_apply_one (u v : ℝ) : (toPlane (u, v)) 1 = v := rfl

private lemma toPlane_eta (x : Plane) : toPlane (x 0, x 1) = x := by
  ext i; fin_cases i <;> rfl

private noncomputable def toR4 : Ambient ≃L[ℝ] R4 :=
  { toFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
    invFun := fun q => (toPlane (q 0, q 1), toPlane (q 2, q 3))
    map_add' := fun p q => by ext i; fin_cases i <;> simp
    map_smul' := fun r p => by ext i; fin_cases i <;> simp
    left_inv := fun p => Prod.ext (toPlane_eta p.1) (toPlane_eta p.2)
    right_inv := fun q => by ext i; fin_cases i <;> rfl
    continuous_toFun := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd
    continuous_invFun := by
      have h0 : Continuous (fun q : R4 => (q 0, q 1)) := (continuous_apply 0).prodMk (continuous_apply 1)
      have h1 : Continuous (fun q : R4 => (q 2, q 3)) := (continuous_apply 2).prodMk (continuous_apply 3)
      exact (toPlane.continuous.comp h0).prodMk (toPlane.continuous.comp h1) }

private lemma homeomorph_map_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Injective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  intro a b h
  induction a, b using Path.Homotopic.Quotient.ind₂ with
  | mk p q =>
    change Path.Homotopic.Quotient.mk (p.map e.continuous) =
      Path.Homotopic.Quotient.mk (q.map e.continuous) at h
    have he : e.symm (e x) = x := e.symm_apply_apply x
    have hback := (Path.Homotopic.Quotient.exact h).map
      (⟨e.symm, e.symm.continuous⟩ : C(Y, X))
    have heq (r : Path x x) :
        ((r.map e.continuous).map e.symm.continuous).cast he.symm he.symm = r := by
      ext t; exact e.symm_apply_apply (r t)
    exact Path.Homotopic.Quotient.eq.mpr (by
      have hh : (((p.map e.continuous).map e.symm.continuous).cast he.symm he.symm).Homotopic
          (((q.map e.continuous).map e.symm.continuous).cast he.symm he.symm) :=
        hback.pathCast he.symm he.symm
      simpa only [heq p, heq q] using hh)

private lemma snd_map_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] (x : X × Y) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.snd : C(X × Y, Y)) x) := by
  intro a b h
  induction a, b using Path.Homotopic.Quotient.ind₂ with
  | mk p q =>
    change Path.Homotopic.Quotient.mk (p.map continuous_snd) =
      Path.Homotopic.Quotient.mk (q.map continuous_snd) at h
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
    obtain ⟨G⟩ := Path.Homotopic.Quotient.exact h
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{ toFun := fun z => (F z, G z)
              continuous_toFun := F.continuous.prodMk G.continuous
              map_zero_left := fun t => Prod.ext (F.apply_zero t) (G.apply_zero t)
              map_one_left := fun t => Prod.ext (F.apply_one t) (G.apply_one t)
              prop' := fun t s hs => by
                rcases hs with rfl | hs
                · simp
                · have hs' : s = 1 := Set.mem_singleton_iff.mp hs; subst hs'; simp }⟩

private noncomputable def planeComplex : Plane ≃L[ℝ] ℂ :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans Complex.equivRealProdCLM.symm

private noncomputable def planePolar : {x : Plane // x ≠ 0} ≃ₜ Circle × Set.Ioi (0 : ℝ) :=
  (planeComplex.toHomeomorph.subtype (q := fun z : ℂ => z ∈ ({0}ᶜ : Set ℂ)) (by intro x; simp)).trans
    (homeomorphUnitSphereProd ℂ)

private lemma injective_of_embed_Z_and_nonzero {C A : Type*} [Group C] [Group A]
    (ψ : C →* Multiplicative ℤ) (hψ : Function.Injective ψ)
    (h : C →* A) (Φ : A →* Multiplicative ℝ) (γ : C)
    (hne : Multiplicative.toAdd (Φ (h γ)) ≠ 0) :
    Function.Injective h := by
  rw [injective_iff_map_eq_one]
  intro c hc
  let m : ℤ := Multiplicative.toAdd (ψ c)
  let k : ℤ := Multiplicative.toAdd (ψ γ)
  have hpow : c ^ k = γ ^ m := hψ (by
    rw [map_zpow, map_zpow]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, zsmul_eq_mul, m, k, Int.cast_id]
    ring)
  have h0 : (m : ℝ) * Multiplicative.toAdd (Φ (h γ)) = 0 := by
    have h1 : Φ (h (c ^ k)) = 1 := by rw [map_zpow, map_zpow, hc, map_one, one_zpow]
    rw [hpow, map_zpow, map_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp only [toAdd_zpow, zsmul_eq_mul, toAdd_one] at h2
    exact h2
  have hm0 : m = 0 := by
    rcases mul_eq_zero.mp h0 with hm | hne'
    · exact Int.cast_eq_zero.mp hm
    · exact absurd hne' hne
  exact hψ (by rw [map_one]; apply Multiplicative.toAdd.injective; simpa [m] using hm0)

-- Region characterizations of connectedSum f g
private lemma shift_a_zero : (EuclideanSpace.single (0 : Fin 2) (3 : ℝ) : Plane) 0 = 3 := by
  simp

private lemma shift_a_one : (EuclideanSpace.single (0 : Fin 2) (3 : ℝ) : Plane) 1 = 0 := by
  simp

private lemma range_knot_gt1 {f : Plane → Ambient} (hf : IsLongKnot f)
    {p : Ambient} (hp : 1 < p.1 0) : p ∈ Set.range f ↔ p.2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ‖x‖ < 1
    · have h1 := hf.2.2.2.2 x hx
      have h2 := plane_abs_zero_le (f x).1
      linarith [(abs_le.mp h2).2]
    · push Not at hx
      rw [hf.2.2.2.1 x hx]; rfl
  · intro hp2
    refine ⟨p.1, ?_⟩
    have h1 : 1 ≤ ‖p.1‖ := by linarith [(abs_le.mp (plane_abs_zero_le p.1)).2]
    rw [hf.2.2.2.1 p.1 h1]
    exact Prod.ext rfl hp2.symm

private lemma range_knot_lt_neg1 {g : Plane → Ambient} (hg : IsLongKnot g)
    {p : Ambient} (hp : p.1 0 < -1) : p ∈ Set.range g ↔ p.2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ‖x‖ < 1
    · have h1 := hg.2.2.2.2 x hx
      have h2 := plane_abs_zero_le (g x).1
      linarith [(abs_le.mp h2).1]
    · push Not at hx
      rw [hg.2.2.2.1 x hx]; rfl
  · intro hp2
    refine ⟨p.1, ?_⟩
    have h1 : 1 ≤ ‖p.1‖ := by linarith [(abs_le.mp (plane_abs_zero_le p.1)).1]
    rw [hg.2.2.2.1 p.1 h1]
    exact Prod.ext rfl hp2.symm

private lemma range_connectedSum_lt2 {f g : Plane → Ambient} (hf : IsLongKnot f) (hg : IsLongKnot g)
    {p : Ambient} (hp : p.1 0 < 2) :
    p ∈ Set.range (connectedSum f g) ↔ p ∈ Set.range f := by
  let a : Plane := EuclideanSpace.single 0 3
  constructor
  · rintro ⟨x, rfl⟩
    dsimp [connectedSum] at hp ⊢
    split_ifs at hp ⊢ with h1 h2
    · exact ⟨x, rfl⟩
    · exfalso
      have hg1 := hg.2.2.2.2 (x - a) h2
      have hle := plane_abs_zero_le (g (x - a)).1
      have hval : ((g (x - a) + standardPlane a).1) 0 = (g (x - a)).1 0 + 3 := by
        simp [standardPlane, a]
      linarith [(abs_le.mp hle).1]
    · push Not at h1
      exact ⟨x, hf.2.2.2.1 x h1⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    dsimp [connectedSum]
    by_cases h1 : ‖x‖ < 1
    · rw [if_pos h1]
    · rw [if_neg h1]
      push Not at h1
      have hfx : f x = standardPlane x := hf.2.2.2.1 x h1
      rw [hfx] at hp ⊢
      have hx0 : x 0 < 2 := hp
      have hnot2 : ¬ ‖x - a‖ < 1 := by
        have hle := plane_abs_zero_le (x - a)
        have hsub : (x - a) 0 = x 0 - 3 := by simp [a]
        linarith [(abs_le.mp hle).1]
      rw [if_neg hnot2]

private lemma range_connectedSum_gt1 {f g : Plane → Ambient} (hf : IsLongKnot f) (hg : IsLongKnot g)
    {p : Ambient} (hp : 1 < p.1 0) :
    p ∈ Set.range (connectedSum f g) ↔ p - standardPlane (EuclideanSpace.single 0 3) ∈ Set.range g := by
  let a : Plane := EuclideanSpace.single 0 3
  constructor
  · rintro ⟨x, rfl⟩
    dsimp [connectedSum] at hp ⊢
    split_ifs at hp ⊢ with h1 h2
    · exfalso
      have hf1 := hf.2.2.2.2 x h1
      have hle := plane_abs_zero_le (f x).1
      linarith [(abs_le.mp hle).2]
    · exact ⟨x - a, by simp [a]⟩
    · push Not at h2
      refine ⟨x - a, ?_⟩
      rw [hg.2.2.2.1 (x - a) h2]
      ext i <;> simp [standardPlane, a]
  · rintro ⟨y, hy⟩
    refine ⟨y + a, ?_⟩
    have hp_eq : p = g y + standardPlane a := eq_add_of_sub_eq hy.symm
    dsimp [connectedSum]
    have hsub : y + a - a = y := add_sub_cancel_right y a
    by_cases h2 : ‖y‖ < 1
    · have hnot1 : ¬ ‖y + a‖ < 1 := by
        have hle1 := plane_abs_zero_le y
        have hle2 := plane_abs_zero_le (y + a)
        have hsum : (y + a) 0 = y 0 + 3 := by simp [a]
        linarith [(abs_le.mp hle1).1, (abs_le.mp hle2).2]
      rw [if_neg hnot1, hsub, if_pos h2, ← hp_eq]
    · push Not at h2
      have hgy : g y = standardPlane y := hg.2.2.2.1 y h2
      have hpeq2 : p = standardPlane (y + a) := by
        rw [hp_eq, hgy]; exact Prod.ext rfl (by simp [standardPlane])
      have hya0 : 1 < (y + a) 0 := by rw [hpeq2] at hp; exact hp
      have hnot1 : ¬ ‖y + a‖ < 1 := by
        have hle := plane_abs_zero_le (y + a)
        linarith [(abs_le.mp hle).2]
      rw [if_neg hnot1, hsub, if_neg (not_lt.mpr h2), ← hpeq2]

-- 1D diffeomorphisms τ₁ : ℝ ≃ₜ Iio 2 and τ₂ : ℝ ≃ₜ Ioi 1
private noncomputable def τ₁ (t : ℝ) : ℝ := if t ≤ 1 then t else 2 - 1 / max t 1
private noncomputable def σ₁ (s : ℝ) : ℝ := if s ≤ 1 then s else 1 / (2 - s)

private lemma τ₁_lt_two (t : ℝ) : τ₁ t < 2 := by
  unfold τ₁; split_ifs with h
  · linarith
  · push Not at h; rw [max_eq_left h.le]; have : 0 < 1 / t := (by positivity); linarith

private lemma τ₁_le_one_iff (t : ℝ) : τ₁ t ≤ 1 ↔ t ≤ 1 := by
  unfold τ₁; split_ifs with h
  · exact iff_of_true h h
  · push Not at h; rw [max_eq_left h.le]
    have : 1 / t < 1 := (div_lt_one (by linarith)).mpr h
    exact iff_of_false (by linarith) (not_le.mpr h)

private lemma σ₁_τ₁ (t : ℝ) : σ₁ (τ₁ t) = t := by
  unfold σ₁
  by_cases h : t ≤ 1
  · rw [if_pos ((τ₁_le_one_iff t).mpr h)]; unfold τ₁; rw [if_pos h]
  · rw [if_neg (mt (τ₁_le_one_iff t).mp h)]
    unfold τ₁; rw [if_neg h]
    push Not at h; rw [max_eq_left h.le]
    have ht : t ≠ 0 := by linarith
    field_simp [ht]; ring

private lemma τ₁_σ₁ {s : ℝ} (hs : s < 2) : τ₁ (σ₁ s) = s := by
  unfold σ₁; split_ifs with h
  · unfold τ₁; rw [if_pos h]
  · push Not at h
    have hgt : 1 < 1 / (2 - s) := (one_lt_div (by linarith)).mpr (by linarith)
    unfold τ₁; rw [if_neg (not_le.mpr hgt), max_eq_left hgt.le]
    have hne : 2 - s ≠ 0 := by linarith
    field_simp [hne]; ring

private lemma continuous_τ₁ : Continuous τ₁ := by
  unfold τ₁
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const (fun t ht => by subst ht; norm_num)
  exact continuous_const.sub (continuous_const.div (continuous_id.max continuous_const)
    (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))

private lemma continuousOn_σ₁ : ContinuousOn σ₁ (Set.Iio 2) := by
  have hcont : Continuous (fun s : Set.Iio (2 : ℝ) => σ₁ s.1) := by
    unfold σ₁
    refine Continuous.if_le continuous_subtype_val ?_ continuous_subtype_val continuous_const
      (fun s hs => by rw [hs]; norm_num)
    exact continuous_const.div (continuous_const.sub continuous_subtype_val) (fun s => by have hs : (s : ℝ) < 2 := s.2; linarith)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

private noncomputable def τ₂ (t : ℝ) : ℝ := if -1 ≤ t then t + 3 else 1 + 1 / max (-t) 1
private noncomputable def σ₂ (s : ℝ) : ℝ := if 2 ≤ s then s - 3 else -(1 / (s - 1))

private lemma one_lt_τ₂ (t : ℝ) : 1 < τ₂ t := by
  unfold τ₂; split_ifs with h
  · linarith
  · push Not at h; rw [max_eq_left (by linarith : (1 : ℝ) ≤ -t)]
    have : 0 < 1 / (-t) := div_pos zero_lt_one (by linarith)
    linarith

private lemma two_le_τ₂_iff (t : ℝ) : 2 ≤ τ₂ t ↔ -1 ≤ t := by
  unfold τ₂; split_ifs with h
  · exact iff_of_true (by linarith) h
  · push Not at h; rw [max_eq_left (by linarith : (1 : ℝ) ≤ -t)]
    have : 1 / (-t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact iff_of_false (by linarith) (not_le.mpr h)

private lemma σ₂_τ₂ (t : ℝ) : σ₂ (τ₂ t) = t := by
  unfold σ₂
  by_cases h : -1 ≤ t
  · rw [if_pos ((two_le_τ₂_iff t).mpr h)]; unfold τ₂; rw [if_pos h]; ring
  · rw [if_neg (mt (two_le_τ₂_iff t).mp h)]
    unfold τ₂; rw [if_neg h]
    push Not at h; rw [max_eq_left (by linarith : (1 : ℝ) ≤ -t)]
    have ht : t ≠ 0 := by linarith
    field_simp [ht]; ring

private lemma τ₂_σ₂ {s : ℝ} (hs : 1 < s) : τ₂ (σ₂ s) = s := by
  unfold σ₂; split_ifs with h
  · unfold τ₂; rw [if_pos (by linarith)]; ring
  · push Not at h
    have hlt : -(1 / (s - 1)) < -1 := by
      have : 1 < 1 / (s - 1) := (one_lt_div (by linarith)).mpr (by linarith)
      linarith
    unfold τ₂; rw [if_neg (not_le.mpr hlt), max_eq_left (by linarith)]
    have hne : s - 1 ≠ 0 := by linarith
    field_simp [hne]; ring

private lemma continuous_τ₂ : Continuous τ₂ := by
  unfold τ₂
  refine Continuous.if_le (continuous_id.add continuous_const) ?_ continuous_const continuous_id
    (fun t ht => by subst ht; norm_num)
  exact continuous_const.add (continuous_const.div (continuous_neg.max continuous_const)
    (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right (-t) 1))))

private lemma continuousOn_σ₂ : ContinuousOn σ₂ (Set.Ioi 1) := by
  have hcont : Continuous (fun s : Set.Ioi (1 : ℝ) => σ₂ s.1) := by
    unfold σ₂
    refine Continuous.if_le (continuous_subtype_val.sub continuous_const) ?_ continuous_const
      continuous_subtype_val (fun s hs => by rw [← hs]; norm_num)
    exact (continuous_const.div (continuous_subtype_val.sub continuous_const)
      (fun s => by dsimp; have hs : (1 : ℝ) < s.1 := s.2; linarith)).neg
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

private lemma isPathConnected_circle : IsPathConnected (Set.univ : Set Circle) := by
  have h := (isPathConnected_univ (X := ℝ)).image' Circle.exp.continuous.continuousOn
  rwa [Set.image_univ, Circle.exp_surjective.range_eq] at h

private lemma pathConnectedSpace_circle : PathConnectedSpace Circle :=
  pathConnectedSpace_iff_univ.mpr isPathConnected_circle

-- Main Part 4 gluing theorem parameterized by Parts 1, 2, 3
private theorem part4_main
    (hPart1 : ∀ {A B C : Type} [Group A] [Group B] [Group C] (ιA : C →* A) (ιB : C →* B),
      Function.Injective ιA → Function.Injective ιB →
      ∃ (G : Type) (_ : Group G) (α : A →* G) (β : B →* G),
        α.comp ιA = β.comp ιB ∧ Function.Injective α ∧ Function.Injective β)
    (hPart2 : ∀ {X : Type} [TopologicalSpace X] {U V : Set X} {x₀ : X} {G : Type} [Group G],
      IsOpen U → IsOpen V → U ∪ V = Set.univ → (hx₀ : x₀ ∈ U ∩ V) → IsPathConnected (U ∩ V) →
      ∀ (α : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G) (β : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G),
      α.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hx₀⟩) =
      β.comp (FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hx₀⟩) →
      ∃ Ψ : FundamentalGroup X x₀ →* G,
        Ψ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x₀, hx₀.1⟩) = α ∧
        Ψ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) ⟨x₀, hx₀.2⟩) = β)
    (hPoincare : ∀ (Ω : Set R4) (ωf : R4 → R4) (dω : R4 → Fin 4 → R4 →L[ℝ] ℝ),
      ContinuousOn ωf Ω →
      (∀ p ∈ Ω, ∀ a : Fin 4, HasFDerivAt (fun q => ωf q a) (dω p a) p) →
      (∀ a : Fin 4, ContinuousOn (fun p => dω p a) Ω) →
      (∀ p ∈ Ω, ∀ a b : Fin 4, dω p a (Pi.single b 1) = dω p b (Pi.single a 1)) →
      ∀ (p₀ : R4) (r : ℝ), 0 < r → Metric.ball p₀ r ⊆ Ω →
      ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p₀ r, HasFDerivAt pot (linForm (ωf q)) q)
    (hLineInt : ∀ (Ω : Set R4) (ωf : R4 → R4),
      (∀ p ∈ Ω, ∃ r > 0, Metric.ball p r ⊆ Ω ∧
        ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p r, HasFDerivAt pot (linForm (ωf q)) q) →
      ∀ (a₀ : Ω), ∃ Φ : FundamentalGroup Ω a₀ →* Multiplicative ℝ,
        ∀ (μ : Path a₀ a₀) (μf μ' : ℝ → R4),
          (∀ t : I, (μ t).1 = μf t) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 4, HasDerivAt (fun s => μf s k) (μ' t k) t) →
          ContinuousOn (fun t => dot4 (ωf (μf t)) (μ' t)) (Set.Icc 0 1) →
          Multiplicative.toAdd (Φ (Path.Homotopic.Quotient.mk μ)) =
            ∫ t in (0 : ℝ)..1, dot4 (ωf (μf t)) (μ' t))
    (hGauss : ∀ (F : ℝ × ℝ → R4), ContDiff ℝ 2 F →
      (∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0]) →
      (∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1) →
      ∀ (t₀ : ℝ), 1 < t₀ ^ 2 →
      let Ω : Set R4 := (Set.range F)ᶜ
      IsOpen Ω ∧
      ∃ (ωf : R4 → R4) (dω : R4 → Fin 4 → R4 →L[ℝ] ℝ),
        ContinuousOn ωf Ω ∧
        (∀ p ∈ Ω, ∀ a : Fin 4, HasFDerivAt (fun q => ωf q a) (dω p a) p) ∧
        (∀ a : Fin 4, ContinuousOn (fun p => dω p a) Ω) ∧
        (∀ p ∈ Ω, ∀ a b : Fin 4, dω p a (Pi.single b 1) = dω p b (Pi.single a 1)) ∧
        (∀ t : ℝ, merF t₀ t ∈ Ω) ∧
        (∫ t in (0 : ℝ)..1, dot4 (ωf (merF t₀ t)) (merD t)) ≠ 0) :
    ∀ f g : Plane → Ambient, IsLongKnot f → IsLongKnot g →
      ∃ (x : Exterior (connectedSum f g)) (a : Exterior f) (b : Exterior g),
        (∃ i : FundamentalGroup (Exterior f) a →* FundamentalGroup (Exterior (connectedSum f g)) x,
          Function.Injective i) ∧
        (∃ j : FundamentalGroup (Exterior g) b →* FundamentalGroup (Exterior (connectedSum f g)) x,
          Function.Injective j) := by
  intro f g hf hg
  let X := Exterior (connectedSum f g)
  let x₀A : Ambient := (toPlane (3 / 2, 0), toPlane (1, 0))
  have hx₀_mem : x₀A ∉ Set.range (connectedSum f g) := by
    rw [range_connectedSum_lt2 hf hg (by dsimp [x₀A]; rw [toPlane_apply_zero]; norm_num),
        range_knot_gt1 hf (by dsimp [x₀A]; rw [toPlane_apply_zero]; norm_num)]
    intro h0
    have := congrArg (fun v : Plane => v 0) h0
    simp [x₀A, toPlane_apply_zero] at this
  let x₀ : X := ⟨x₀A, hx₀_mem⟩
  let U : Set X := {p : X | p.1.1 0 < 2}
  let V : Set X := {p : X | 1 < p.1.1 0}
  have hU_open : IsOpen U := isOpen_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_subtype_val))
    continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_subtype_val))
  have hUV_cov : U ∪ V = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_ofPred_eq]
    by_cases h : p.1.1 0 < 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hx₀UV : x₀ ∈ U ∩ V := ⟨by dsimp [U, x₀, x₀A]; rw [toPlane_apply_zero]; norm_num,
    by dsimp [V, x₀, x₀A]; rw [toPlane_apply_zero]; norm_num⟩
  -- Homeomorphism eU : Exterior f ≃ₜ U
  have hφ₁_mem : ∀ p : Ambient, p ∉ Set.range f ↔
      (toPlane (τ₁ (p.1 0), p.1 1), p.2) ∉ Set.range (connectedSum f g) := by
    intro p
    rw [range_connectedSum_lt2 hf hg (by rw [toPlane_apply_zero]; exact τ₁_lt_two (p.1 0))]
    by_cases hle : p.1 0 ≤ 1
    · have hτ : τ₁ (p.1 0) = p.1 0 := by unfold τ₁; rw [if_pos hle]
      rw [hτ, toPlane_eta]
    · push Not at hle
      have hτgt : 1 < τ₁ (p.1 0) := not_le.mp (mt (τ₁_le_one_iff (p.1 0)).mp (not_le.mpr hle))
      rw [range_knot_gt1 hf hle, range_knot_gt1 hf (by rw [toPlane_apply_zero]; exact hτgt)]
  let eU : Exterior f ≃ₜ U :=
    { toFun := fun p => ⟨⟨(toPlane (τ₁ (p.1.1 0), p.1.1 1), p.1.2), (hφ₁_mem p.1).mp p.2⟩,
        by dsimp [U]; rw [toPlane_apply_zero]; exact τ₁_lt_two (p.1.1 0)⟩
      invFun := fun q => ⟨(toPlane (σ₁ (q.1.1.1 0), q.1.1.1 1), q.1.1.2), by
        rw [hφ₁_mem]
        have hτ : τ₁ (σ₁ (q.1.1.1 0)) = q.1.1.1 0 := τ₁_σ₁ q.2
        simpa [toPlane_apply_zero, toPlane_apply_one, hτ, toPlane_eta] using q.1.2⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · simp [toPlane_apply_zero, toPlane_apply_one, σ₁_τ₁, toPlane_eta]
        · rfl
      right_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · simp [toPlane_apply_zero, toPlane_apply_one, τ₁_σ₁ q.2, toPlane_eta]
        · rfl
      continuous_toFun := by
        have hc0 : Continuous (fun p : Exterior f => p.1.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_subtype_val)
        have hc1 : Continuous (fun p : Exterior f => p.1.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst.comp continuous_subtype_val)
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (toPlane.continuous.comp ((continuous_τ₁.comp hc0).prodMk hc1)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        have hc0 : Continuous (fun q : U => q.1.1.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hc1 : Continuous (fun q : U => q.1.1.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hσ : Continuous (fun q : U => σ₁ (q.1.1.1 0)) :=
          continuousOn_σ₁.comp_continuous hc0 (fun q => q.2)
        refine Continuous.subtype_mk ?_ _
        exact (toPlane.continuous.comp (hσ.prodMk hc1)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) }
  -- Homeomorphism eV : Exterior g ≃ₜ V
  have hφ₂_mem : ∀ p : Ambient, p ∉ Set.range g ↔
      (toPlane (τ₂ (p.1 0), p.1 1), p.2) ∉ Set.range (connectedSum f g) := by
    intro p
    rw [range_connectedSum_gt1 hf hg (by rw [toPlane_apply_zero]; exact one_lt_τ₂ (p.1 0))]
    by_cases hge : -1 ≤ p.1 0
    · have hτ : τ₂ (p.1 0) = p.1 0 + 3 := by unfold τ₂; rw [if_pos hge]
      have heq : (toPlane (τ₂ (p.1 0), p.1 1), p.2) - standardPlane (EuclideanSpace.single 0 3) = p := by
        apply Prod.ext
        · ext i; fin_cases i
          · simp [standardPlane, toPlane_apply_zero, hτ]
          · simp [standardPlane, toPlane_apply_one]
        · simp [standardPlane]
      rw [heq]
    · push Not at hge
      have hτlt : τ₂ (p.1 0) < 2 := not_le.mp (mt (two_le_τ₂_iff (p.1 0)).mp (not_le.mpr hge))
      have hlt_sub : ((toPlane (τ₂ (p.1 0), p.1 1), p.2) - standardPlane (EuclideanSpace.single 0 3)).1 0 < -1 := by
        simp only [Prod.fst_sub, standardPlane, PiLp.sub_apply, shift_a_zero, toPlane_apply_zero]; linarith
      rw [range_knot_lt_neg1 hg hge, range_knot_lt_neg1 hg hlt_sub]
      simp [standardPlane]
  let eV : Exterior g ≃ₜ V :=
    { toFun := fun p => ⟨⟨(toPlane (τ₂ (p.1.1 0), p.1.1 1), p.1.2), (hφ₂_mem p.1).mp p.2⟩,
        by dsimp [V]; rw [toPlane_apply_zero]; exact one_lt_τ₂ (p.1.1 0)⟩
      invFun := fun q => ⟨(toPlane (σ₂ (q.1.1.1 0), q.1.1.1 1), q.1.1.2), by
        rw [hφ₂_mem]
        have hτ : τ₂ (σ₂ (q.1.1.1 0)) = q.1.1.1 0 := τ₂_σ₂ q.2
        simpa [toPlane_apply_zero, toPlane_apply_one, hτ, toPlane_eta] using q.1.2⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · simp [toPlane_apply_zero, toPlane_apply_one, σ₂_τ₂, toPlane_eta]
        · rfl
      right_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · simp [toPlane_apply_zero, toPlane_apply_one, τ₂_σ₂ q.2, toPlane_eta]
        · rfl
      continuous_toFun := by
        have hc0 : Continuous (fun p : Exterior g => p.1.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_subtype_val)
        have hc1 : Continuous (fun p : Exterior g => p.1.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst.comp continuous_subtype_val)
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (toPlane.continuous.comp ((continuous_τ₂.comp hc0).prodMk hc1)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        have hc0 : Continuous (fun q : V => q.1.1.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hc1 : Continuous (fun q : V => q.1.1.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hσ : Continuous (fun q : V => σ₂ (q.1.1.1 0)) :=
          continuousOn_σ₂.comp_continuous hc0 (fun q => q.2)
        refine Continuous.subtype_mk ?_ _
        exact (toPlane.continuous.comp (hσ.prodMk hc1)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) }
  -- Homeomorphism eUV : ↥(U ∩ V) ≃ₜ ((Ioo 1 2 × ℝ) × Ioi 0) × Circle
  have hUV_ne : ∀ p : Ambient, 1 < p.1 0 → p.1 0 < 2 → (p ∉ Set.range (connectedSum f g) ↔ p.2 ≠ 0) := by
    intro p h1 h2
    rw [range_connectedSum_lt2 hf hg h2, range_knot_gt1 hf h1]
  let eUV : ↥(U ∩ V) ≃ₜ ((Set.Ioo (1 : ℝ) 2 × ℝ) × Set.Ioi (0 : ℝ)) × Circle :=
    { toFun := fun q =>
        let pol := planePolar ⟨q.1.1.2, (hUV_ne q.1.1 q.2.2 q.2.1).mp q.1.2⟩
        (((⟨q.1.1.1 0, q.2.2, q.2.1⟩, q.1.1.1 1), pol.2), pol.1)
      invFun := fun y =>
        let p2 := planePolar.symm (y.2, y.1.2)
        let pA : Ambient := (toPlane (y.1.1.1.1, y.1.1.2), p2.1)
        ⟨⟨pA, (hUV_ne pA y.1.1.1.2.1 y.1.1.1.2.2).mpr p2.2⟩, ⟨y.1.1.1.2.2, y.1.1.1.2.1⟩⟩
      left_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact toPlane_eta q.1.1.1
        · exact congrArg Subtype.val (planePolar.symm_apply_apply ⟨q.1.1.2, (hUV_ne q.1.1 q.2.2 q.2.1).mp q.1.2⟩)
      right_inv := by
        rintro ⟨⟨⟨⟨u, hu⟩, v⟩, r⟩, c⟩
        have hpol : planePolar (planePolar.symm (c, r)) = (c, r) := planePolar.apply_symm_apply (c, r)
        apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext
            · exact Subtype.ext (toPlane_apply_zero u v)
            · exact toPlane_apply_one u v
          · dsimp only; exact congrArg Prod.snd hpol
        · dsimp only; exact congrArg Prod.fst hpol
      continuous_toFun := by
        have hc0 : Continuous (fun q : ↥(U ∩ V) => q.1.1.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hc1 : Continuous (fun q : ↥(U ∩ V) => q.1.1.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hc2 : Continuous (fun q : ↥(U ∩ V) => q.1.1.2) :=
          continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hpol : Continuous (fun q : ↥(U ∩ V) => planePolar ⟨q.1.1.2, (hUV_ne q.1.1 q.2.2 q.2.1).mp q.1.2⟩) :=
          planePolar.continuous.comp (Continuous.subtype_mk hc2 _)
        exact (((Continuous.subtype_mk hc0 _).prodMk hc1).prodMk (continuous_snd.comp hpol)).prodMk
          (continuous_fst.comp hpol)
      continuous_invFun := by
        have hp2 : Continuous (fun y : ((Set.Ioo (1 : ℝ) 2 × ℝ) × Set.Ioi (0 : ℝ)) × Circle =>
            (planePolar.symm (y.2, y.1.2)).1) :=
          continuous_subtype_val.comp (planePolar.symm.continuous.comp
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        have hp1 : Continuous (fun y : ((Set.Ioo (1 : ℝ) 2 × ℝ) × Set.Ioi (0 : ℝ)) × Circle =>
            toPlane (y.1.1.1.1, y.1.1.2)) :=
          toPlane.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
            (continuous_snd.comp (continuous_fst.comp continuous_fst)))
        exact Continuous.subtype_mk (Continuous.subtype_mk (hp1.prodMk hp2) _) _ }
  -- IsPathConnected (U ∩ V)
  have hUV_pc : IsPathConnected (U ∩ V) := by
    let _ : ContractibleSpace (Set.Ioo (1 : ℝ) 2) := (convex_Ioo 1 2).contractibleSpace ⟨3 / 2, by norm_num, by norm_num⟩
    let _ : ContractibleSpace (Set.Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace Set.nonempty_Ioi
    let _ : PathConnectedSpace Circle := pathConnectedSpace_circle
    have hpc_sub : IsPathConnected (Set.univ : Set ↥(U ∩ V)) := by
      have h := (isPathConnected_univ (X := ((Set.Ioo (1 : ℝ) 2 × ℝ) × Set.Ioi (0 : ℝ)) × Circle)).image'
        eUV.symm.continuous.continuousOn
      rwa [Set.image_univ, eUV.symm.surjective.range_eq] at h
    have h2 := hpc_sub.image' (continuous_subtype_val (p := fun p : X => p ∈ U ∩ V)).continuousOn
    simpa [Set.image_univ, Subtype.range_coe] using h2
  -- Injective homomorphism ψ : π₁(U ∩ V, ⟨x₀, hx₀UV⟩) →* Multiplicative ℤ
  have hψ_ex : ∃ ψ : FundamentalGroup (↥(U ∩ V)) ⟨x₀, hx₀UV⟩ →* Multiplicative ℤ, Function.Injective ψ := by
    let _ : ContractibleSpace (Set.Ioo (1 : ℝ) 2) := (convex_Ioo 1 2).contractibleSpace ⟨3 / 2, by norm_num, by norm_num⟩
    let _ : ContractibleSpace (Set.Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace Set.nonempty_Ioi
    let y₀ := eUV ⟨x₀, hx₀UV⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective y₀.2
    let fiber : Circle.exp ⁻¹' {y₀.2} := ⟨t, ht⟩
    let eCirc := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv fiber).trans MulOpposite.opMulEquiv.symm
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    let φZ : ℤ →+ ↥(AddSubgroup.zmultiples (2 * Real.pi)) :=
      { toFun := fun n => ⟨n • (2 * Real.pi), ⟨n, rfl⟩⟩
        map_zero' := Subtype.ext (zero_zsmul _)
        map_add' := fun a b => Subtype.ext (add_zsmul (2 * Real.pi) a b) }
    have hφZ_bij : Function.Bijective φZ := by
      refine ⟨fun a b h => ?_, fun ⟨x, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
      have hv := congrArg Subtype.val h
      dsimp [φZ] at hv
      rw [zsmul_eq_mul, zsmul_eq_mul] at hv
      exact_mod_cast mul_right_cancel₀ h2pi_ne hv
    let eZ : Multiplicative ↥(AddSubgroup.zmultiples (2 * Real.pi)) ≃* Multiplicative ℤ :=
      (AddEquiv.ofBijective φZ hφZ_bij).symm.toMultiplicative
    let φ₁ := FundamentalGroup.map (⟨eUV, eUV.continuous⟩ : C(↥(U ∩ V), _)) ⟨x₀, hx₀UV⟩
    let φ₂ := FundamentalGroup.map (ContinuousMap.snd : C(((Set.Ioo (1 : ℝ) 2 × ℝ) × Set.Ioi (0 : ℝ)) × Circle, Circle)) y₀
    refine ⟨(eCirc.trans eZ).toMonoidHom.comp (φ₂.comp φ₁), ?_⟩
    exact (eCirc.trans eZ).injective.comp ((snd_map_injective y₀).comp (homeomorph_map_injective eUV ⟨x₀, hx₀UV⟩))
  obtain ⟨ψ, hψ_inj⟩ := hψ_ex
  -- Helper: for any long knot k and t₀ with 1 < t₀², build Φ : π₁(Exterior k, b0) →* Multiplicative ℝ nonzero on meridian μk
  have hmer_hom : ∀ (k : Plane → Ambient) (hk : IsLongKnot k) (t₀ : ℝ) (ht₀ : 1 < t₀ ^ 2)
      (b0 : Exterior k) (μk : Path b0 b0),
      (∀ t : I, (μk t).1 = (toPlane (t₀, 0), toPlane (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))) →
      ∃ Φ : FundamentalGroup (Exterior k) b0 →* Multiplicative ℝ,
        Multiplicative.toAdd (Φ (Path.Homotopic.Quotient.mk μk)) ≠ 0 := by
    intro k hk t₀ ht₀ b0 μk hμk
    let F : ℝ × ℝ → R4 := fun x => toR4 (k (toPlane x))
    have hF_cd : ContDiff ℝ 2 F :=
      toR4.contDiff.comp ((hk.1.of_le (WithTop.coe_le_coe.mpr le_top)).comp toPlane.contDiff)
    have hF_std : ∀ x : ℝ × ℝ, 1 ≤ x.1 ^ 2 + x.2 ^ 2 → F x = ![x.1, x.2, 0, 0] := by
      intro x hx
      have hn : 1 ≤ ‖toPlane x‖ := by
        have hsq := plane_norm_sq (toPlane (x.1, x.2))
        simp only [toPlane_apply_zero, toPlane_apply_one] at hsq
        nlinarith [norm_nonneg (toPlane x)]
      dsimp [F]; rw [hk.2.2.2.1 (toPlane x) hn]
      ext i; fin_cases i
      · simp [toR4, standardPlane]; rfl
      · simp [toR4, standardPlane]; rfl
      · simp [toR4, standardPlane]
      · simp [toR4, standardPlane]
    have hF_cyl : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 → F x 0 ^ 2 + F x 1 ^ 2 < 1 := by
      intro x hx
      have hn : ‖toPlane x‖ < 1 := by
        have hsq := plane_norm_sq (toPlane (x.1, x.2))
        simp only [toPlane_apply_zero, toPlane_apply_one] at hsq
        nlinarith [norm_nonneg (toPlane x)]
      have hlt := hk.2.2.2.2 (toPlane x) hn
      have hsq2 := plane_norm_sq (k (toPlane x)).1
      have hF0 : F x 0 = (k (toPlane x)).1 0 := rfl
      have hF1 : F x 1 = (k (toPlane x)).1 1 := rfl
      rw [hF0, hF1]; nlinarith [norm_nonneg (k (toPlane x)).1]
    obtain ⟨hΩ_open, ωf, dω, hω_cont, hdω, hdω_cont, hclosed, hmer_mem, hmer_ne⟩ :=
      hGauss F hF_cd hF_std hF_cyl t₀ ht₀
    let Ω : Set R4 := (Set.range F)ᶜ
    have hlocal : ∀ p ∈ Ω, ∃ r > 0, Metric.ball p r ⊆ Ω ∧
        ∃ pot : R4 → ℝ, ∀ q ∈ Metric.ball p r, HasFDerivAt pot (linForm (ωf q)) q := by
      intro p hp
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ_open p hp
      obtain ⟨pot, hpot⟩ := hPoincare Ω ωf dω hω_cont hdω hdω_cont hclosed p r hr hsub
      exact ⟨r, hr, hsub, pot, hpot⟩
    have hmem_iff : ∀ p : Ambient, p ∉ Set.range k ↔ toR4 p ∈ Ω := by
      intro p; constructor
      · rintro hp ⟨x, hx⟩; exact hp ⟨toPlane x, toR4.injective hx⟩
      · rintro hp ⟨y, hy⟩; exact hp ⟨(y 0, y 1), by dsimp [F]; rw [toPlane_eta, hy]⟩
    let eR4 : Exterior k ≃ₜ Ω :=
      toR4.toHomeomorph.subtype (q := fun q => q ∈ Ω) (fun p => hmem_iff p)
    obtain ⟨Φ₀, hΦ₀⟩ := hLineInt Ω ωf hlocal (eR4 b0)
    refine ⟨Φ₀.comp (FundamentalGroup.map (⟨eR4, eR4.continuous⟩ : C(Exterior k, Ω)) b0), ?_⟩
    change Multiplicative.toAdd (Φ₀ (Path.Homotopic.Quotient.mk (μk.map eR4.continuous))) ≠ 0
    have hval := hΦ₀ (μk.map eR4.continuous) (merF t₀) merD
      (fun t => by
        change toR4 (μk t).1 = merF t₀ t
        rw [hμk t]
        ext i; fin_cases i <;> rfl)
      (fun t _ j => by
        fin_cases j
        · simpa [merF, merD] using hasDerivAt_const t t₀
        · simpa [merF, merD] using hasDerivAt_const t (0 : ℝ)
        · have h1 := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
            (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
          have hval : -Real.sin (2 * Real.pi * t) * (2 * Real.pi) = merD t 2 := by
            simp [merD]; ring
          rw [hval] at h1
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        · have h1 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
            (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
          have hval : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = merD t 3 := by
            simp [merD]; ring
          rw [hval] at h1
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (by
        have hmerF_c : Continuous (merF t₀) := by
          unfold merF; refine continuous_pi fun i => ?_; fin_cases i <;> dsimp <;> fun_prop
        have hωμ : ContinuousOn (fun t => ωf (merF t₀ t)) (Set.Icc 0 1) :=
          hω_cont.comp hmerF_c.continuousOn (fun t _ => hmer_mem t)
        unfold dot4
        have hμ'c : ∀ i : Fin 4, ContinuousOn (fun t => merD t i) (Set.Icc 0 1) := fun i => by
          fin_cases i <;> dsimp [merD] <;> exact (Continuous.continuousOn (by fun_prop))
        have hωc : ∀ i : Fin 4, ContinuousOn (fun t => ωf (merF t₀ t) i) (Set.Icc 0 1) := fun i =>
          (continuous_apply i).comp_continuousOn hωμ
        exact ((((hωc 0).mul (hμ'c 0)).add ((hωc 1).mul (hμ'c 1))).add
          ((hωc 2).mul (hμ'c 2))).add ((hωc 3).mul (hμ'c 3)))
    rw [hval]
    exact hmer_ne
  -- Construct the meridian loop μUV in ↥(U ∩ V) at basepoint ⟨x₀, hx₀UV⟩
  have hμUV_mem : ∀ t : I,
      (toPlane (3 / 2, 0), toPlane (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∉ Set.range (connectedSum f g) := by
    intro t
    rw [hUV_ne _ (by rw [toPlane_apply_zero]; norm_num) (by rw [toPlane_apply_zero]; norm_num)]
    intro h0
    have hc := congrArg (fun v : Plane => v 0) h0
    have hs := congrArg (fun v : Plane => v 1) h0
    simp [toPlane_apply_zero, toPlane_apply_one] at hc hs
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    nlinarith
  let μUV : Path (⟨x₀, hx₀UV⟩ : ↥(U ∩ V)) ⟨x₀, hx₀UV⟩ :=
    { toFun := fun t => ⟨⟨(toPlane (3 / 2, 0), toPlane (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))), hμUV_mem t⟩,
        ⟨by dsimp [U]; rw [toPlane_apply_zero]; norm_num, by dsimp [V]; rw [toPlane_apply_zero]; norm_num⟩⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_const.prodMk (toPlane.continuous.comp (by fun_prop : Continuous fun t : I =>
          (Real.cos (2 * Real.pi * (t : ℝ)), Real.sin (2 * Real.pi * (t : ℝ)))))) _) _
      source' := by apply Subtype.ext; apply Subtype.ext; simp [x₀, x₀A]
      target' := by apply Subtype.ext; apply Subtype.ext; simp [x₀, x₀A, Real.cos_two_pi, Real.sin_two_pi] }
  let ιU : FundamentalGroup (↥(U ∩ V)) ⟨x₀, hx₀UV⟩ →* FundamentalGroup U ⟨x₀, hx₀UV.1⟩ :=
    FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)) ⟨x₀, hx₀UV⟩
  let ιV : FundamentalGroup (↥(U ∩ V)) ⟨x₀, hx₀UV⟩ →* FundamentalGroup V ⟨x₀, hx₀UV.2⟩ :=
    FundamentalGroup.map (⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)) ⟨x₀, hx₀UV⟩
  -- Prove ιU is injective via hmer_hom f hf 2
  have hιU_inj : Function.Injective ιU := by
    let μf : Path (eU.symm ⟨x₀, hx₀UV.1⟩) (eU.symm ⟨x₀, hx₀UV.1⟩) :=
      (μUV.map (continuous_subtype_val.subtype_mk (fun p : ↥(U ∩ V) => p.2.1))).map eU.symm.continuous
    have hμf : ∀ t : I, (μf t).1 = (toPlane (2, 0), toPlane (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) := by
      intro t
      apply Prod.ext
      · ext i; fin_cases i
        · change (toPlane (σ₁ ((toPlane (3 / 2, 0)).ofLp 0), (toPlane (3 / 2, 0)).ofLp 1)).ofLp 0 = (toPlane (2, 0)).ofLp 0
          rw [toPlane_apply_zero, toPlane_apply_zero, toPlane_apply_zero]; unfold σ₁; norm_num
        · change (toPlane (σ₁ ((toPlane (3 / 2, 0)).ofLp 0), (toPlane (3 / 2, 0)).ofLp 1)).ofLp 1 = (toPlane (2, 0)).ofLp 1
          rw [toPlane_apply_one, toPlane_apply_one, toPlane_apply_one]
      · rfl
    obtain ⟨Φf, hΦf⟩ := hmer_hom f hf 2 (by norm_num) (eU.symm ⟨x₀, hx₀UV.1⟩) μf hμf
    let ΦU : FundamentalGroup U ⟨x₀, hx₀UV.1⟩ →* Multiplicative ℝ :=
      Φf.comp (FundamentalGroup.map (⟨eU.symm, eU.symm.continuous⟩ : C(U, Exterior f)) ⟨x₀, hx₀UV.1⟩)
    exact injective_of_embed_Z_and_nonzero ψ hψ_inj ιU ΦU (Path.Homotopic.Quotient.mk μUV) hΦf
  -- Prove ιV is injective via hmer_hom g hg (-2)
  have hιV_inj : Function.Injective ιV := by
    let μg : Path (eV.symm ⟨x₀, hx₀UV.2⟩) (eV.symm ⟨x₀, hx₀UV.2⟩) :=
      (μUV.map (continuous_subtype_val.subtype_mk (fun p : ↥(U ∩ V) => p.2.2))).map eV.symm.continuous
    have hμg : ∀ t : I, (μg t).1 = (toPlane (-2, 0), toPlane (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) := by
      intro t
      apply Prod.ext
      · ext i; fin_cases i
        · change (toPlane (σ₂ ((toPlane (3 / 2, 0)).ofLp 0), (toPlane (3 / 2, 0)).ofLp 1)).ofLp 0 = (toPlane (-2, 0)).ofLp 0
          rw [toPlane_apply_zero, toPlane_apply_zero, toPlane_apply_zero]; unfold σ₂; norm_num
        · change (toPlane (σ₂ ((toPlane (3 / 2, 0)).ofLp 0), (toPlane (3 / 2, 0)).ofLp 1)).ofLp 1 = (toPlane (-2, 0)).ofLp 1
          rw [toPlane_apply_one, toPlane_apply_one, toPlane_apply_one]
      · rfl
    obtain ⟨Φg, hΦg⟩ := hmer_hom g hg (-2) (by norm_num) (eV.symm ⟨x₀, hx₀UV.2⟩) μg hμg
    let ΦV : FundamentalGroup V ⟨x₀, hx₀UV.2⟩ →* Multiplicative ℝ :=
      Φg.comp (FundamentalGroup.map (⟨eV.symm, eV.symm.continuous⟩ : C(V, Exterior g)) ⟨x₀, hx₀UV.2⟩)
    exact injective_of_embed_Z_and_nonzero ψ hψ_inj ιV ΦV (Path.Homotopic.Quotient.mk μUV) hΦg
  -- Apply Part 1 (amalgamated free product) and Part 2 (Seifert-van Kampen)
  obtain ⟨G, hG, α, β, hagree, hα_inj, hβ_inj⟩ := hPart1 ιU ιV hιU_inj hιV_inj
  obtain ⟨Ψ, hΨU, hΨV⟩ := hPart2 hU_open hV_open hUV_cov hx₀UV hUV_pc α β hagree
  let inclU := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x₀, hx₀UV.1⟩
  let inclV := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) ⟨x₀, hx₀UV.2⟩
  have hinclU_inj : Function.Injective inclU := by
    have : Function.Injective (Ψ.comp inclU) := by rw [hΨU]; exact hα_inj
    exact Function.Injective.of_comp this
  have hinclV_inj : Function.Injective inclV := by
    have : Function.Injective (Ψ.comp inclV) := by rw [hΨV]; exact hβ_inj
    exact Function.Injective.of_comp this
  let a₀ : Exterior f := eU.symm ⟨x₀, hx₀UV.1⟩
  let b₀ : Exterior g := eV.symm ⟨x₀, hx₀UV.2⟩
  have heUa : eU a₀ = ⟨x₀, hx₀UV.1⟩ := eU.apply_symm_apply ⟨x₀, hx₀UV.1⟩
  have heVb : eV b₀ = ⟨x₀, hx₀UV.2⟩ := eV.apply_symm_apply ⟨x₀, hx₀UV.2⟩
  have hi_ex : ∃ i : FundamentalGroup (Exterior f) a₀ →* FundamentalGroup X x₀, Function.Injective i := by
    have htransport : ∀ {y₁ y₂ : U} (hy : y₁ = y₂),
        (∃ m : FundamentalGroup U y₂ →* FundamentalGroup X x₀, Function.Injective m) →
        ∃ m : FundamentalGroup U y₁ →* FundamentalGroup X x₀, Function.Injective m := by
      intro y₁ y₂ hy h; subst hy; exact h
    obtain ⟨mU, hmU⟩ := htransport heUa ⟨inclU, hinclU_inj⟩
    refine ⟨mU.comp (FundamentalGroup.map (⟨eU, eU.continuous⟩ : C(Exterior f, U)) a₀),
      hmU.comp (homeomorph_map_injective eU a₀)⟩
  have hj_ex : ∃ j : FundamentalGroup (Exterior g) b₀ →* FundamentalGroup X x₀, Function.Injective j := by
    have htransport : ∀ {y₁ y₂ : V} (hy : y₁ = y₂),
        (∃ m : FundamentalGroup V y₂ →* FundamentalGroup X x₀, Function.Injective m) →
        ∃ m : FundamentalGroup V y₁ →* FundamentalGroup X x₀, Function.Injective m := by
      intro y₁ y₂ hy h; subst hy; exact h
    obtain ⟨mV, hmV⟩ := htransport heVb ⟨inclV, hinclV_inj⟩
    refine ⟨mV.comp (FundamentalGroup.map (⟨eV, eV.continuous⟩ : C(Exterior g, V)) b₀),
      hmV.comp (homeomorph_map_injective eV b₀)⟩
  exact ⟨x₀, a₀, b₀, hi_ex, hj_ex⟩

end OMA.Mo404719Part4


theorem OMA.solution : OMA.R_mo_404719_R1.H1 :=
  OMA.Mo404719Part4.part4_main
    (fun ιA ιB hA hB => OMA.Mo404719Part1.amalgamated_injections ιA ιB hA hB)
    (fun hU hV hUV hx₀ hconn α β hagree =>
      OMA.Mo404719Part2.vanKampen_extend hU hV hUV hx₀ hconn α β hagree)
    OMA.Mo404719LineInt.poincare_ball
    OMA.Mo404719LineInt.locally_exact_hom
    OMA.Mo404719Gauss.gauss_closed_form_meridian
