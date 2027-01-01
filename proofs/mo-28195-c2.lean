import OMAStatements.S_mo_28195_c2

namespace OMA.S_mo_28195_c2
open Finset
variable {M L p : ℕ} {x y : Word M}

private lemma memW : x ∈ words M L ↔ x.length = L := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := mem_image.mp h
    simp
  · rintro rfl
    exact mem_image.mpr ⟨x.get, mem_univ _, List.ofFn_get _⟩

private lemma cardW : (words M L).card = M ^ L := by
  unfold words
  rw [card_image_of_injective _ List.ofFn_injective]
  simp

private lemma pad (h : Within p x y) : Within (p+1) x y :=
  Within.step [] y none none h

private lemma reflW (p : ℕ) (x : Word M) : Within p x x := by
  induction p with
  | zero => exact .zero _
  | succ _ ih => exact pad ih

private lemma prepend (c : Fin M) (h : Within p x y) :
    Within p (c :: x) (c :: y) := by
  induction h with
  | zero => exact .zero _
  | step u v a b _ ih => exact Within.step (c :: u) v a b ih

private lemma vary (v : Word M) (h : x.length = y.length) (hp : x.length ≤ p) :
    Within p (x ++ v) (y ++ v) := by
  induction p generalizing x y with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hx, hy]
    exact .zero _
  | succ n ih =>
    cases x with
    | nil =>
      have hy : y = [] := List.length_eq_zero_iff.mp h.symm
      rw [hy]
      exact reflW _ _
    | cons a x =>
      cases y with
      | nil => simp at h
      | cons b y =>
        simp only [List.length_cons, Nat.succ.injEq, Nat.succ_le_succ_iff] at h hp
        exact Within.step [] (y ++ v) (some a) (some b) (prepend a (ih h hp))

private lemma lower (L p : ℕ) (hm : 0 < M) :
    ∃ t ⊆ words M L, Good p t ∧ t.card = M ^ min L p := by
  let v : Word M := List.replicate (L - min L p) ⟨0, hm⟩
  refine ⟨(words M (min L p)).image (fun x => x ++ v), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [memW, List.length_append, memW.mp hx]
    simp only [v, List.length_replicate]
    omega
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact vary v ((memW.mp ha).trans (memW.mp hb).symm) ((memW.mp ha).le.trans (min_le_right _ _))
  · rw [card_image_of_injective _ (by intro a b h; exact List.append_cancel_right h), cardW]

private lemma len (h : Within p x y) : y.length ≤ x.length + p := by
  induction h with
  | zero => simp
  | step u v a b _ ih =>
    cases a <;> cases b <;> simp at ih ⊢ <;> omega

private def edits (B : ℕ) (z : Word M) :=
  (univ : Finset (Bool × Option (Fin M) × Fin (B+1))).image fun d =>
    z.take d.2.2.val ++ d.2.1.toList ++
      (z.drop d.2.2.val).drop (if d.1 then 1 else 0)

private def ball (B : ℕ) (x : Word M) : ℕ → Finset (Word M)
  | 0 => {x}
  | n+1 => (ball B x n).biUnion (edits B)

private lemma cover {B : ℕ} (h : Within p x y) (hb : x.length + p ≤ B) :
    y ∈ ball B x p := by
  induction h with
  | zero => simp [ball]
  | @step n x u v a b h ih =>
    have hl := len h
    simp only [List.length_append] at hl
    rw [ball]
    refine mem_biUnion.mpr ⟨_, ih (by omega), mem_image.mpr
      ⟨(a.isSome, b, ⟨u.length, by omega⟩), mem_univ _, ?_⟩⟩
    cases a <;> simp [List.append_assoc]

private lemma volume (B : ℕ) (x : Word M) (p : ℕ) :
    (ball B x p).card ≤ (2 * (M + 1) * (B + 1)) ^ p := by
  induction p with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ ball B x n, 2 * (M + 1) * (B + 1) := by
        apply sum_le_sum
        intro z _
        unfold edits
        apply card_image_le.trans
        simp [mul_assoc]
      _ = (ball B x n).card * (2 * (M + 1) * (B + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

variable {s : Finset (Word M)} {w : Word M → ℝ}

private lemma sym (p : ℕ) (x y : Word M) : penalty p x y = penalty p y x := by
  unfold penalty
  split_ifs <;> first | rfl | exfalso; grind

private lemma diag (p : ℕ) (x : Word M) : penalty p x x = 1 := by
  simp [penalty]

private lemma diagonal (h : Good p s) (w : Word M → ℝ) :
    energy p s w = ∑ x ∈ s, (w x)^2 := by
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx, diag, mul_one, sq]
  intro y hy hyx
  simp [penalty, Ne.symm hyx, h x hx y hy, h y hy x hx]

private noncomputable def row (p : ℕ) (s : Finset (Word M)) (w : Word M → ℝ) (x : Word M) :=
  ∑ y ∈ s, w y * penalty p x y

private lemma expand (p : ℕ) (hx : x ∉ s) (w : Word M → ℝ) :
    energy p (insert x s) w =
    (w x)^2 + 2 * w x * row p s w x + energy p s w := by
  unfold energy row
  simp only [sum_insert hx, sum_add_distrib, diag, mul_one]
  have e : (∑ y ∈ s, w y * w x * penalty p y x) =
      ∑ y ∈ s, w x * w y * penalty p x y := by
    apply sum_congr rfl
    intro y _
    rw [sym p y x, mul_comm (w y)]
  rw [e]
  have f : (∑ y ∈ s, w x * w y * penalty p x y) =
      w x * ∑ y ∈ s, w y * penalty p x y := by simp [mul_sum, mul_assoc]
  rw [f]
  ring

private lemma agree (p : ℕ) {v : Word M → ℝ} (h : ∀ z ∈ s, v z = w z) :
    energy p s v = energy p s w := by
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [h a ha, h b hb]

private lemma merge (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y)
    (bad : penalty p x y = 1) (cheap : row p s w x ≤ row p s w y)
    (hw : ∀ z ∈ insert x (insert y s), 0 ≤ w z)
    (mass : (∑ z ∈ insert x (insert y s), w z) = 1) :
    ∃ v : Word M → ℝ, (∀ z ∈ insert x s, 0 ≤ v z) ∧
      (∑ z ∈ insert x s, v z) = 1 ∧
      energy p (insert x s) v ≤ energy p (insert x (insert y s)) w := by
  have hx' : x ∉ insert y s := by simp [hne, hx]
  let v := Function.update w x (w x + w y)
  have eq : ∀ z ∈ s, v z = w z := by
    intro z hz
    exact Function.update_of_ne (show z ≠ x by rintro rfl; contradiction) _ _
  have vx : v x = w x + w y := by simp [v]
  have wy := hw y (by simp)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [vx]
      exact add_nonneg (hw _ (by simp)) wy
    · rw [eq z hz]
      exact hw z (by simp [hz])
  · rw [sum_insert hx, vx, sum_congr rfl eq, add_assoc]
    rwa [sum_insert hx', sum_insert hy] at mass
  · have r : row p s v x = row p s w x := by
      apply sum_congr rfl
      intro z hz
      rw [eq z hz]
    have r' : row p (insert y s) w x = w y + row p s w x := by
      simp [row, sum_insert hy, bad]
    rw [expand p hx, vx, r, agree p eq, expand p hx', r', expand p hy]
    nlinarith [mul_le_mul_of_nonneg_left cheap wy]

private lemma reduceSupport (hg : ¬ Good p s) (hw : ∀ z ∈ s, 0 ≤ w z)
    (mass : (∑ z ∈ s, w z) = 1) :
    ∃ t ⊂ s, ∃ v : Word M → ℝ, (∀ z ∈ t, 0 ≤ v z) ∧
      (∑ z ∈ t, v z) = 1 ∧ energy p t v ≤ energy p s w := by
  unfold Good at hg
  push Not at hg
  obtain ⟨a, ha, b, hb, hab⟩ := hg
  have ne : a ≠ b := by rintro rfl; exact hab (reflW _ _)
  have bad : penalty p a b = 1 := by simp [penalty, hab]
  let t := (s.erase a).erase b
  have at' : a ∉ t := by simp [t]
  have bt : b ∉ t := by simp [t]
  have e : insert a (insert b t) = s := by
    unfold t
    rw [insert_erase (mem_erase.mpr ⟨ne.symm, hb⟩), insert_erase ha]
  rcases le_total (row p t w a) (row p t w b) with h | h
  · refine ⟨insert a t, ?_, ?_⟩
    · rw [← e, insert_comm]
      exact ssubset_insert (by simp [ne.symm, bt])
    · rw [← e] at hw mass ⊢
      exact merge at' bt ne bad h hw mass
  · rw [insert_comm] at e
    refine ⟨insert b t, ?_, ?_⟩
    · rw [← e, insert_comm]
      exact ssubset_insert (by simp [ne, at'])
    · rw [← e] at hw mass ⊢
      exact merge bt at' ne.symm ((sym p b a).trans bad) h hw mass

private lemma bound {n : ℕ} (hn : 0 < n)
    (cap : ∀ t ⊆ s, Good p t → t.card ≤ n)
    (hw : ∀ z ∈ s, 0 ≤ w z) (mass : (∑ z ∈ s, w z) = 1) :
    1 / (n : ℝ) ≤ energy p s w := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases h : Good p s
    · rw [diagonal h]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : (s.card : ℝ) ≤ n := by exact_mod_cast cap s (by rfl) h
      have q : 0 ≤ ∑ z ∈ s, ((n : ℝ) * w z - 1)^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      simp only [sub_sq, mul_pow, one_pow, mul_one, sum_add_distrib,
        sum_sub_distrib, ← mul_sum, ← mul_assoc, sum_const, nsmul_eq_mul] at q
      rw [mass] at q
      apply (div_le_iff₀ hn').mpr
      apply le_of_mul_le_mul_left _ hn'
      nlinarith
    · obtain ⟨t, ht, v, hv, hm, he⟩ := reduceSupport h hw mass
      exact (ih t ht (w := v) (fun u hu => cap u (hu.trans ht.1)) hv hm).trans he

private lemma attain (hs : s ⊆ words M L) (h : Good p s) (hn : 0 < s.card) :
    1 / (s.card : ℝ) ∈ values M L p := by
  have hn' : (s.card : ℝ) ≠ 0 := by positivity
  let w : Word M → ℝ := fun x => if x ∈ s then 1 / (s.card : ℝ) else 0
  have zero : ∀ z ∉ s, w z = 0 := fun z hz => if_neg hz
  have const : ∀ z ∈ s, w z = 1 / (s.card : ℝ) := fun z hz => if_pos hz
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x _
    unfold w
    split <;> positivity
  · rw [← sum_subset hs (fun z _ hz => zero z hz), sum_congr rfl const,
      sum_const, nsmul_eq_mul]
    field_simp
  · have eq : energy p s w = energy p (words M L) w := by
      unfold energy
      refine Eq.trans ?_ (sum_subset hs ?_)
      · apply sum_congr rfl
        intro x _
        apply sum_subset hs
        intro y _ hy
        simp [zero y hy]
      · intro x _ hx
        simp [zero x hx]
    rw [← eq, diagonal h, sum_congr rfl (fun z hz => congrArg (fun a : ℝ => a^2) (const z hz)),
      sum_const, nsmul_eq_mul]
    field_simp

end OMA.S_mo_28195_c2

open OMA.S_mo_28195_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_28195_c2.main := by
  classical
  intro M L p hm
  obtain ⟨t, ht, gt, ct⟩ := lower L p hm
  let F := (words M L).powerset.filter (Good p)
  have mem : ∀ s, s ∈ F ↔ s ⊆ words M L ∧ Good p s := by
    intro s
    simp [F]
  obtain ⟨s, hs, maxS⟩ := exists_max_image F Finset.card ⟨t, (mem t).mpr ⟨ht, gt⟩⟩
  obtain ⟨sub, gs⟩ := (mem s).mp hs
  have cap : ∀ u ⊆ words M L, Good p u → u.card ≤ s.card :=
    fun u hu gu => maxS u ((mem u).mpr ⟨hu, gu⟩)
  have lo := cap t ht gt
  rw [ct] at lo
  have pos := lt_of_lt_of_le (pow_pos hm _) lo
  refine ⟨s.card, ⟨⟨s, sub, gs, rfl⟩, ?_⟩, ⟨attain sub gs pos, ?_⟩, lo, le_min ?_ ?_⟩
  · rintro _ ⟨u, hu, gu, rfl⟩
    exact cap u hu gu
  · rintro _ ⟨w, hw, mass, rfl⟩
    exact bound pos cap hw mass
  · rw [← cardW]
    exact card_le_card sub
  · obtain ⟨x, hx⟩ := card_pos.mp pos
    apply le_trans _ (volume (L+p) x p)
    apply card_le_card
    intro y hy
    exact cover (gs x hx y hy) (by rw [memW.mp (sub hx)])
