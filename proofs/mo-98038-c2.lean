import OMAStatements.S_mo_98038_c2

open OMA.S_mo_98038_c2 Finset
namespace ResetBounds
variable {n : ℕ} {s : Sample n}

lemma minimal {w : List (T n)} (h : reset s w) : shortest s ≤ w.length :=
  Nat.sInf_le (s := {k | ∃ v, reset s v ∧ v.length = k}) ⟨w,h,rfl⟩

lemma bounds (h : sync s) : 1 ≤ shortest s ∧ shortest s ≤ Fintype.card (T n) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw,he⟩ : ∃ w, reset s w ∧ w.length = shortest s :=
    Nat.sInf_mem (s := {k | ∃ w, reset s w ∧ w.length = k}) ⟨_,v,hv,rfl⟩
  rw [← he]
  refine ⟨hw.1, ?_⟩
  let f := fun i : Fin w.length => run (w.take i.val)
  have noLoop (i j : Fin w.length) (hij : i < j) (eq : f i = f j) : False := by
    let u := w.take i.val ++ w.drop j.val
    have hu : run u = run w := by
      change run (w.take i.val ++ w.drop j.val) = _
      unfold f run at eq
      unfold run
      rw [List.foldl_append, eq, ← List.foldl_append, List.take_append_drop]
    have hl : u.length = i.val + (w.length - j.val) := by
      simp [u]
    have hr : reset s u := by
      refine ⟨by omega, ?_, fun x => by rw [hu, hw.2.2 x]⟩
      intro g hg
      apply hw.2.1
      rcases List.mem_append.mp hg with h1|h2
      · exact List.take_subset _ _ h1
      · exact List.drop_subset _ _ h2
    have := minimal hr
    omega
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact (noLoop i j lt eq).elim
    · exact e
    · exact (noLoop j i gt eq.symm).elim
  simpa using Fintype.card_le_of_injective f inj

def square (a : Fin 3 → Fin n) (x : X n) : X n :=
  if h : x.val < n then 0 else (a ⟨x.val - n, by omega⟩).castAdd 3

lemma square_inj : Function.Injective (@square n) := by
  intro a b e
  funext i
  have h := congrFun e (⟨n+i.val,by omega⟩ : X n)
  apply Fin.ext
  simpa [square] using congrArg Fin.val h

lemma square_reset (hn : 5 ≤ n) (a : Fin 3 → Fin n) (ha : square a ∈ s) :
    reset s [square a, square a] := by
  have hz (x : X n) : (square a x).val < n := by
    unfold square
    split
    · change 0 < n
      omega
    · exact (a _).isLt
  have h (x : X n) : square a (square a x) = 0 := by
    exact dif_pos (hz x)
  exact ⟨by simp, by simp [ha], fun x => (h x).trans (h 0).symm⟩

def miss (b : Sample n) (s : Sample n) := ¬ ∃ g ∈ b, g ∈ s

open scoped Classical in
lemma count (b : Sample n) (D : Finset (Sample n)) :
    ((D.filter (miss b)).card : ℝ) * 2 ^ b.card ≤ (Fintype.card (Sample n) : ℝ) := by
  have sub : D.filter (miss b) ⊆ (univ \ b).powerset := by
    intro a ha
    apply mem_powerset.mpr
    intro g hg
    exact mem_sdiff.mpr ⟨mem_univ _,fun hb => (mem_filter.mp ha).2 ⟨g,hb,hg⟩⟩
  have le := Nat.mul_le_mul_right (2 ^ b.card) (card_le_card sub)
  rw [card_powerset, ← pow_add, card_sdiff_of_subset (subset_univ b),
    Nat.sub_add_cancel (card_le_card (subset_univ b)), card_univ] at le
  unfold Sample
  rw [Fintype.card_finset]
  exact_mod_cast le

def constants (n : ℕ) : Sample n := univ.image (fun x : X n => fun _ : X n => x)
def squares (n : ℕ) : Sample n := univ.image (@square n)

lemma one (A : Sample n → Sample n) (ha : ∀ s, s ⊆ A s)
    (h : ¬ miss (constants n) s) : sync (A s) ∧ shortest (A s) ≤ 1 := by
  obtain ⟨g,hg,gs⟩ := not_not.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hg
  have hr : reset (A s) [fun _ => x] := ⟨by simp, by simp [ha s gs], fun _ => rfl⟩
  exact ⟨⟨_,hr⟩,minimal hr⟩

lemma growth (hn : 5 ≤ n) :
    (Fintype.card (T n) : ℝ) * 2 ^ (n+3) ≤ (2 : ℝ) ^ (n^3) := by
  have e : (n+3)*(n+3)+(n+3) ≤ n^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    nlinarith [Nat.zero_le (k^3)]
  have h : (n+3)^(n+3) * 2^(n+3) ≤ (2 : ℕ)^(n^3) := by
    calc
      _ ≤ (2^(n+3))^(n+3) * 2^(n+3) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) e
  rw [show Fintype.card (T n) = (n+3)^(n+3) by simp [T,X]]
  exact_mod_cast h

open scoped Classical

lemma pointwise (hn : 5 ≤ n) (A : Sample n → Sample n) (ha : ∀ s, s ⊆ A s)
    (hs : sync (A s)) :
    (shortest (A s) : ℝ) ≤ 1 + (if miss (constants n) s then 1 else 0) +
    (if miss (squares n) s then 1 else 0) * (Fintype.card (T n) : ℝ) := by
  split_ifs with c q q
  · have h : (shortest (A s) : ℝ) ≤ Fintype.card (T n) := by exact_mod_cast (bounds hs).2
    linarith
  · obtain ⟨g,hg,gs⟩ := not_not.mp q
    obtain ⟨a,_,rfl⟩ := mem_image.mp hg
    have h : shortest (A s) ≤ 2 := minimal (square_reset hn a (ha s gs))
    norm_num
    exact_mod_cast h
  · have h : (shortest (A s) : ℝ) ≤ 1 := by exact_mod_cast (one A ha c).2
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (T n))]
  · simpa using (show (shortest (A s) : ℝ) ≤ 1 by exact_mod_cast (one A ha c).2)

lemma const_count (D : Finset (Sample n)) :
    ((D.filter (miss (constants n))).card : ℝ) * 2 ^ (n+3) ≤ (Fintype.card (Sample n) : ℝ) := by
  have h : (constants n).card = n + 3 := by
    unfold constants
    rw [card_image_of_injective _ (by intro x y e; exact congrFun e 0)]
    simp [X]
  simpa only [h] using count (constants n) D

lemma sq_count (hn : 5 ≤ n) (D : Finset (Sample n)) :
    ((D.filter (miss (squares n))).card : ℝ) * Fintype.card (T n) * 2 ^ (n+3) ≤
      (Fintype.card (Sample n) : ℝ) := by
  have h : (squares n).card = n^3 := by
    unfold squares
    rw [card_image_of_injective _ square_inj]
    simp
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (growth hn) (Nat.cast_nonneg _))
  simpa only [h] using count (squares n) D

end ResetBounds
open ResetBounds
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_98038_c2.main := by
  intro n hn
  refine ⟨fun s => subset_union_left, ?_⟩
  intro A ha
  let D := successes A
  let M : ℝ := Fintype.card (Sample n)
  let d : ℝ := D.card
  let p : ℝ := 2^(n+3)
  have hp : 2 ≤ p := by
    unfold p
    exact le_self_pow₀ (by norm_num) (by omega)
  have pp : 0 < p := by linarith
  have mp : 0 < M := by unfold M; positivity
  have hd : d ≤ M := by unfold d M; exact_mod_cast card_le_univ D
  have sub : univ \ D ⊆ univ.filter (miss (constants n)) := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _, (one A ha h).1⟩)
  have fail : (M-d)*p ≤ M := by
    have h : ((univ \ D).card : ℝ) ≤ ((univ.filter (miss (constants n))).card : ℝ) :=
      by exact_mod_cast card_le_card sub
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Nat.cast_sub (card_le_univ D)] at h
    exact le_trans (mul_le_mul_of_nonneg_right h pp.le) (const_count univ)
  have half : M ≤ 2*d := by nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hd)]
  have dp : 0 < d := by linarith
  have hs (s) (h : s ∈ D) : sync (A s) := (mem_filter.mp h).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 - 1/p ≤ d/M
    rw [le_div_iff₀ mp, sub_mul, one_mul, div_mul_eq_mul_div, one_mul, sub_le_comm,
      le_div_iff₀ pp]
    exact fail
  · exact (div_le_one mp).mpr hd
  · apply (le_div_iff₀ dp).mpr
    rw [one_mul]
    calc
      d = ∑ _s ∈ D, (1 : ℝ) := by simp [d]
      _ ≤ _ := sum_le_sum fun s h => by exact_mod_cast (bounds (hs s h)).1
  · apply (div_le_iff₀ dp).mpr
    have h := sum_le_sum (s := D) (fun s h => pointwise hn A ha (hs s h))
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      sum_boole, ← sum_mul, sum_boole] at h
    apply h.trans
    change d + _ + _ ≤ (1 + 4/p)*d
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_assoc, add_le_add_iff_left,
      le_div_iff₀ pp, add_mul]
    have hc := const_count D
    have hq := sq_count hn D
    unfold p
    unfold M at half
    linarith
