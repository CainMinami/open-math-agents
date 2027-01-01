import OMAStatements.S_mo_218543_c2
import Mathlib

namespace LineCells
open OMA.S_mo_218543_c2 Classical

variable {n : ℕ}

/-- number of lines above a cell -/
def depth (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = false).card

lemma upd {m b : Fin n → ℝ} {y x : Fin n → Bool} (h : Above m b y x) :
    ∃ k, x k = false ∧ y = Function.update x k true := by
  obtain ⟨-, -, k, h1, h2, h3⟩ := h
  refine ⟨k, h2, funext fun i => ?_⟩
  by_cases hi : i = k
  · subst hi; simp [h1]
  · simp [hi, h3 i hi]

lemma depth_upd {x : Fin n → Bool} {k : Fin n} (hk : x k = false) :
    depth x = depth (Function.update x k true) + 1 := by
  have : (Finset.univ.filter fun i => x i = false) =
      insert k (Finset.univ.filter fun i => Function.update x k true i = false) := by
    ext i
    by_cases hi : i = k
    · subst hi; simp [hk]
    · simp [hi]
  rw [depth, this, Finset.card_insert_of_notMem (by simp), depth]

lemma depth_above {m b : Fin n → ℝ} {y x : Fin n → Bool} (h : Above m b y x) :
    depth x = depth y + 1 := by
  obtain ⟨k, hk, rfl⟩ := upd h
  exact depth_upd hk

noncomputable def wt (m b : Fin n → ℝ) : ℕ → (Fin n → Bool) → ℕ
  | 0, _ => 1
  | j + 1, x => ∑ y with Above m b y x, wt m b j y

lemma depth_zero {x : Fin n → Bool} (h : depth x = 0) : x = fun _ => true := by
  funext i
  by_contra hi
  have : i ∈ Finset.univ.filter fun i => x i = false := by simpa using hi
  rw [depth, Finset.card_eq_zero] at h
  simp [h] at this

lemma exists_weight (m b : Fin n → ℝ) : ∃ w, IsWeight m b w := by
  refine ⟨fun x => wt m b (depth x) x, ?_, fun x _ hx => ?_⟩
  · have : depth (fun _ : Fin n => true) = 0 := by simp [depth]
    simp only [this, wt]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero fun h => hx (depth_zero h)
    simp only [hj, wt]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := depth_above (Finset.mem_filter.1 hy).2
    rw [show depth y = j by omega]

lemma upper (m b : Fin n → ℝ) (w : (Fin n → Bool) → ℕ) (hw : IsWeight m b w) :
    ∀ j x, IsCell m b x → depth x = j → w x ≤ j.factorial := by
  intro j
  induction j with
  | zero => intro x _ h; rw [depth_zero h, hw.1]; simp
  | succ j ih =>
    intro x hx h
    have hne : x ≠ fun _ => true := by rintro rfl; simp [depth] at h
    rw [hw.2 x hx hne]
    have h1 : ∀ y ∈ Finset.univ.filter (fun y => Above m b y x), w y ≤ j.factorial := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      exact ih y hy'.1 (by have := depth_above hy'; omega)
    have h2 : (Finset.univ.filter (fun y => Above m b y x)).card ≤ j + 1 := by
      rw [← h, depth]
      refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun i => x i = false).image
        fun k => Function.update x k true) fun y hy => ?_) Finset.card_image_le
      obtain ⟨k, hk, rfl⟩ := upd (Finset.mem_filter.1 hy).2
      exact Finset.mem_image.2 ⟨k, by simpa using hk, rfl⟩
    calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ (j + 1) * j.factorial := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h2

lemma bot_cell (m b : Fin n → ℝ) : IsCell m b fun _ => false := by
  refine ⟨0, -(∑ i, |b i|) - 1, fun i => ⟨by simp, fun _ => ?_⟩⟩
  have h1 := Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (b i)
  linarith

/-! tangents to the parabola: the lines above a cell form an interval -/

def M (n : ℕ) : Fin n → ℝ := fun i => 2 * (i : ℕ)
def C (n : ℕ) : Fin n → ℝ := fun i => -((i : ℕ) : ℝ) ^ 2

/-- below the lines `a, …, a+j-1` and above the others -/
def I (n a j : ℕ) : Fin n → Bool := fun i => !decide (a ≤ (i : ℕ) ∧ (i : ℕ) < a + j)

lemma I_false {a j : ℕ} {i : Fin n} : I n a j i = false ↔ a ≤ (i : ℕ) ∧ (i : ℕ) < a + j := by
  simp [I]

lemma I_true {a j : ℕ} {i : Fin n} : I n a j i = true ↔ ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < a + j) := by
  rw [← I_false, Bool.not_eq_false]

lemma I_cell (a j : ℕ) (hj : 1 ≤ j) : IsCell (M n) (C n) (I n a j) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨a + (j - 1) / 2, (a + ((j : ℝ) - 1) / 2) ^ 2 - ((j : ℝ) ^ 2 + 1) / 4, fun i => ⟨?_, ?_⟩⟩
  · intro h
    have h' := I_true.1 h
    simp only [M, C]
    rcases lt_or_ge (i : ℕ) a with h1 | h1
    · have : ((i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast h1
      nlinarith
    · have : (a : ℝ) + j ≤ (i : ℕ) := by
        have : a + j ≤ (i : ℕ) := by omega
        exact_mod_cast this
      nlinarith
  · intro h
    obtain ⟨h1, h2⟩ := I_false.1 h
    have h1' : (a : ℝ) ≤ (i : ℕ) := by exact_mod_cast h1
    have h2' : ((i : ℕ) : ℝ) + 1 ≤ a + j := by exact_mod_cast h2
    simp only [M, C]
    nlinarith

lemma top_cell : IsCell (M n) (C n) fun _ => true := by
  refine ⟨0, 1, fun i => ⟨fun _ => ?_, by simp⟩⟩
  simp only [M, C]
  nlinarith [sq_nonneg ((i : ℕ) : ℝ)]

lemma convex {y : Fin n → Bool} (h : IsCell (M n) (C n) y) {i k l : Fin n} (hik : i < k)
    (hkl : k < l) (hi : y i = false) (hl : y l = false) : y k = false := by
  by_contra hk
  obtain ⟨x, z, hz⟩ := h
  have h1 := (hz i).2 hi
  have h2 := (hz l).2 hl
  have h3 := (hz k).1 (by simpa using hk)
  simp only [M, C] at h1 h2 h3
  have h4 : ((i : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast hik
  have h5 : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
  rcases le_total x (k : ℕ) with h | h
  · nlinarith
  · nlinarith

lemma above_iff {a j : ℕ} (hj : 1 ≤ j) (ha : a + (j + 1) ≤ n) (y : Fin n → Bool) :
    Above (M n) (C n) y (I n a (j + 1)) ↔ y = I n a j ∨ y = I n (a + 1) j := by
  constructor
  · rintro ⟨hy, -, k, h1, h2, h3⟩
    rw [I_false] at h2
    have hk : (k : ℕ) = a ∨ (k : ℕ) = a + j := by
      by_contra hc
      have e1 : y ⟨a, by omega⟩ = false := by
        rw [h3 _ (fun h => by rw [Fin.ext_iff] at h; simp only at h; omega), I_false]; simp
      have e2 : y ⟨a + j, by omega⟩ = false := by
        rw [h3 _ (fun h => by rw [Fin.ext_iff] at h; simp only at h; omega), I_false]; simp
      have := convex hy (i := ⟨a, by omega⟩) (k := k) (l := ⟨a + j, by omega⟩)
        (by rw [Fin.lt_def]; simp only; omega) (by rw [Fin.lt_def]; simp only; omega) e1 e2
      simp [this] at h1
    have key : ∀ i : Fin n, y i = true ↔ i = k ∨ I n a (j + 1) i = true := by
      intro i
      by_cases hi : i = k
      · subst hi; simp [h1]
      · simp [hi, h3 i hi]
    rcases hk with hk | hk
    · right
      funext i
      rw [Bool.eq_iff_iff, key, I_true, I_true, Fin.ext_iff]
      omega
    · left
      funext i
      rw [Bool.eq_iff_iff, key, I_true, I_true, Fin.ext_iff]
      omega
  · rintro (rfl | rfl)
    · refine ⟨I_cell _ _ hj, I_cell _ _ (by omega), ⟨a + j, by omega⟩, I_true.2 (by simp),
        I_false.2 (by simp), fun i hi => ?_⟩
      rw [Ne, Fin.ext_iff] at hi
      simp only at hi
      rw [Bool.eq_iff_iff, I_true, I_true]; omega
    · refine ⟨I_cell _ _ hj, I_cell _ _ (by omega), ⟨a, by omega⟩, I_true.2 (by simp),
        I_false.2 (by simp), fun i hi => ?_⟩
      rw [Ne, Fin.ext_iff] at hi
      simp only at hi
      rw [Bool.eq_iff_iff, I_true, I_true]; omega

lemma above_one {a : ℕ} (ha : a < n) (y : Fin n → Bool) :
    Above (M n) (C n) y (I n a 1) ↔ y = fun _ => true := by
  constructor
  · rintro ⟨-, -, k, h1, h2, h3⟩
    rw [I_false] at h2
    funext i
    by_cases hi : i = k
    · rw [hi, h1]
    · rw [h3 i hi, I_true]
      rw [Fin.ext_iff] at hi
      omega
  · rintro rfl
    refine ⟨top_cell, I_cell _ _ le_rfl, ⟨a, ha⟩, rfl, I_false.2 (by simp), fun i hi => ?_⟩
    rw [Ne, Fin.ext_iff] at hi
    simp only at hi
    symm
    rw [I_true]; omega

lemma weight_I (w : (Fin n → Bool) → ℕ) (hw : IsWeight (M n) (C n) w) :
    ∀ j a, a + (j + 1) ≤ n → w (I n a (j + 1)) = 2 ^ j := by
  have hne : ∀ j a, a + (j + 1) ≤ n → I n a (j + 1) ≠ fun _ => true := by
    intro j a h hc
    have h1 : I n a (j + 1) ⟨a, by omega⟩ = false := I_false.2 (by simp)
    simp [hc] at h1
  intro j
  induction j with
  | zero =>
    intro a h
    rw [hw.2 _ (I_cell _ _ le_rfl) (hne 0 a h)]
    have : (Finset.univ.filter fun y => Above (M n) (C n) y (I n a (0 + 1))) = {fun _ => true} := by
      ext y; simpa using above_one (by omega) y
    rw [this, Finset.sum_singleton, hw.1, pow_zero]
  | succ j ih =>
    intro a h
    rw [hw.2 _ (I_cell _ _ (by omega)) (hne _ a h)]
    have : (Finset.univ.filter fun y => Above (M n) (C n) y (I n a (j + 1 + 1))) =
        {I n a (j + 1), I n (a + 1) (j + 1)} := by
      ext y; simpa using above_iff (by omega) h y
    have hd : I n a (j + 1) ≠ I n (a + 1) (j + 1) := by
      intro hc
      have h1 : I n a (j + 1) ⟨a, by omega⟩ = false := I_false.2 (by simp)
      rw [hc, I_false] at h1
      simp at h1
    rw [this, Finset.sum_pair hd, ih a (by omega), ih (a + 1) (by omega), pow_succ]
    ring

end LineCells

theorem OMA.solution : type_of% @OMA.S_mo_218543_c2.main := by
  refine ⟨fun n m b => LineCells.exists_weight m b, fun n m b w hw => ?_, fun n hn =>
    ⟨LineCells.M n, LineCells.C n, ?_, fun w hw => ?_⟩⟩
  · exact LineCells.upper m b w hw n _ (LineCells.bot_cell m b) (by simp [LineCells.depth])
  · intro i j h
    simp only [LineCells.M] at h
    have : ((i : ℕ) : ℝ) = (j : ℕ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · have h := LineCells.weight_I w hw (n - 1) 0 (by omega)
    rw [← h]
    congr 1
    funext i
    symm
    rw [LineCells.I_false]
    omega
