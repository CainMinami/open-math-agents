import OMAStatements.S_mo_283324_c2
import Mathlib

namespace W5_283324
open OMA.S_mo_283324_c2
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

theorem ball_add (m k : ℕ) : ball S (m + k) = ball S m * ball S k := pow_add _ _ _

theorem ball_mono {m k : ℕ} (h : m ≤ k) : ball S m ⊆ ball S k :=
  Finset.pow_subset_pow_right (Finset.mem_insert_self _ _) h

theorem ball_inv (k : ℕ) {x : G} (hx : x ∈ ball S k) : x⁻¹ ∈ ball S k := by
  have h : (ball S k)⁻¹ = ball S k := by
    unfold ball
    rw [← inv_pow]
    congr 1
    ext y
    simp only [Finset.mem_inv', Finset.mem_insert, Finset.mem_union, inv_eq_one, inv_inv]
    tauto
  rw [← h]; exact Finset.inv_mem_inv hx

theorem exists_ball (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) : ∃ k, g ∈ ball S k := by
  have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [ball, pow_one]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  | one => exact ⟨0, by simp [ball]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨m + k, by rw [ball_add]; exact Finset.mul_mem_mul hm hk⟩
  | inv x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, ball_inv S m hm⟩

theorem growth [Fintype G] (hS : Subgroup.closure (S : Set G) = ⊤) (k : ℕ)
    (h : ball S k ≠ Finset.univ) : (ball S k).card < (ball S (k + 1)).card := by
  refine lt_of_le_of_ne (Finset.card_le_card (ball_mono S (Nat.le_succ k))) fun he => h ?_
  have h1 : ball S (k + 1) = ball S k :=
    (Finset.eq_of_subset_of_card_le (ball_mono S (Nat.le_succ k)) he.ge).symm
  have h2 : ∀ m, ball S (k + m) = ball S k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, ball_add, ih, ← ball_add, h1]
  rw [Finset.eq_univ_iff_forall]
  intro g
  obtain ⟨m, hm⟩ := exists_ball S hS g
  rw [← h2 m]
  exact ball_mono S (Nat.le_add_left m k) hm

theorem half [Fintype G] (k : ℕ) (h : Fintype.card G < 2 * (ball S k).card) :
    ball S (2 * k) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro g
  have hnd : ¬ Disjoint (ball S k) ((ball S k).image (g * ·)) := by
    intro hd
    have h1 := Finset.card_le_univ (ball S k ∪ (ball S k).image (g * ·))
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (mul_right_injective g)] at h1
    omega
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨c, hc, hc'⟩ := hnd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc'
  rw [two_mul, ball_add]
  have := Finset.mul_mem_mul hc (ball_inv S k hb)
  simpa using this

theorem triple [Fintype G] (hS : Subgroup.closure (S : Set G) = ⊤) (k : ℕ)
    (h : ball S (2 * k) ≠ Finset.univ) : 2 * (ball S k).card ≤ (ball S (3 * k + 1)).card := by
  obtain ⟨g, hg, hg'⟩ := Finset.exists_mem_notMem_of_card_lt_card (growth S hS _ h)
  have hd : Disjoint (ball S k) ((ball S k).image (g * ·)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc'
    apply hg'
    rw [two_mul, ball_add]
    have := Finset.mul_mem_mul hc (ball_inv S k hb)
    simpa using this
  have hsub : ball S k ∪ (ball S k).image (g * ·) ⊆ ball S (3 * k + 1) := by
    refine Finset.union_subset (ball_mono S (by omega)) ?_
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rw [show 3 * k + 1 = (2 * k + 1) + k by ring, ball_add]
    exact Finset.mul_mem_mul hg hb
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (mul_right_injective g)] at this
  omega

/-- number of points of `A` that left multiplication by `g` moves out of `A` -/
def out (A : Finset G) (g : G) : ℕ := (A.filter fun a => g * a ∉ A).card

theorem out_mul (A : Finset G) (g h : G) : out A (g * h) ≤ out A g + out A h := by
  have hsub : (A.filter fun a => g * h * a ∉ A) ⊆
      (A.filter fun a => h * a ∈ A ∧ g * (h * a) ∉ A) ∪ (A.filter fun a => h * a ∉ A) := by
    intro a ha
    rw [Finset.mem_filter, mul_assoc] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ?_ _
  refine Finset.card_le_card_of_injOn (h * ·) (fun a ha => ?_) (mul_right_injective h).injOn
  have ha' := Finset.mem_filter.1 ha
  exact Finset.mem_filter.2 ha'.2

theorem out_ball (k D : ℕ) : ∀ g ∈ ball S D,
    out (ball S k) g ≤ D * ((ball S (k + 1)).card - (ball S k).card) := by
  induction D with
  | zero =>
    intro g hg
    have : g = 1 := by simpa [ball] using hg
    subst this
    simp [out]
  | succ D ih =>
    intro g hg
    rw [ball_add] at hg
    obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_mul.1 hg
    refine (out_mul _ x s).trans ?_
    rw [Nat.succ_mul]
    refine Nat.add_le_add (ih x hx) ?_
    rw [← Finset.card_sdiff_of_subset (ball_mono S (Nat.le_succ k))]
    refine Finset.card_le_card_of_injOn (s * ·) (fun a ha => ?_) (mul_right_injective s).injOn
    have ha' := Finset.mem_filter.1 ha
    refine Finset.mem_sdiff.2 ⟨?_, ha'.2⟩
    rw [Nat.succ_eq_add_one, add_comm k 1, ball_add]
    exact Finset.mul_mem_mul hs ha'.1

theorem out_sum [Fintype G] (A : Finset G) :
    ∑ g, out A g = A.card * (Fintype.card G - A.card) := by
  have h1 : ∑ g, out A g = ∑ a ∈ A, (Finset.univ.filter fun g : G => g * a ∉ A).card := by
    simp only [out, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.sum_const_nat]
  intro a _
  rw [← Finset.card_compl]
  refine Finset.card_bij (fun g _ => g * a) (fun g hg => ?_) (fun g _ h _ e => mul_right_cancel e)
    (fun c hc => ⟨c * a⁻¹, ?_, by simp⟩)
  · simpa using hg
  · simpa using hc

theorem expansion [Fintype G] (k D : ℕ) (hD : ball S D = Finset.univ) :
    ((ball S k).card : ℝ) * (Fintype.card G - (ball S k).card) ≤
      D * Fintype.card G * ((ball S (k + 1)).card - (ball S k).card) := by
  have h1 : ∑ g, out (ball S k) g ≤
      ∑ _g : G, D * ((ball S (k + 1)).card - (ball S k).card) :=
    Finset.sum_le_sum fun g _ => out_ball S k D g (hD ▸ Finset.mem_univ g)
  rw [out_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have h2 : (((ball S k).card * (Fintype.card G - (ball S k).card) : ℕ) : ℝ) ≤
      ((Fintype.card G * (D * ((ball S (k + 1)).card - (ball S k).card)) : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Finset.card_le_univ _),
    Nat.cast_sub (Finset.card_le_card (ball_mono S (Nat.le_succ k)))] at h2
  linarith

end W5_283324

theorem OMA.solution : type_of% @OMA.S_mo_283324_c2.main :=
  fun _ _ _ _ S hS k => ⟨W5_283324.growth S hS k, W5_283324.half S k, W5_283324.triple S hS k,
    fun D hD => W5_283324.expansion S k D hD⟩
