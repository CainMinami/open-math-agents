import OMAStatements.S_arxiv_1810_10402_c2
import Mathlib


open OMA.S_arxiv_1810_10402_c2

namespace ShufB

open Equiv in
theorem perm3 {M : Type*} [AddCommMonoid M] (i : Fin 3 → ℕ) (F : ℕ → ℕ → ℕ → M) :
      ∑ σ : Equiv.Perm (Fin 3), F (i (σ 0)) (i (σ 1)) (i (σ 2)) =
      F (i 0) (i 1) (i 2) + F (i 0) (i 2) (i 1) + F (i 1) (i 0) (i 2) + F (i 1) (i 2) (i 0)
       + F (i 2) (i 0) (i 1) + F (i 2) (i 1) (i 0) := by
  have hu : (Finset.univ : Finset (Perm (Fin 3))) = {1, swap 1 2, swap 0 1, swap 0 1 * swap 1 2,
    swap 1 2 * swap 0 1, swap 0 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e : ∀ σ : Perm (Fin 3), ∀ a b c : Fin 3, σ 0 = a → σ 1 = b → σ 2 = c →
     F (i (σ 0)) (i (σ 1)) (i (σ 2)) = F (i a) (i b) (i c) := by rintro _ _ _ _ rfl rfl rfl; rfl
  rw [e 1 0 1 2 (by decide) (by decide) (by decide), e (swap 1 2) 0 2 1 (by decide) (by decide) (by decide),
    e (swap 0 1) 1 0 2 (by decide) (by decide) (by decide),
    e (swap 0 1 * swap 1 2) 1 2 0 (by decide) (by decide) (by decide),
    e (swap 1 2 * swap 0 1) 2 0 1 (by decide) (by decide) (by decide),
    e (swap 0 2) 2 1 0 (by decide) (by decide) (by decide)]
  simp only [add_assoc]

section
variable {V E : Type} [DecidableEq V] [Fintype E] (s t : E → V) (w : E → ℂ)

theorem assoc (f g k : Finset (V × ℂ) → ℂ) :
    star s t w (star s t w f g) k = star s t w f (star s t w g k) := by
  funext S
  simp only [OMA.S_arxiv_1810_10402_c2.star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 le_rfl⟩
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨C, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have hd : Disjoint A B := (Finset.disjoint_of_subset_left h.2 Finset.sdiff_disjoint).symm
    simp [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨C, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    obtain ⟨hC, hA⟩ := h
    have e1 : (S \ A) \ (C \ A) = S \ C := by
      ext x; simp only [Finset.mem_sdiff]
      have := @hA x
      tauto
    have e2 : S \ A = (C \ A) ∪ (S \ C) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      have := @hA x; have := @hC x
      tauto
    have d2 : Disjoint (C \ A) (S \ C) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    have e3 : ∏ p ∈ C, ∏ q ∈ S \ C, fac s t w p q =
        (∏ p ∈ C \ A, ∏ q ∈ S \ C, fac s t w p q) * ∏ p ∈ A, ∏ q ∈ S \ C, fac s t w p q :=
      (Finset.prod_sdiff hA).symm
    have e4 : ∏ p ∈ A, ∏ q ∈ S \ A, fac s t w p q =
        (∏ p ∈ A, ∏ q ∈ C \ A, fac s t w p q) * ∏ p ∈ A, ∏ q ∈ S \ C, fac s t w p q := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [e2, Finset.prod_union d2]
    dsimp only
    rw [e1, e3, e4]; ring

theorem unit_star (f : Finset (V × ℂ) → ℂ) : star s t w unit f = f := by
  funext S
  rw [OMA.S_arxiv_1810_10402_c2.star, Finset.sum_eq_single ∅]
  · simp [unit]
  · intro A _ hA; simp [unit, hA]
  · simp

theorem star_unit (f : Finset (V × ℂ) → ℂ) : star s t w f unit = f := by
  funext S
  rw [OMA.S_arxiv_1810_10402_c2.star, Finset.sum_eq_single S]
  · simp [unit]
  · intro A hA hne
    have : S \ A ≠ ∅ := fun h => hne
      (Finset.Subset.antisymm (Finset.mem_powerset.1 hA) (Finset.sdiff_eq_empty_iff_subset.1 h))
    simp [unit, this]
  · simp

theorem pt_pt (p q : V × ℂ) (hpq : p ≠ q) (S : Finset (V × ℂ)) :
    star s t w (pt p) (pt q) S = if S = {p, q} then fac s t w p q else 0 := by
  have hdiff : ({p, q} : Finset (V × ℂ)) \ {p} = {q} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact ⟨Or.inr rfl, Ne.symm hpq⟩
  rw [OMA.S_arxiv_1810_10402_c2.star]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single {p}]
    · rw [hdiff]; simp [pt]
    · intro A _ hA; simp [pt, hA]
    · intro h; exact absurd (Finset.mem_powerset.2 (by simp)) h
  · refine Finset.sum_eq_zero fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    by_cases h1 : A = {p}
    · by_cases h2 : S \ A = {q}
      · exfalso; apply h
        rw [← Finset.union_sdiff_of_subset hA, h1] 
        rw [h1] at h2; rw [h2]; rfl
      · simp [pt, h2]
    · simp [pt, h1]

end

section three
variable (h : Fin 3 → ℂ)

theorem gen_star (a : ℕ) (g : Finset (Unit × ℂ) → ℂ) (S : Finset (Unit × ℂ)) :
    star3 h (gen a) g S = ∑ p ∈ S, p.2 ^ a * g (S.erase p) *
      ∏ q ∈ S.erase p, fac (fun _ : Fin 3 => ()) (fun _ => ()) h p q := by
  rw [star3, OMA.S_arxiv_1810_10402_c2.star]
  have : S.powersetCard 1 ⊆ S.powerset := fun A hA =>
    Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hA).1
  rw [← Finset.sum_subset this, Finset.powersetCard_one, Finset.sum_map]
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp [gen, Finset.sdiff_singleton_eq_erase]
  · intro A hA hA'
    have : A.card ≠ 1 := fun hc => hA' (Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hA, hc⟩)
    simp [gen, this]

noncomputable def ph (x y : ℂ) : ℂ := (x - y - h 0) * (x - y - h 1) * (x - y - h 2) / (x - y)

theorem fac3 (p q : Unit × ℂ) : fac (fun _ : Fin 3 => ()) (fun _ => ()) h p q = ph h p.2 q.2 := by
  simp [fac, ph, Fin.prod_univ_three]

theorem two_ne (a b : ℕ) (S : Finset (Unit × ℂ)) (hS : S.card ≠ 2) :
    star3 h (gen a) (gen b) S = 0 := by
  rw [gen_star]
  refine Finset.sum_eq_zero fun p hp => ?_
  have : (S.erase p).card ≠ 1 := by rw [Finset.card_erase_of_mem hp]; omega
  simp [gen, this]

theorem two_eq (a b : ℕ) (p q : Unit × ℂ) (hpq : p ≠ q) :
    star3 h (gen a) (gen b) {p, q} =
      p.2 ^ a * q.2 ^ b * ph h p.2 q.2 + q.2 ^ a * p.2 ^ b * ph h q.2 p.2 := by
  have e1 : ({p, q} : Finset (Unit × ℂ)).erase p = {q} := by
    rw [Finset.erase_insert]; simpa using hpq
  have e2 : ({p, q} : Finset (Unit × ℂ)).erase q = {p} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hpq.symm
  rw [gen_star, Finset.sum_pair hpq, e1, e2]
  simp [gen, fac3]

theorem three_ne (a b c : ℕ) (S : Finset (Unit × ℂ)) (hS : S.card ≠ 3) :
    star3 h (gen a) (star3 h (gen b) (gen c)) S = 0 := by
  rw [gen_star]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [two_ne h b c _ (by rw [Finset.card_erase_of_mem hp]; omega)]
  simp

noncomputable def G (x y z : ℂ) : ℂ := ph h x y * ph h x z * ph h y z

theorem three_eq (a b c : ℕ) (p q r : Unit × ℂ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    star3 h (gen a) (star3 h (gen b) (gen c)) {p, q, r} =
      p.2 ^ a * q.2 ^ b * r.2 ^ c * G h p.2 q.2 r.2 + p.2 ^ a * r.2 ^ b * q.2 ^ c * G h p.2 r.2 q.2
      + q.2 ^ a * p.2 ^ b * r.2 ^ c * G h q.2 p.2 r.2 + q.2 ^ a * r.2 ^ b * p.2 ^ c * G h q.2 r.2 p.2
      + r.2 ^ a * p.2 ^ b * q.2 ^ c * G h r.2 p.2 q.2
      + r.2 ^ a * q.2 ^ b * p.2 ^ c * G h r.2 q.2 p.2 := by
  have e1 : ({p, q, r} : Finset (Unit × ℂ)).erase p = {q, r} := by
    rw [Finset.erase_insert]; simp [hpq, hpr]
  have e2 : ({p, q, r} : Finset (Unit × ℂ)).erase q = {p, r} := by
    rw [Finset.insert_comm, Finset.erase_insert]; simp [hpq.symm, hqr]
  have e3 : ({p, q, r} : Finset (Unit × ℂ)).erase r = {p, q} := by
    rw [show ({p, q, r} : Finset (Unit × ℂ)) = {r, p, q} by ext; simp; tauto, Finset.erase_insert]
    simp [hpr.symm, hqr.symm]
  rw [gen_star, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr, e1, e2, e3,
    two_eq h _ _ _ _ hqr, two_eq h _ _ _ _ hpr, two_eq h _ _ _ _ hpq,
    Finset.prod_pair hqr, Finset.prod_pair hpr, Finset.prod_pair hpq]
  simp only [fac3, G]
  ring

theorem Y1 (hh : h 0 + h 1 + h 2 = 0) (i j : ℕ) :
    br h (gen (i + 3)) (gen j) - (3 : ℂ) • br h (gen (i + 2)) (gen (j + 1))
          + (3 : ℂ) • br h (gen (i + 1)) (gen (j + 2)) - br h (gen i) (gen (j + 3))
          + (h 0 * h 1 + h 1 * h 2 + h 0 * h 2) •
            (br h (gen (i + 1)) (gen j) - br h (gen i) (gen (j + 1))) =
        -(h 0 * h 1 * h 2) • (star3 h (gen i) (gen j) + star3 h (gen j) (gen i)) := by
  funext S
  simp only [br, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S.card = 2
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hS
    simp only [two_eq h _ _ _ _ hpq]
    have h1 : p.2 - q.2 ≠ 0 := sub_ne_zero.2 fun h => hpq (Prod.ext rfl h)
    have h2 : q.2 - p.2 ≠ 0 := sub_ne_zero.2 fun h => hpq (Prod.ext rfl h.symm)
    have h3 : h 2 = -h 0 - h 1 := by linear_combination hh
    have e : ph h q.2 p.2 = (p.2 - q.2 + h 0) * (p.2 - q.2 + h 1) * (p.2 - q.2 + h 2) / (p.2 - q.2) := by
      rw [ph, div_eq_div_iff h2 h1]; ring
    rw [e, ph, h3]
    generalize p.2 = x at *
    generalize q.2 = y at *
    simp only [pow_add, pow_one]
    generalize x ^ i = a
    generalize y ^ i = b
    generalize x ^ j = c
    generalize y ^ j = d
    field_simp
    ring
  · simp only [two_ne h _ _ S hS]; simp

theorem br3 (a b c : ℕ) : br h (gen a) (br h (gen b) (gen c)) =
    star3 h (gen a) (star3 h (gen b) (gen c)) - star3 h (gen a) (star3 h (gen c) (gen b))
    - star3 h (gen b) (star3 h (gen c) (gen a)) + star3 h (gen c) (star3 h (gen b) (gen a)) := by
  have l : ∀ f g k, star3 h f (g - k) = star3 h f g - star3 h f k := by
    intro f g k; funext S
    simp only [star3, OMA.S_arxiv_1810_10402_c2.star, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have r : ∀ f g k, star3 h (g - k) f = star3 h g f - star3 h k f := by
    intro f g k; funext S
    simp only [star3, OMA.S_arxiv_1810_10402_c2.star, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have as : ∀ f g k, star3 h (star3 h f g) k = star3 h f (star3 h g k) := assoc _ _ _
  rw [br, br, l, r, as, as]; abel

theorem key (hh : h 0 + h 1 + h 2 = 0) (x y z : ℂ) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    (x - 2 * y + z) * G h x y z + (x - 2 * z + y) * G h x z y + (y - 2 * x + z) * G h y x z
    + (y - 2 * z + x) * G h y z x + (z - 2 * x + y) * G h z x y + (z - 2 * y + x) * G h z y x = 0 := by
  have e : ∀ u v : ℂ, ph h u v = ((u - v) ^ 3 + (h 0 * h 1 + h 1 * h 2 + h 0 * h 2) * (u - v)
      - h 0 * h 1 * h 2) / (u - v) := by
    intro u v
    rw [ph]; congr 1
    linear_combination -(u - v) ^ 2 * hh
  have e' : ∀ u v : ℂ, ph h v u = ((u - v) ^ 3 + (h 0 * h 1 + h 1 * h 2 + h 0 * h 2) * (u - v)
      + h 0 * h 1 * h 2) / (u - v) := by
    intro u v
    rw [e, ← neg_sub u v, div_neg, ← neg_div]; congr 1; ring
  simp only [G]
  rw [e' x y, e' x z, e' y z, e x y, e x z, e y z]
  generalize h 0 * h 1 + h 1 * h 2 + h 0 * h 2 = s2
  generalize h 0 * h 1 * h 2 = s3
  have n1 := sub_ne_zero.2 h1
  have n2 := sub_ne_zero.2 h2
  have n3 := sub_ne_zero.2 h3
  field_simp
  ring

theorem Y6 (hh : h 0 + h 1 + h 2 = 0) (i : Fin 3 → ℕ) : ∑ σ : Equiv.Perm (Fin 3),
        br h (gen (i (σ 0))) (br h (gen (i (σ 1))) (gen (i (σ 2) + 1))) = 0 := by
  rw [perm3 i fun a b c => br h (gen a) (br h (gen b) (gen (c + 1)))]
  simp only [br3]
  funext S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  by_cases hS : S.card = 3
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 hS
    simp only [three_eq h _ _ _ _ _ _ hpq hpr hqr]
    have ne : ∀ u v : Unit × ℂ, u ≠ v → u.2 ≠ v.2 := fun u v huv h => huv (Prod.ext rfl h)
    have k := key h hh p.2 q.2 r.2 (ne _ _ hpq) (ne _ _ hpr) (ne _ _ hqr)
    generalize p.2 = x at *
    generalize q.2 = y at *
    generalize r.2 = z at *
    simp only [pow_succ]
    linear_combination (x ^ i 0 * y ^ i 1 * z ^ i 2 + x ^ i 0 * y ^ i 2 * z ^ i 1
      + x ^ i 1 * y ^ i 0 * z ^ i 2 + x ^ i 1 * y ^ i 2 * z ^ i 0
      + x ^ i 2 * y ^ i 0 * z ^ i 1 + x ^ i 2 * y ^ i 1 * z ^ i 0) * k
  · simp only [three_ne h _ _ _ S hS]; simp

end three
end ShufB

open ShufB in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10402_c2.main := by
  refine ⟨fun V E _ _ s t w => ⟨assoc s t w, fun f => ⟨unit_star s t w f, star_unit s t w f⟩, ?_⟩,
    fun h hh => ⟨Y1 h hh, Y6 h hh⟩⟩
  intro p q hpq
  funext S
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [pt_pt s t w p q hpq, pt_pt s t w q p hpq.symm, Finset.pair_comm q p]
  split_ifs
  · ring
  · simp
