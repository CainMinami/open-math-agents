import OMAStatements.S_arxiv_2302_11625_c2
import Mathlib

namespace QP
open OMA.S_arxiv_2302_11625_c2

variable {K : Type} [Field K] {q : K}

section abs
variable {B : Type} [Ring B] [Algebra K B] {X Y : B}

/-- The normally ordered monomial `y^j x^i`. -/
def mon (X Y : B) (m : ℕ × ℕ) : B := Y ^ m.2 * X ^ m.1

lemma xy_pow (rel : X * Y = q • (Y * X)) (i j : ℕ) : X ^ i * Y ^ j = q ^ (i * j) • (Y ^ j * X ^ i) := by
  have h1 : ∀ j, X * Y ^ j = q ^ j • (Y ^ j * X) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, rel, mul_smul_comm, smul_smul, ← mul_assoc, pow_succ]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul, mul_assoc, ← pow_add]
    congr 2; ring

lemma mon_mul (rel : X * Y = q • (Y * X)) (m n : ℕ × ℕ) : mon X Y m * mon X Y n = q ^ (m.1 * n.2) • mon X Y (m + n) := by
  simp only [mon, Prod.fst_add, Prod.snd_add]
  rw [mul_assoc, ← mul_assoc (X ^ m.1), xy_pow rel, smul_mul_assoc, mul_smul_comm, pow_add, pow_add]
  simp only [mul_assoc]

lemma span_closed (rel : X * Y = q • (Y * X)) (v : B) (hv : v ∈ Submodule.span K (Set.range (mon X Y))) :
    X * v ∈ Submodule.span K (Set.range (mon X Y)) ∧ Y * v ∈ Submodule.span K (Set.range (mon X Y)) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨m, rfl⟩ := h
    have h1 := mon_mul rel (1, 0) m
    have h2 := mon_mul rel (0, 1) m
    rw [show mon X Y (1, 0) = X by simp [mon]] at h1
    rw [show mon X Y (0, 1) = Y by simp [mon]] at h2
    rw [h1, h2]
    exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, mul_add]; exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
  | smul c v _ hv =>
    rw [mul_smul_comm, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ _ hv.1, Submodule.smul_mem _ _ hv.2⟩

/-- `X, Y` generate `B` as a quantum plane: the relation holds and the ordered monomials form a basis. -/
structure QD (q : K) (X Y : B) : Prop where
  rel : X * Y = q • (Y * X)
  ind : LinearIndependent K (mon X Y)
  span : Submodule.span K (Set.range (mon X Y)) = ⊤

/-! Leading terms for an additive injective weight into a linearly ordered cancellative monoid. -/
section lead
variable {Γ : Type} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] (w : ℕ × ℕ →+ Γ)

/-- Span of the monomials of weight below that of `m`. -/
abbrev low (X Y : B) (m : ℕ × ℕ) : Submodule K B := Submodule.span K (mon X Y '' {k | w k < w m})

/-- `a` has leading term `c y^j x^i`, `m = (i, j)`. -/
def Lead (X Y : B) (a : B) (m : ℕ × ℕ) (c : K) : Prop := c ≠ 0 ∧ a - c • mon X Y m ∈ low (K := K) w X Y m

variable {w}

omit [IsOrderedCancelAddMonoid Γ] in
lemma low_mono {m n : ℕ × ℕ} (h : w m ≤ w n) : low (K := K) w X Y m ≤ low (K := K) w X Y n :=
  Submodule.span_mono (Set.image_mono fun _ hk => lt_of_lt_of_le hk h)

lemma Lead.mem_low {a : B} {m n : ℕ × ℕ} {c : K} (h : Lead w X Y a m c) (hmn : w m < w n) : a ∈ low (K := K) w X Y n := by
  have h1 := low_mono (X := X) (Y := Y) hmn.le h.2
  have h2 : c • mon X Y m ∈ low (K := K) w X Y n := Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmn, rfl⟩)
  simpa using add_mem h1 h2

omit [IsOrderedCancelAddMonoid Γ] in
lemma mon_notMem (H : QD q X Y) (m : ℕ × ℕ) : mon X Y m ∉ low (K := K) w X Y m :=
  H.ind.notMem_span_image (by simp)

lemma Lead.unique (H : QD q X Y) (hw : Function.Injective w) {a : B} {m n : ℕ × ℕ} {c d : K} (h1 : Lead w X Y a m c) (h2 : Lead w X Y a n d) :
    m = n ∧ c = d := by
  have key : ∀ {m n : ℕ × ℕ} {c d : K}, Lead w X Y a m c → Lead w X Y a n d → ¬ w m < w n := by
    intro m n c d h1 h2 hlt
    have h3 := sub_mem (h1.mem_low hlt) h2.2
    rw [sub_sub_cancel] at h3
    exact mon_notMem H n ((Submodule.smul_mem_iff _ h2.1).1 h3)
  have hmn : m = n := hw (le_antisymm (not_lt.1 (key h2 h1)) (not_lt.1 (key h1 h2)))
  subst hmn
  refine ⟨rfl, ?_⟩
  have h3 := sub_mem h2.2 h1.2
  rw [sub_sub_sub_cancel_left, ← sub_smul] at h3
  by_contra hc
  exact mon_notMem H m ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hc)).1 h3)

lemma mul_low (H : QD q X Y) {a b : B} {m n : ℕ × ℕ} (ha : a = mon X Y m ∨ a ∈ low (K := K) w X Y m) (hb : b = mon X Y n ∨ b ∈ low (K := K) w X Y n)
    (h : ¬ (a = mon X Y m ∧ b = mon X Y n)) : a * b ∈ low (K := K) w X Y (m + n) := by
  have base : ∀ k l, w k + w l < w m + w n → mon X Y k * mon X Y l ∈ low (K := K) w X Y (m + n) := by
    intro k l hkl
    rw [mon_mul H.rel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + l, by simpa using hkl, rfl⟩)
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd ⟨rfl, rfl⟩ h
    · clear h
      induction hb using Submodule.span_induction with
      | mem v h => obtain ⟨l, hl, rfl⟩ := h; exact base _ _ (by simpa using hl)
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
      | smul c v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hv
  · clear h
    induction ha using Submodule.span_induction with
    | mem v h =>
      obtain ⟨k, hk, rfl⟩ := h
      have hk : w k < w m := hk
      rcases hb with rfl | hb
      · exact base _ _ (by simpa using hk)
      · induction hb using Submodule.span_induction with
        | mem v h => obtain ⟨l, hl, rfl⟩ := h; exact base _ _ (add_lt_add hk hl)
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
        | smul c v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hv
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | smul c v _ hv => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hv

lemma Lead.mul (H : QD q X Y) (hq : q ≠ 0) {a b : B} {m n : ℕ × ℕ} {c d : K} (h1 : Lead w X Y a m c) (h2 : Lead w X Y b n d) :
    Lead w X Y (a * b) (m + n) (c * d * q ^ (m.1 * n.2)) := by
  refine ⟨mul_ne_zero (mul_ne_zero h1.1 h2.1) (pow_ne_zero _ hq), ?_⟩
  have e : a * b - (c * d * q ^ (m.1 * n.2)) • mon X Y (m + n) =
      c • (mon X Y m * (b - d • mon X Y n)) + d • ((a - c • mon X Y m) * mon X Y n) +
        (a - c • mon X Y m) * (b - d • mon X Y n) := by
    rw [mul_smul, ← mon_mul H.rel]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [mul_comm d c]; abel
  rw [e]
  have ne : ∀ {m : ℕ × ℕ} {u : B}, u ∈ low (K := K) w X Y m → u ≠ mon X Y m := fun hu e => mon_notMem H _ (e ▸ hu)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (mul_low H (Or.inl rfl) (Or.inr h2.2) fun h => ne h2.2 h.2))
    (Submodule.smul_mem _ _ (mul_low H (Or.inr h1.2) (Or.inl rfl) fun h => ne h1.2 h.1)))
    (mul_low H (Or.inr h1.2) (Or.inr h2.2) fun h => ne h1.2 h.1)

lemma Lead.pow (H : QD q X Y) (hq : q ≠ 0) {a : B} {m : ℕ × ℕ} {c : K} (h : Lead w X Y a m c) (k : ℕ) :
    ∃ d : K, Lead w X Y (a ^ k) (k • m) d := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp [mon]⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    rw [pow_succ, succ_nsmul]
    exact ⟨_, hd.mul H hq h⟩

/-- A combination of elements with distinct leading exponents has one of them as leading exponent. -/
lemma lead_sum (hw : Function.Injective w) (f : (ℕ × ℕ) →₀ K) (hf : f ≠ 0) (g : ℕ × ℕ → B) (e : ℕ × ℕ → ℕ × ℕ)
    (he : Function.Injective e) (hg : ∀ k, ∃ c : K, Lead w X Y (g k) (e k) c) :
    ∃ (k : ℕ × ℕ) (c : K), Lead w X Y (f.sum fun k c => c • g k) (e k) c := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image f.support (fun k => w (e k)) (Finsupp.support_nonempty_iff.2 hf)
  obtain ⟨c, hc⟩ := hg k
  refine ⟨k, f k * c, mul_ne_zero (Finsupp.mem_support_iff.1 hk) hc.1, ?_⟩
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hk, mul_smul, add_sub_right_comm, ← smul_sub]
  refine add_mem (Submodule.smul_mem _ _ hc.2) (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_)
  obtain ⟨d, hd⟩ := hg l
  refine hd.mem_low (lt_of_le_of_ne (hmax l (Finset.mem_of_mem_erase hl)) fun h => ?_)
  exact Finset.ne_of_mem_erase hl (he (hw h))

lemma exists_rep (H : QD q X Y) (a : B) : ∃ f : (ℕ × ℕ) →₀ K, (f.sum fun k c => c • mon X Y k) = a := by
  have : a ∈ Submodule.span K (Set.range (mon X Y)) := H.span ▸ Submodule.mem_top
  exact Finsupp.mem_span_range_iff_exists_finsupp.1 this

/-- The leading exponents of the images of `x` and `y` are those of `x` and `y`. -/
lemma lead_aut (H : QD q X Y) (hw : Function.Injective w) (hq : q ≠ 0) (hr : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (φ : B ≃ₐ[K] B) :
    (∃ c : K, Lead w X Y (φ X) (1, 0) c) ∧ (∃ c : K, Lead w X Y (φ Y) (0, 1) c) := by
  have hmon : ∀ k, ∃ c : K, Lead w X Y (mon X Y k) (id k) c := fun k => ⟨1, one_ne_zero, by simp⟩
  have ex : ∀ a : B, a ≠ 0 → ∃ (k : ℕ × ℕ) (c : K), Lead w X Y a k c := by
    intro a ha
    obtain ⟨f, rfl⟩ := exists_rep H a
    exact lead_sum hw f (by rintro rfl; simp at ha) _ id Function.injective_id hmon
  have hX : X = mon X Y (1, 0) := by simp [mon]
  have hY : Y = mon X Y (0, 1) := by simp [mon]
  have hX0 : X ≠ 0 := by rw [hX]; exact H.ind.ne_zero _
  have hY0 : Y ≠ 0 := by rw [hY]; exact H.ind.ne_zero _
  obtain ⟨m, c, hm⟩ := ex (φ X) (by simpa using hX0)
  obtain ⟨n, d, hn⟩ := ex (φ Y) (by simpa using hY0)
  have hdet : m.1 * n.2 = 1 + n.1 * m.2 := by
    have h1 := hm.mul H hq hn
    have h2 := hn.mul H hq hm
    have h3 : φ X * φ Y = q • (φ Y * φ X) := by rw [← map_mul, H.rel, map_smul, map_mul]
    have h4 : Lead w X Y (φ X * φ Y) (n + m) (q * (d * c * q ^ (n.1 * m.2))) := by
      refine ⟨mul_ne_zero hq h2.1, ?_⟩
      rw [h3, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h2.2
    have h5 := (h1.unique H hw h4).2
    have h6 : q ^ (m.1 * n.2) = q ^ (1 + n.1 * m.2) := by
      apply mul_left_cancel₀ (mul_ne_zero hm.1 hn.1)
      rw [h5, pow_add]; ring
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hr _ (Nat.sub_pos_of_lt h)
      apply mul_left_cancel₀ (pow_ne_zero (m.1 * n.2) hq)
      rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, h6]
    · apply hr _ (Nat.sub_pos_of_lt h)
      apply mul_left_cancel₀ (pow_ne_zero (1 + n.1 * m.2) hq)
      rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, h6]
  let e : ℕ × ℕ → ℕ × ℕ := fun k => k.2 • n + k.1 • m
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    zify at h1 h2 hdet
    have ea : (a : ℤ) = a' := by linear_combination n.2 * h1 - n.1 * h2 - (a - a') * hdet
    have eb : (b : ℤ) = b' := by linear_combination m.1 * h2 - m.2 * h1 - (b - b') * hdet
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast ea, by exact_mod_cast eb⟩
  have himg : ∀ k, ∃ c : K, Lead w X Y (φ (mon X Y k)) (e k) c := by
    intro k
    obtain ⟨c1, h1⟩ := hn.pow H hq k.2
    obtain ⟨c2, h2⟩ := hm.pow H hq k.1
    rw [mon, map_mul, map_pow, map_pow]
    exact ⟨_, h1.mul H hq h2⟩
  have hsurj : ∀ k, ∃ l, e l = k := by
    intro k
    obtain ⟨f, hf⟩ := exists_rep H (φ.symm (mon X Y k))
    have hf0 : f ≠ 0 := by
      rintro rfl
      have : mon X Y k = 0 := by
        have := congrArg φ hf
        simpa using this.symm
      exact H.ind.ne_zero _ this
    obtain ⟨l, c, hl⟩ := lead_sum hw f hf0 (fun k => φ (mon X Y k)) e he himg
    have h2 : (f.sum fun k c => c • φ (mon X Y k)) = mon X Y k := by
      rw [← φ.apply_symm_apply (mon X Y k), ← hf, map_finsuppSum]
      simp only [map_smul]
    rw [h2] at hl
    obtain ⟨c', hc'⟩ := hmon k
    exact ⟨l, (hl.unique H hw hc').1⟩
  obtain ⟨⟨a, b⟩, h1⟩ := hsurj (1, 0)
  obtain ⟨⟨a', b'⟩, h2⟩ := hsurj (0, 1)
  obtain ⟨m1, m2⟩ := m
  obtain ⟨n1, n2⟩ := n
  simp only [e, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 hdet
  have ha : a = n2 := by
    have := h1.1; have := h1.2; zify at *; linear_combination n2 * h1.1 - n1 * h1.2 - a * hdet
  have hb' : b' = m1 := by
    zify at *; linear_combination m1 * h2.2 - m2 * h2.1 - b' * hdet
  have hm1 : 0 < m1 := by
    rcases Nat.eq_zero_or_pos m1 with h | h
    · rw [h, Nat.zero_mul] at hdet; omega
    · exact h
  have hn2 : 0 < n2 := by
    rcases Nat.eq_zero_or_pos n2 with h | h
    · rw [h, Nat.mul_zero] at hdet; omega
    · exact h
  have hm2 : m2 = 0 := by
    have h3 : a * m2 = 0 := by omega
    rcases Nat.mul_eq_zero.1 h3 with h | h
    · omega
    · exact h
  have hn1 : n1 = 0 := by
    have h3 : b' * n1 = 0 := by omega
    rcases Nat.mul_eq_zero.1 h3 with h | h
    · omega
    · exact h
  subst hm2 hn1
  rw [Nat.zero_mul, add_zero] at hdet
  obtain rfl : m1 = 1 := Nat.eq_one_of_mul_eq_one_right hdet
  obtain rfl : n2 = 1 := by omega
  exact ⟨⟨c, hm⟩, ⟨d, hn⟩⟩

end lead

/-- Weight with `x` dominant. -/
def w1 : ℕ × ℕ →+ ℕ ×ₗ ℕ := ⟨⟨fun m => toLex (m.1, m.2), rfl⟩, fun _ _ => rfl⟩
/-- Weight with `y` dominant. -/
def w2 : ℕ × ℕ →+ ℕ ×ₗ ℕ := ⟨⟨fun m => toLex (m.2, m.1), rfl⟩, fun _ _ => rfl⟩

lemma scale (H : QD q X Y) (hq : q ≠ 0) (hr : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (φ : B ≃ₐ[K] B) :
    ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ φ X = c • X ∧ φ Y = d • Y := by
  have i1 : Function.Injective w1 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h := toLex.injective h
    simpa using h
  have i2 : Function.Injective w2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h := toLex.injective h
    simp only [Prod.mk.injEq] at h ⊢
    exact h.symm
  have hX : mon X Y (1, 0) = X := by simp [mon]
  have hY : mon X Y (0, 1) = Y := by simp [mon]
  have h00 : mon X Y (0, 0) = 1 := by simp [mon]
  obtain ⟨c, hc, h1⟩ := (lead_aut H i2 hq hr φ).1
  obtain ⟨d, hd, h2⟩ := (lead_aut H i1 hq hr φ).2
  have e1 : {k | w2 k < w2 (1, 0)} = {(0, 0)} := by
    ext ⟨a, b⟩
    change toLex (b, a) < toLex (0, 1) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  have e2 : {k | w1 k < w1 (0, 1)} = {(0, 0)} := by
    ext ⟨a, b⟩
    change toLex (a, b) < toLex (0, 1) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [low, e1, Set.image_singleton, h00, Submodule.mem_span_singleton, hX] at h1
  rw [low, e2, Set.image_singleton, h00, Submodule.mem_span_singleton, hY] at h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have hs : φ X = c • X + s • 1 := by rw [hs]; abel
  have ht : φ Y = d • Y + t • 1 := by rw [ht]; abel
  have h3 : φ X * φ Y = q • (φ Y * φ X) := by rw [← map_mul, H.rel, map_smul, map_mul]
  have h4 : ((1 - q) * (c * t)) • X + ((1 - q) * (s * d)) • Y + ((1 - q) * (s * t)) • (1 : B) = 0 := by
    rw [hs, ht] at h3
    have h5 := sub_eq_zero.2 h3
    rw [← h5]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, H.rel, smul_add, smul_smul]
    module
  have hq1 : (1 - q) ≠ 0 := sub_ne_zero.2 fun h => hr 1 one_pos (by rw [pow_one, ← h])
  have h6 := linearIndependent_iff'.1 H.ind {(1, 0), (0, 1), (0, 0)}
    (fun k => if k = (1, 0) then (1 - q) * (c * t) else if k = (0, 1) then (1 - q) * (s * d) else (1 - q) * (s * t))
    (by simpa [hX, hY, h00, add_assoc] using h4)
  have h7 := h6 (1, 0) (by simp)
  have h8 := h6 (0, 1) (by simp)
  simp [hq1, hc, hd] at h7 h8
  refine ⟨c, d, hc, hd, ?_, ?_⟩
  · rw [hs, h8]; simp
  · rw [ht, h7]; simp

end abs


lemma rel : (x K q) * (y K q) = q • ((y K q) * (x K q)) := by
  have := RingQuot.mkAlgHom_rel K (Rel.comm (K := K) (q := q))
  rw [map_mul, map_smul, map_mul] at this
  exact this

lemma hom_ext {B : Type} [Ring B] [Algebra K B] {f g : QPlane K q →ₐ[K] B} (h1 : f (x K q) = g (x K q)) (h2 : f (y K q) = g (y K q)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact h1
  · exact h2

/-- The universal property. -/
lemma lift {B : Type} [Ring B] [Algebra K B] (a b : B) (h : a * b = q • (b * a)) :
    ∃ f : QPlane K q →ₐ[K] B, f (x K q) = a ∧ f (y K q) = b := by
  let f0 : FreeAlgebra K (Fin 2) →ₐ[K] B := FreeAlgebra.lift K ![a, b]
  have hr : ∀ ⦃u v⦄, Rel K q u v → f0 u = f0 v := by
    rintro _ _ ⟨⟩
    simp [f0, h]
  refine ⟨RingQuot.liftAlgHom K ⟨f0, hr⟩, ?_, ?_⟩
  · simp [x, f0]
  · simp [y, f0]

/-- The monomials are linearly independent: use the representation on `K[ℕ × ℕ]`. -/
lemma indep : LinearIndependent K (mon (x K q) (y K q)) := by
  let V := (ℕ × ℕ) →₀ K
  let a : Module.End K V := Finsupp.lsum K fun m => (q ^ m.2) • Finsupp.lsingle (m + (1, 0))
  let b : Module.End K V := Finsupp.lsum K fun m => Finsupp.lsingle (m + (0, 1))
  have ha : ∀ m, a (Finsupp.single m 1) = q ^ m.2 • Finsupp.single (m + (1, 0)) 1 := fun m => by
    rw [Finsupp.lsum_single, LinearMap.smul_apply]; rfl
  have hb : ∀ m, b (Finsupp.single m 1) = Finsupp.single (m + (0, 1)) 1 := fun m => by
    rw [Finsupp.lsum_single]; rfl
  have hab : a * b = q • (b * a) := by
    apply Finsupp.lhom_ext'
    intro m
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, LinearMap.smul_apply,
      hb, ha, map_smul, smul_smul, Prod.snd_add, pow_succ']
    rw [add_right_comm]
  obtain ⟨T, hx, hy⟩ := lift a b hab
  have hax : ∀ i, (a ^ i) (Finsupp.single (0, 0) 1) = Finsupp.single (i, 0) 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, ha]; simp
  have hby : ∀ i j, (b ^ j) (Finsupp.single (i, 0) 1) = Finsupp.single (i, j) 1 := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hb]; simp
  let ev : QPlane K q →ₗ[K] V := (LinearMap.applyₗ (Finsupp.single (0, 0) 1)).comp T.toLinearMap
  have hev : ∀ m, ev (mon (x K q) (y K q) m) = Finsupp.single m 1 := by
    rintro ⟨i, j⟩
    change T (mon (x K q) (y K q) (i, j)) _ = _
    rw [mon, map_mul, map_pow, map_pow, hx, hy, Module.End.mul_apply, hax, hby]
  apply LinearIndependent.of_comp ev
  have : ev ∘ mon (x K q) (y K q) = fun m => Finsupp.single m (1 : K) := funext hev
  rw [this]
  simpa [Finsupp.coe_basisSingleOne] using (Finsupp.basisSingleOne (R := K) (ι := ℕ × ℕ)).linearIndependent

lemma span_top : Submodule.span K (Set.range (mon (x K q) (y K q))) = ⊤ := by
  have hX := fun v hv => (span_closed (rel (K := K) (q := q)) v hv).1
  have hY := fun v hv => (span_closed (rel (K := K) (q := q)) v hv).2
  have h1 : (1 : QPlane K q) ∈ Submodule.span K (Set.range (mon (x K q) (y K q))) := Submodule.subset_span ⟨(0, 0), by simp [mon]⟩
  rw [eq_top_iff]
  rintro a -
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K q) a
  suffices ∀ v ∈ Submodule.span K (Set.range (mon (x K q) (y K q))),
      RingQuot.mkAlgHom K (Rel K q) w * v ∈ Submodule.span K (Set.range (mon (x K q) (y K q))) by
    simpa using this 1 h1
  clear h1
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv
    rw [AlgHom.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hv
  | grade1 i => fin_cases i; exacts [hX, hY]
  | mul a b ha hb => intro v hv; rw [map_mul, mul_assoc]; exact ha _ (hb _ hv)
  | add a b ha hb => intro v hv; rw [map_add, add_mul]; exact add_mem (ha _ hv) (hb _ hv)

lemma qd : QD q (x K q) (y K q) := ⟨rel, indep, span_top⟩

lemma exists_scale (c d : Kˣ) : ∃ φ : QPlane K q ≃ₐ[K] QPlane K q, φ (x K q) = (c : K) • (x K q) ∧ φ (y K q) = (d : K) • (y K q) := by
  have h : ∀ c d : K, (c • (x K q)) * (d • (y K q)) = q • ((d • (y K q)) * (c • (x K q))) := by
    intro c d
    simp only [smul_mul_assoc, mul_smul_comm, rel, smul_smul]
    congr 1; ring
  obtain ⟨f, f1, f2⟩ := lift _ _ (h c d)
  obtain ⟨g, g1, g2⟩ := lift _ _ (h (c⁻¹ : Kˣ) (d⁻¹ : Kˣ))
  refine ⟨AlgEquiv.ofAlgHom f g (hom_ext ?_ ?_) (hom_ext ?_ ?_), f1, f2⟩ <;>
    simp [f1, f2, g1, g2, smul_smul]

end QP

open OMA.S_arxiv_2302_11625_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625_c2.main := by
  intro K _ q hq hr
  have hX0 : x K q ≠ 0 := by
    have := (QP.indep (q := q)).ne_zero (1, 0); simpa [QP.mon] using this
  have hY0 : y K q ≠ 0 := by
    have := (QP.indep (q := q)).ne_zero (0, 1); simpa [QP.mon] using this
  have hA : ∀ φ : QPlane K q ≃ₐ[K] QPlane K q, ∃! c : Kˣ × Kˣ,
      φ (x K q) = (c.1 : K) • x K q ∧ φ (y K q) = (c.2 : K) • y K q := by
    intro φ
    obtain ⟨c, d, hc, hd, h1, h2⟩ := QP.scale QP.qd hq hr φ
    refine ⟨(Units.mk0 c hc, Units.mk0 d hd), ⟨h1, h2⟩, ?_⟩
    rintro ⟨c', d'⟩ ⟨h3, h4⟩
    rw [h1] at h3; rw [h2] at h4
    exact Prod.ext (Units.ext (smul_left_injective K hX0 h3.symm)) (Units.ext (smul_left_injective K hY0 h4.symm))
  have huniq : ∀ φ ψ : QPlane K q ≃ₐ[K] QPlane K q, φ (x K q) = ψ (x K q) → φ (y K q) = ψ (y K q) → φ = ψ := by
    intro φ ψ h1 h2
    have : (φ : QPlane K q →ₐ[K] QPlane K q) = ψ := QP.hom_ext h1 h2
    exact AlgEquiv.ext fun a => DFunLike.congr_fun this a
  have hB : ∀ c : Kˣ × Kˣ, ∃! φ : QPlane K q ≃ₐ[K] QPlane K q,
      φ (x K q) = (c.1 : K) • x K q ∧ φ (y K q) = (c.2 : K) • y K q := by
    rintro ⟨c, d⟩
    obtain ⟨φ, h1, h2⟩ := QP.exists_scale (q := q) c d
    exact ⟨φ, ⟨h1, h2⟩, fun ψ h => huniq _ _ (h.1.trans h1.symm) (h.2.trans h2.symm)⟩
  refine ⟨hA, hB, ?_⟩
  choose F hF hF' using fun c => (hB c)
  refine ⟨(MulEquiv.ofBijective (MonoidHom.mk' F ?_) ⟨?_, ?_⟩).symm⟩
  · intro a b
    refine huniq _ _ ?_ ?_
    · rw [(hF _).1, AlgEquiv.mul_apply, (hF b).1, map_smul, (hF a).1, smul_smul]; simp [mul_comm]
    · rw [(hF _).2, AlgEquiv.mul_apply, (hF b).2, map_smul, (hF a).2, smul_smul]; simp [mul_comm]
  · intro a b h
    have h : F a = F b := h
    exact (hA (F a)).unique (hF a) (h ▸ hF b)
  · intro φ
    obtain ⟨c, hc, -⟩ := hA φ
    exact ⟨c, (hF' c φ hc).symm⟩
