import OMAReductions.R_arxiv_2307_00440_c2_R1
import Mathlib

-- Source: Theorem 1 of arXiv:2307.00440 (v2), "Which dissections of a polygon into triangles
-- and quadrilaterals give unitary friezes".

namespace OMA.Arxiv230700440H1

open OMA.S_arxiv_2307_00440_c2
open scoped Classical

private def normE (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

private lemma normE_symm (x y : ℕ) : normE x y = normE y x := by
  simp [normE, min_comm, max_comm]

private lemma normE_of_lt {x y : ℕ} (h : x < y) : normE x y = (x, y) := by
  simp [normE, min_eq_left h.le, max_eq_right h.le]

private lemma isUnit_one_add_sqrtd : IsUnit ((1 : ℤ√2) + Zsqrtd.sqrtd) :=
  ⟨⟨1 + Zsqrtd.sqrtd, -1 + Zsqrtd.sqrtd, by ext <;> simp [Zsqrtd.sqrtd],
    by ext <;> simp [Zsqrtd.sqrtd]⟩, rfl⟩

/-! ### Splitting a dissection along a diagonal `(a, b) ∈ D` -/

private def phi1 (a x : ℕ) : ℕ := a + x
private def phi2 (a b x : ℕ) : ℕ := if x ≤ a then x else x + (b - a - 1)
private def psi1 (a x : ℕ) : ℕ := x - a
private def psi2 (a b x : ℕ) : ℕ := if x ≤ a then x else x - (b - a - 1)

private lemma phi1_strictMono (a : ℕ) : StrictMono (phi1 a) := fun _ _ h => by dsimp [phi1]; omega
private lemma phi2_strictMono (a b : ℕ) : StrictMono (phi2 a b) := fun _ _ h => by
  dsimp [phi2]; split_ifs <;> omega

private def subD1 (a b : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (D.filter fun e => a ≤ e.1 ∧ e.2 ≤ b ∧ e ≠ (a, b)).image fun e => (psi1 a e.1, psi1 a e.2)

private def subD2 (a b : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (D.filter fun e => (e.2 ≤ a ∨ b ≤ e.1 ∨ (e.1 ≤ a ∧ b ≤ e.2)) ∧ e ≠ (a, b)).image
    fun e => (psi2 a b e.1, psi2 a b e.2)

private lemma diag_side {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {e : ℕ × ℕ} (he : e ∈ D) :
    e = (a, b) ∨ (a ≤ e.1 ∧ e.2 ≤ b) ∨ (e.2 ≤ a ∨ b ≤ e.1 ∨ (e.1 ≤ a ∧ b ≤ e.2)) := by
  have hd1 := hD.1 (a, b) hab
  have hd2 := hD.1 e he
  have hnc1 := hD.2 (a, b) hab e he
  have hnc2 := hD.2 e he (a, b) hab
  by_cases h : e = (a, b)
  · exact Or.inl h
  · right
    rcases e with ⟨x, y⟩
    dsimp [IsDiagonal] at hd1 hd2 hnc1 hnc2
    omega

private lemma mem_subD1 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {e : ℕ × ℕ} :
    e ∈ subD1 a b D ↔ e.2 < b - a + 1 ∧ (phi1 a e.1, phi1 a e.2) ∈ D ∧ e ≠ (0, b - a) := by
  have hd := hD.1 (a, b) hab
  dsimp [IsDiagonal] at hd
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.mem_image.1 he
    obtain ⟨hxD, h1, h2, hne⟩ := Finset.mem_filter.1 hmem
    have hx := hD.1 (x, y) hxD
    dsimp [IsDiagonal] at hx
    rcases Prod.mk.inj heq with ⟨he1, he2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← he2]; dsimp [psi1]; omega
    · have : (phi1 a e.1, phi1 a e.2) = (x, y) := by
        rw [← he1, ← he2]; dsimp [phi1, psi1]; ext <;> omega
      rwa [this]
    · intro h0; rcases Prod.mk.inj h0 with ⟨h01, h02⟩; apply hne
      rw [h01] at he1; rw [h02] at he2; dsimp [psi1] at he1 he2; ext <;> omega
  · rintro ⟨hbnd, hm, hne⟩
    have hx := hD.1 _ hm
    dsimp [IsDiagonal] at hx
    refine Finset.mem_image.2 ⟨(phi1 a e.1, phi1 a e.2), Finset.mem_filter.2 ⟨hm, ?_, ?_, ?_⟩, ?_⟩
    · dsimp [phi1]; omega
    · dsimp [phi1]; omega
    · intro h0; rcases Prod.mk.inj h0 with ⟨h01, h02⟩; apply hne; dsimp [phi1] at h01 h02; ext <;> omega
    · dsimp [phi1, psi1]; ext <;> omega

private lemma mem_subD2 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {e : ℕ × ℕ} :
    e ∈ subD2 a b D ↔
      e.1 < N + 1 - (b - a) ∧ e.2 < N + 1 - (b - a) ∧
      (phi2 a b e.1, phi2 a b e.2) ∈ D ∧ e ≠ (a, a + 1) := by
  have hd := hD.1 (a, b) hab
  dsimp [IsDiagonal] at hd
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.mem_image.1 he
    obtain ⟨hxD, hside, hne⟩ := Finset.mem_filter.1 hmem
    have hx := hD.1 (x, y) hxD
    dsimp [IsDiagonal] at hx
    rcases Prod.mk.inj heq with ⟨he1, he2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← he1]; dsimp [psi2]; rcases hside with h | h | ⟨h1, h2⟩ <;> split_ifs <;> omega
    · rw [← he2]; dsimp [psi2]; rcases hside with h | h | ⟨h1, h2⟩ <;> split_ifs <;> omega
    · have : (phi2 a b e.1, phi2 a b e.2) = (x, y) := by
        rw [← he1, ← he2]; dsimp [phi2, psi2]; ext <;> rcases hside with h | h | ⟨h1, h2⟩ <;> split_ifs <;> omega
      rwa [this]
    · intro h0; rcases Prod.mk.inj h0 with ⟨h01, h02⟩
      apply hne; rw [h01] at he1; rw [h02] at he2
      dsimp [psi2] at he1 he2; ext <;> rcases hside with h | h | ⟨h1, h2⟩ <;> split_ifs at he1 he2 <;> omega
  · rintro ⟨h1, h2, hm, hne⟩
    have hx := hD.1 _ hm
    dsimp [IsDiagonal] at hx
    refine Finset.mem_image.2 ⟨(phi2 a b e.1, phi2 a b e.2), Finset.mem_filter.2 ⟨hm, ?_, ?_⟩, ?_⟩
    · dsimp [phi2]; split_ifs <;> omega
    · intro h0; rcases Prod.mk.inj h0 with ⟨h01, h02⟩
      apply hne; dsimp [phi2] at h01 h02; ext <;> split_ifs at h01 h02 <;> omega
    · dsimp [phi2, psi2]; ext <;> split_ifs <;> omega

private lemma joined_subD1 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {i j : ℕ} :
    Joined (b - a + 1) (subD1 a b D) i j ↔
      i < b - a + 1 ∧ j < b - a + 1 ∧ Joined N D (phi1 a i) (phi1 a j) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  constructor
  · rintro ⟨hij, hj, hor⟩
    refine ⟨by omega, hj, by dsimp [phi1]; omega, by dsimp [phi1]; omega, ?_⟩
    rcases hor with rfl | ⟨rfl, hj'⟩ | hm
    · left; dsimp [phi1]; omega
    · right; right
      have : (phi1 a 0, phi1 a j) = (a, b) := by dsimp [phi1]; ext <;> omega
      rwa [this]
    · right; right; exact ((mem_subD1 hD hab).1 hm).2.1
  · rintro ⟨hi, hj, hij, _, hor⟩
    refine ⟨by dsimp [phi1] at hij; omega, hj, ?_⟩
    rcases hor with he | ⟨h0, hN⟩ | hm
    · left; dsimp [phi1] at he; omega
    · dsimp [phi1] at h0 hN; omega
    · by_cases hEq : (phi1 a i, phi1 a j) = (a, b)
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩; dsimp [phi1] at h1 h2; right; left; omega
      · right; right; exact (mem_subD1 hD hab).2 ⟨hj, hm, by
          intro h0; rcases Prod.mk.inj h0 with ⟨h1, h2⟩; apply hEq; dsimp [phi1]; ext <;> omega⟩

private lemma joined_subD2 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {i j : ℕ} :
    Joined (N + 1 - (b - a)) (subD2 a b D) i j ↔
      i < N + 1 - (b - a) ∧ j < N + 1 - (b - a) ∧ Joined N D (phi2 a b i) (phi2 a b j) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  constructor
  · rintro ⟨hij, hj, hor⟩
    refine ⟨by omega, hj, ?_, ?_, ?_⟩
    · exact phi2_strictMono a b hij
    · dsimp [phi2]; split_ifs <;> omega
    · rcases hor with rfl | ⟨rfl, hj'⟩ | hm
      · by_cases hi : i = a
        · subst i; right; right
          have : (phi2 a b a, phi2 a b (a + 1)) = (a, b) := by
            dsimp [phi2]; ext <;> split_ifs <;> omega
          rwa [this]
        · left; dsimp [phi2]; split_ifs <;> omega
      · right; left; dsimp [phi2]; split_ifs <;> omega
      · right; right; exact ((mem_subD2 hD hab).1 hm).2.2.1
  · rintro ⟨hi, hj, hij, _, hor⟩
    have hlt : i < j := (phi2_strictMono a b).lt_iff_lt.1 hij
    refine ⟨hlt, hj, ?_⟩
    rcases hor with he | ⟨h0, hN⟩ | hm
    · left; dsimp [phi2] at he; split_ifs at he <;> omega
    · right; left; dsimp [phi2] at h0 hN; split_ifs at h0 hN <;> omega
    · by_cases hEq : (phi2 a b i, phi2 a b j) = (a, b)
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        dsimp [phi2] at h1 h2; left; split_ifs at h1 h2 <;> omega
      · right; right; exact (mem_subD2 hD hab).2 ⟨hi, hj, hm, by
          intro h0; rcases Prod.mk.inj h0 with ⟨h1, h2⟩
          apply hEq; dsimp [phi2]; ext <;> split_ifs <;> omega⟩

private lemma piece_side {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {S : Finset ℕ} (hS : S ∈ triangles N D ∪ quads N D) :
    (∀ x ∈ S, a ≤ x ∧ x ≤ b) ∨ (∀ x ∈ S, x ≤ a ∨ b ≤ x) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  have hjoin_no : ∀ u v, Joined N D u v →
      (a < u ∧ u < b → a ≤ v ∧ v ≤ b) ∧ (a < v ∧ v < b → a ≤ u ∧ u ≤ b) := by
    intro u v hj
    have hlt := hj.1; have hltN := hj.2.1
    rcases hj.2.2 with rfl | ⟨rfl, hN'⟩ | hm
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
    · rcases diag_side hD hab hm with heq | h1 | h2
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
  rcases Finset.mem_union.1 hS with ht | hq
  · obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 ht
    have ⟨h1a, h1b⟩ := hjoin_no p q hpq
    have ⟨h2a, h2b⟩ := hjoin_no q r hqr
    have ⟨h3a, h3b⟩ := hjoin_no p r hpr
    by_cases hp : a < p ∧ p < b
    · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hp.1.le, hp.2.le⟩
      · exact h1a hp
      · exact h3a hp
    · by_cases hq' : a < q ∧ q < b
      · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1b hq'
        · exact ⟨hq'.1.le, hq'.2.le⟩
        · exact h2a hq'
      · by_cases hr : a < r ∧ r < b
        · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h3b hr
          · exact h2b hr
          · exact ⟨hr.1.le, hr.2.le⟩
        · right; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> omega
  · obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, hpr, hqs⟩ := Finset.mem_filter.1 hq
    have ⟨h1a, h1b⟩ := hjoin_no p q hpq
    have ⟨h2a, h2b⟩ := hjoin_no q r hqr
    have ⟨h3a, h3b⟩ := hjoin_no r s hrs
    have ⟨h4a, h4b⟩ := hjoin_no p s hps
    have hlt1 := hpq.1; have hlt2 := hqr.1; have hlt3 := hrs.1
    have hne_pr : ¬ (p = a ∧ r = b) := fun ⟨h1, h2⟩ => hpr (by rwa [h1, h2])
    have hne_qs : ¬ (q = a ∧ s = b) := fun ⟨h1, h2⟩ => hqs (by rwa [h1, h2])
    by_cases hp : a < p ∧ p < b
    · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hp.1.le, hp.2.le⟩
      · exact h1a hp
      · by_cases hq' : a < q ∧ q < b
        · exact h2a hq'
        · have hqa := h1a hp; have hsa := h4a hp; omega
      · exact h4a hp
    · by_cases hq' : a < q ∧ q < b
      · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1b hq'
        · exact ⟨hq'.1.le, hq'.2.le⟩
        · exact h2a hq'
        · by_cases hr : a < r ∧ r < b
          · exact h3a hr
          · have hp' := h1b hq'; have hr' := h2a hq'; exfalso; exact hne_pr ⟨by omega, by omega⟩
      · by_cases hr : a < r ∧ r < b
        · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have hs' := h3a hr; have hqb := h2b hr; exfalso; exact hne_qs ⟨by omega, by omega⟩
          · exact h2b hr
          · exact ⟨hr.1.le, hr.2.le⟩
          · exact h3a hr
        · by_cases hs : a < s ∧ s < b
          · left; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact h4b hs
            · have hp' := h4b hs; have hr' := h3b hs; omega
            · exact h3b hs
            · exact ⟨hs.1.le, hs.2.le⟩
          · right; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega

private lemma subD_isNoncrossing {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) :
    IsNoncrossing (b - a + 1) (subD1 a b D) ∧ IsNoncrossing (N + 1 - (b - a)) (subD2 a b D) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  constructor
  · constructor
    · intro e he
      obtain ⟨_, hm, hne⟩ := (mem_subD1 hD hab).1 he
      have hx := hD.1 _ hm; dsimp [IsDiagonal] at hx ⊢
      obtain ⟨⟨x, y⟩, hfm, heq⟩ := Finset.mem_image.1 he
      obtain ⟨_, h1, h2, hne'⟩ := Finset.mem_filter.1 hfm
      rcases Prod.mk.inj heq with ⟨he1, he2⟩
      have hx' := hD.1 (x, y) (Finset.mem_filter.1 hfm).1; dsimp [IsDiagonal] at hx'
      rw [← he1, ← he2]; dsimp [psi1]
      exact ⟨by omega, by omega, fun ⟨h01, h02⟩ => hne' (by ext <;> omega)⟩
    · intro e he e' he' hcr
      have h1 := ((mem_subD1 hD hab).1 he).2.1
      have h2 := ((mem_subD1 hD hab).1 he').2.1
      exact hD.2 _ h1 _ h2 (by dsimp [phi1]; omega)
  · constructor
    · intro e he
      obtain ⟨h1, h2, hm, hne⟩ := (mem_subD2 hD hab).1 he
      have hx := hD.1 _ hm; dsimp [IsDiagonal] at hx ⊢
      have hlt : e.1 < e.2 := (phi2_strictMono a b).lt_iff_lt.1 (by omega)
      refine ⟨?_, h2, fun ⟨h01, h02⟩ => ?_⟩
      · have hne1 : ¬ (e.1 = a ∧ e.2 = a + 1) := fun ⟨x, y⟩ => hne (by ext <;> assumption)
        by_contra hbad
        have heq : e.2 = e.1 + 1 := by omega
        rw [heq] at hx hne1
        dsimp [phi2] at hx; split_ifs at hx <;> omega
      · have he1 : phi2 a b e.1 = 0 := by dsimp [phi2]; split_ifs <;> omega
        have he2 : phi2 a b e.2 + 1 = N := by dsimp [phi2]; split_ifs <;> omega
        exact hx.2.2 ⟨he1, he2⟩
    · intro e he e' he' hcr
      have h1 := ((mem_subD2 hD hab).1 he).2.2.1
      have h2 := ((mem_subD2 hD hab).1 he').2.2.1
      have hm := phi2_strictMono a b
      exact hD.2 _ h1 _ h2 ⟨hm hcr.1, hm hcr.2.1, hm hcr.2.2⟩

private lemma split_triangles {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) :
    triangles N D =
      (triangles (b - a + 1) (subD1 a b D)).image (Finset.image (phi1 a)) ∪
      (triangles (N + 1 - (b - a)) (subD2 a b D)).image (Finset.image (phi2 a b)) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  ext S; constructor
  · intro hS
    have hside := piece_side hD hab (Finset.mem_union_left _ hS)
    obtain ⟨hpow, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
    have hmem_range : ∀ x ∈ ({p, q, r} : Finset ℕ), x < N := fun x hx =>
      Finset.mem_range.1 (Finset.mem_powerset.1 hpow hx)
    rcases hside with hI | hO
    · have hp := hI p (by simp); have hq := hI q (by simp); have hr := hI r (by simp)
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨{psi1 a p, psi1 a q, psi1 a r}, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, psi1 a p, psi1 a q, psi1 a r, rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> (dsimp [psi1]; omega)
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hp.1, Nat.add_sub_of_le hq.1] using hpq⟩
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hq.1, Nat.add_sub_of_le hr.1] using hqr⟩
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hp.1, Nat.add_sub_of_le hr.1] using hpr⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨y, rfl | rfl | rfl, rfl⟩
          · left; dsimp [phi1, psi1]; omega
          · right; left; dsimp [phi1, psi1]; omega
          · right; right; dsimp [phi1, psi1]; omega
        · rintro (hx | hx | hx) <;> subst x
          · exact ⟨psi1 a p, Or.inl rfl, by dsimp [phi1, psi1]; omega⟩
          · exact ⟨psi1 a q, Or.inr (Or.inl rfl), by dsimp [phi1, psi1]; omega⟩
          · exact ⟨psi1 a r, Or.inr (Or.inr rfl), by dsimp [phi1, psi1]; omega⟩
    · have hp := hO p (by simp); have hq := hO q (by simp); have hr := hO r (by simp)
      have hfp : phi2 a b (psi2 a b p) = p := by dsimp [phi2, psi2]; rcases hp with h | h <;> split_ifs <;> omega
      have hfq : phi2 a b (psi2 a b q) = q := by dsimp [phi2, psi2]; rcases hq with h | h <;> split_ifs <;> omega
      have hfr : phi2 a b (psi2 a b r) = r := by dsimp [phi2, psi2]; rcases hr with h | h <;> split_ifs <;> omega
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨{psi2 a b p, psi2 a b q, psi2 a b r}, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, psi2 a b p, psi2 a b q, psi2 a b r, rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          rcases hx with rfl | rfl | rfl
          · have := hmem_range p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega
          · have := hmem_range q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega
          · have := hmem_range r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega
        · exact (joined_subD2 hD hab).2 ⟨by
              have := hmem_range p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega,
            by have := hmem_range q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega,
            by rwa [hfp, hfq]⟩
        · exact (joined_subD2 hD hab).2 ⟨by
              have := hmem_range q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega,
            by have := hmem_range r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega,
            by rwa [hfq, hfr]⟩
        · exact (joined_subD2 hD hab).2 ⟨by
              have := hmem_range p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega,
            by have := hmem_range r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega,
            by rwa [hfp, hfr]⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨y, rfl | rfl | rfl, rfl⟩
          · left; exact hfp
          · right; left; exact hfq
          · right; right; exact hfr
        · rintro (hx | hx | hx) <;> subst x
          · exact ⟨psi2 a b p, Or.inl rfl, hfp⟩
          · exact ⟨psi2 a b q, Or.inr (Or.inl rfl), hfq⟩
          · exact ⟨psi2 a b r, Or.inr (Or.inr rfl), hfr⟩
  · intro hS
    rcases Finset.mem_union.1 hS with h1 | h2
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hT
      have h1' := (joined_subD1 hD hab).1 hpq
      have h2' := (joined_subD1 hD hab).1 hqr
      have h3' := (joined_subD1 hD hab).1 hpr
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, phi1 a p, phi1 a q, phi1 a r, ?_, h1'.2.2, h2'.2.2, h3'.2.2⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_range]; dsimp [phi1]; rcases hy with rfl | rfl | rfl <;> omega
      · ext x; simp
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hT
      have h1' := (joined_subD2 hD hab).1 hpq
      have h2' := (joined_subD2 hD hab).1 hqr
      have h3' := (joined_subD2 hD hab).1 hpr
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, phi2 a b p, phi2 a b q, phi2 a b r, ?_, h1'.2.2, h2'.2.2, h3'.2.2⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_range]; dsimp [phi2]; rcases hy with rfl | rfl | rfl <;> split_ifs <;> omega
      · ext x; simp

private lemma split_quads {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) :
    quads N D =
      (quads (b - a + 1) (subD1 a b D)).image (Finset.image (phi1 a)) ∪
      (quads (N + 1 - (b - a)) (subD2 a b D)).image (Finset.image (phi2 a b)) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  ext S; constructor
  · intro hS
    have hside := piece_side hD hab (Finset.mem_union_right _ hS)
    obtain ⟨hpow, p, q, r, s, rfl, hpq, hqr, hrs, hps, hpr, hqs⟩ := Finset.mem_filter.1 hS
    have hmr : ∀ x ∈ ({p, q, r, s} : Finset ℕ), x < N := fun x hx =>
      Finset.mem_range.1 (Finset.mem_powerset.1 hpow hx)
    rcases hside with hI | hO
    · have hp := hI p (by simp); have hq := hI q (by simp)
      have hr := hI r (by simp); have hs := hI s (by simp)
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨{psi1 a p, psi1 a q, psi1 a r, psi1 a s}, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, psi1 a p, psi1 a q, psi1 a r, psi1 a s, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl | rfl <;> (dsimp [psi1]; omega)
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hp.1, Nat.add_sub_of_le hq.1] using hpq⟩
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hq.1, Nat.add_sub_of_le hr.1] using hqr⟩
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hr.1, Nat.add_sub_of_le hs.1] using hrs⟩
        · exact (joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
            simpa [phi1, psi1, Nat.add_sub_of_le hp.1, Nat.add_sub_of_le hs.1] using hps⟩
        · intro hm; have := ((mem_subD1 hD hab).1 hm).2.1
          apply hpr; simpa [phi1, psi1, Nat.add_sub_of_le hp.1, Nat.add_sub_of_le hr.1] using this
        · intro hm; have := ((mem_subD1 hD hab).1 hm).2.1
          apply hqs; simpa [phi1, psi1, Nat.add_sub_of_le hq.1, Nat.add_sub_of_le hs.1] using this
      · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
          · left; dsimp [phi1, psi1]; omega
          · right; left; dsimp [phi1, psi1]; omega
          · right; right; left; dsimp [phi1, psi1]; omega
          · right; right; right; dsimp [phi1, psi1]; omega
        · rintro (hx | hx | hx | hx) <;> subst x
          · exact ⟨psi1 a p, Or.inl rfl, by dsimp [phi1, psi1]; omega⟩
          · exact ⟨psi1 a q, Or.inr (Or.inl rfl), by dsimp [phi1, psi1]; omega⟩
          · exact ⟨psi1 a r, Or.inr (Or.inr (Or.inl rfl)), by dsimp [phi1, psi1]; omega⟩
          · exact ⟨psi1 a s, Or.inr (Or.inr (Or.inr rfl)), by dsimp [phi1, psi1]; omega⟩
    · have hp := hO p (by simp); have hq := hO q (by simp)
      have hr := hO r (by simp); have hs := hO s (by simp)
      have hfp : phi2 a b (psi2 a b p) = p := by dsimp [phi2, psi2]; rcases hp with h | h <;> split_ifs <;> omega
      have hfq : phi2 a b (psi2 a b q) = q := by dsimp [phi2, psi2]; rcases hq with h | h <;> split_ifs <;> omega
      have hfr : phi2 a b (psi2 a b r) = r := by dsimp [phi2, psi2]; rcases hr with h | h <;> split_ifs <;> omega
      have hfs : phi2 a b (psi2 a b s) = s := by dsimp [phi2, psi2]; rcases hs with h | h <;> split_ifs <;> omega
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨{psi2 a b p, psi2 a b q, psi2 a b r, psi2 a b s}, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, psi2 a b p, psi2 a b q, psi2 a b r, psi2 a b s, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          rcases hx with rfl | rfl | rfl | rfl
          · have := hmr p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega
          · have := hmr q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega
          · have := hmr r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega
          · have := hmr s (by simp); dsimp [psi2]; rcases hs with h | h <;> split_ifs <;> omega
        · exact (joined_subD2 hD hab).2 ⟨by have := hmr p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega,
            by have := hmr q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega, by rwa [hfp, hfq]⟩
        · exact (joined_subD2 hD hab).2 ⟨by have := hmr q (by simp); dsimp [psi2]; rcases hq with h | h <;> split_ifs <;> omega,
            by have := hmr r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega, by rwa [hfq, hfr]⟩
        · exact (joined_subD2 hD hab).2 ⟨by have := hmr r (by simp); dsimp [psi2]; rcases hr with h | h <;> split_ifs <;> omega,
            by have := hmr s (by simp); dsimp [psi2]; rcases hs with h | h <;> split_ifs <;> omega, by rwa [hfr, hfs]⟩
        · exact (joined_subD2 hD hab).2 ⟨by have := hmr p (by simp); dsimp [psi2]; rcases hp with h | h <;> split_ifs <;> omega,
            by have := hmr s (by simp); dsimp [psi2]; rcases hs with h | h <;> split_ifs <;> omega, by rwa [hfp, hfs]⟩
        · intro hm; have := ((mem_subD2 hD hab).1 hm).2.2.1; rw [hfp, hfr] at this; exact hpr this
        · intro hm; have := ((mem_subD2 hD hab).1 hm).2.2.1; rw [hfq, hfs] at this; exact hqs this
      · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
          · left; exact hfp
          · right; left; exact hfq
          · right; right; left; exact hfr
          · right; right; right; exact hfs
        · rintro (hx | hx | hx | hx) <;> subst x
          · exact ⟨psi2 a b p, Or.inl rfl, hfp⟩
          · exact ⟨psi2 a b q, Or.inr (Or.inl rfl), hfq⟩
          · exact ⟨psi2 a b r, Or.inr (Or.inr (Or.inl rfl)), hfr⟩
          · exact ⟨psi2 a b s, Or.inr (Or.inr (Or.inr rfl)), hfs⟩
  · intro hS
    rcases Finset.mem_union.1 hS with h1 | h2
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, hpr, hqs⟩ := Finset.mem_filter.1 hQ
      have h1' := (joined_subD1 hD hab).1 hpq; have h2' := (joined_subD1 hD hab).1 hqr
      have h3' := (joined_subD1 hD hab).1 hrs; have h4' := (joined_subD1 hD hab).1 hps
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, phi1 a p, phi1 a q, phi1 a r, phi1 a s, by ext; simp,
          h1'.2.2, h2'.2.2, h3'.2.2, h4'.2.2, ?_, ?_⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_range]; dsimp [phi1]; rcases hy with rfl | rfl | rfl | rfl <;> omega
      · intro hm; apply hpr; refine (mem_subD1 hD hab).2 ⟨h2'.2.1, hm, ?_⟩
        intro h0; rcases Prod.mk.inj h0 with ⟨hp0, hr0⟩
        have := h1'.2.2.1; have := h2'.2.2.1; have := h3'.2.2.1; dsimp [phi1] at *; omega
      · intro hm; apply hqs; refine (mem_subD1 hD hab).2 ⟨h3'.2.1, hm, ?_⟩
        intro h0; rcases Prod.mk.inj h0 with ⟨hq0, hs0⟩
        have := h1'.2.2.1; have := h2'.2.2.1; have := h3'.2.2.1; dsimp [phi1] at *; omega
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, hpr, hqs⟩ := Finset.mem_filter.1 hQ
      have h1' := (joined_subD2 hD hab).1 hpq; have h2' := (joined_subD2 hD hab).1 hqr
      have h3' := (joined_subD2 hD hab).1 hrs; have h4' := (joined_subD2 hD hab).1 hps
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, phi2 a b p, phi2 a b q, phi2 a b r, phi2 a b s, by ext; simp,
          h1'.2.2, h2'.2.2, h3'.2.2, h4'.2.2, ?_, ?_⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_range]; dsimp [phi2]; rcases hy with rfl | rfl | rfl | rfl <;> split_ifs <;> omega
      · intro hm; apply hpr; refine (mem_subD2 hD hab).2 ⟨h1'.1, h2'.2.1, hm, ?_⟩
        intro h0; rcases Prod.mk.inj h0 with ⟨hp0, hr0⟩
        have := h1'.2.2.1; have := h2'.2.2.1; have := h3'.2.2.1
        have := (phi2_strictMono a b).lt_iff_lt.1 h1'.2.2.1
        have := (phi2_strictMono a b).lt_iff_lt.1 h2'.2.2.1; omega
      · intro hm; apply hqs; refine (mem_subD2 hD hab).2 ⟨h1'.2.1, h3'.2.1, hm, ?_⟩
        intro h0; rcases Prod.mk.inj h0 with ⟨hq0, hs0⟩
        have := (phi2_strictMono a b).lt_iff_lt.1 h2'.2.2.1
        have := (phi2_strictMono a b).lt_iff_lt.1 h3'.2.2.1; omega

private lemma split_pieces_disjoint {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) :
    Disjoint
      ((triangles (b - a + 1) (subD1 a b D) ∪ quads (b - a + 1) (subD1 a b D)).image (Finset.image (phi1 a)))
      ((triangles (N + 1 - (b - a)) (subD2 a b D) ∪ quads (N + 1 - (b - a)) (subD2 a b D)).image (Finset.image (phi2 a b))) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  rw [Finset.disjoint_left]
  intro S h1 h2
  obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨S2, hS2, heq⟩ := Finset.mem_image.1 h2
  have hcard3 : 3 ≤ S1.card := by
    rcases Finset.mem_union.1 hS1 with ht | hq
    · obtain ⟨_, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 ht
      have h1' := hpq.1; have h2' := hqr.1
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    · obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, _, _, _⟩ := Finset.mem_filter.1 hq
      have h1' := hpq.1; have h2' := hqr.1; have h3' := hrs.1
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]; omega
  have hsub : S1.image (phi1 a) ⊆ {a, b} := by
    intro x hx
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.1 hx
    have hmem2 : phi1 a y1 ∈ S2.image (phi2 a b) := by rwa [heq]
    obtain ⟨y2, hy2, hyeq⟩ := Finset.mem_image.1 hmem2
    have h1_lt : y1 < b - a + 1 := by
      rcases Finset.mem_union.1 hS1 with ht | hq
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1 hy1)
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hq).1 hy1)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    dsimp [phi1, phi2] at hyeq ⊢; split_ifs at hyeq <;> omega
  have hc2 : (S1.image (phi1 a)).card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
  rw [Finset.card_image_of_injective _ (phi1_strictMono a).injective] at hc2
  omega

private lemma card_D_split {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) :
    D.card = (subD1 a b D).card + (subD2 a b D).card + 1 := by
  let D1 := D.filter fun e => a ≤ e.1 ∧ e.2 ≤ b ∧ e ≠ (a, b)
  let D2 := D.filter fun e => (e.2 ≤ a ∨ b ≤ e.1 ∨ (e.1 ≤ a ∧ b ≤ e.2)) ∧ e ≠ (a, b)
  have hdisj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨heD, ha1, hb2, hne⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, hside, _⟩ := Finset.mem_filter.1 h2
    have hd := hD.1 e heD; dsimp [IsDiagonal] at hd
    apply hne; ext <;> omega
  have hnot1 : (a, b) ∉ D1 := by simp [D1]
  have hnot2 : (a, b) ∉ D2 := by simp [D2]
  have heq : D = insert (a, b) (D1 ∪ D2) := by
    ext e; constructor
    · intro he
      rcases diag_side hD hab he with rfl | h1 | h2
      · simp
      · by_cases h : e = (a, b)
        · simp [h]
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h1.1, h1.2, h⟩))
      · by_cases h : e = (a, b)
        · simp [h]
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2, h⟩))
    · intro he; rcases Finset.mem_insert.1 he with rfl | hu
      · exact hab
      · rcases Finset.mem_union.1 hu with h1 | h2
        · exact (Finset.mem_filter.1 h1).1
        · exact (Finset.mem_filter.1 h2).1
  have hinj1 : Set.InjOn (fun e : ℕ × ℕ => (psi1 a e.1, psi1 a e.2)) (D1 : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.1 hx; have hy' := Finset.mem_filter.1 hy
    have hdx := hD.1 x hx'.1; have hdy := hD.1 y hy'.1; dsimp [IsDiagonal] at hdx hdy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩; dsimp [psi1] at h1 h2; ext <;> omega
  have hinj2 : Set.InjOn (fun e : ℕ × ℕ => (psi2 a b e.1, psi2 a b e.2)) (D2 : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
    have hx' := Finset.mem_filter.1 hx; have hy' := Finset.mem_filter.1 hy
    have hdx := hD.1 x hx'.1; have hdy := hD.1 y hy'.1; dsimp [IsDiagonal] at hdx hdy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩; dsimp [psi2] at h1 h2
    ext <;> rcases hx'.2.1 with h | h | ⟨_, _⟩ <;> rcases hy'.2.1 with h' | h' | ⟨_, _⟩ <;>
      split_ifs at h1 h2 <;> omega
  have hc1 : (subD1 a b D).card = D1.card := Finset.card_image_of_injOn hinj1
  have hc2 : (subD2 a b D).card = D2.card := Finset.card_image_of_injOn hinj2
  conv_lhs => rw [heq]
  rw [Finset.card_insert_of_notMem (by simp [hnot1, hnot2]), Finset.card_union_of_disjoint hdisj, ← hc1, ← hc2]

private lemma card_pieces_ge_of_nonempty {N : ℕ} {D : Finset (ℕ × ℕ)} (hN : 3 ≤ N)
    (hD : IsNoncrossing N D) :
    (triangles N D).card + 2 * (quads N D).card + 2 = N →
    (triangles N D).card + (quads N D).card = D.card + 1 := by
  induction N using Nat.strong_induction_on generalizing D with
  | h N ih =>
    intro hsum
    by_cases hD0 : D = ∅
    · subst hD0
      by_cases hN3 : N = 3
      · subst hN3
        have hq0 : quads 3 ∅ = ∅ := by
          ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
          obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
          have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; omega
        have ht3 : (triangles 3 ∅).card ≤ 1 := by
          have hsub : triangles 3 ∅ ⊆ {({0, 1, 2} : Finset ℕ)} := by
            intro S hS; obtain ⟨hp, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hS
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : p ∈ _))
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : q ∈ _))
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : r ∈ _))
            have := hpq.1; have := hqr.1; simp; ext x; simp; omega
          exact (Finset.card_le_card hsub).trans (by simp)
        rw [hq0, Finset.card_empty] at hsum ⊢; simp at hsum ⊢; omega
      · by_cases hN4 : N = 4
        · subst hN4
          have ht0 : triangles 4 ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hpr.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
          have hq4 : (quads 4 ∅).card ≤ 1 := by
            have hsub : quads 4 ∅ ⊆ {({0, 1, 2, 3} : Finset ℕ)} := by
              intro S hS; obtain ⟨hp, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
              have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; simp; ext x; simp; omega
            exact (Finset.card_le_card hsub).trans (by simp)
          rw [ht0, Finset.card_empty] at hsum ⊢; simp at hsum ⊢; omega
        · exfalso
          have ht0 : triangles N ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hpr.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
          have hq0 : quads N ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hrs.2.2 with h3 | h3 | h3 <;> rcases hps.2.2 with h4 | h4 | h4 <;>
              first | omega | simp at h1 | simp at h2 | simp at h3 | simp at h4
          rw [ht0, hq0] at hsum; simp at hsum; omega
    · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.2 hD0
      have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
      have ⟨hnc1, hnc2⟩ := subD_isNoncrossing hD hab
      have hdt := split_triangles hD hab
      have hdq := split_quads hD hab
      have hdisj := split_pieces_disjoint hD hab
      have hdisj_t : Disjoint ((triangles (b - a + 1) (subD1 a b D)).image (Finset.image (phi1 a)))
          ((triangles (N + 1 - (b - a)) (subD2 a b D)).image (Finset.image (phi2 a b))) :=
        hdisj.mono (Finset.image_subset_image Finset.subset_union_left)
          (Finset.image_subset_image Finset.subset_union_left)
      have hdisj_q : Disjoint ((quads (b - a + 1) (subD1 a b D)).image (Finset.image (phi1 a)))
          ((quads (N + 1 - (b - a)) (subD2 a b D)).image (Finset.image (phi2 a b))) :=
        hdisj.mono (Finset.image_subset_image Finset.subset_union_right)
          (Finset.image_subset_image Finset.subset_union_right)
      have htc : (triangles N D).card =
          (triangles (b - a + 1) (subD1 a b D)).card + (triangles (N + 1 - (b - a)) (subD2 a b D)).card := by
        rw [hdt, Finset.card_union_of_disjoint hdisj_t,
            Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
            Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
      have hqc : (quads N D).card =
          (quads (b - a + 1) (subD1 a b D)).card + (quads (N + 1 - (b - a)) (subD2 a b D)).card := by
        rw [hdq, Finset.card_union_of_disjoint hdisj_q,
            Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
            Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
      -- Also need upper bound on pieces of any noncrossing set: t + 2q + 2 ≤ N!
      have hle_sum : ∀ M : ℕ, 3 ≤ M → ∀ E : Finset (ℕ × ℕ), IsNoncrossing M E →
          (triangles M E).card + 2 * (quads M E).card + 2 ≤ M := by
        intro M
        induction M using Nat.strong_induction_on with
        | h M ihM =>
          intro hM E hE
          by_cases hE0 : E = ∅
          · subst hE0
            have : (triangles M ∅).card + 2 * (quads M ∅).card + 2 ≤ M := by
              by_cases hM3 : M = 3
              · subst hM3
                have ht : (triangles 3 ∅).card ≤ 1 := by
                  have hsub : triangles 3 ∅ ⊆ {({0, 1, 2} : Finset ℕ)} := by
                    intro S hS; obtain ⟨hp, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hS
                    have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : p ∈ _))
                    have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : q ∈ _))
                    have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : r ∈ _))
                    have := hpq.1; have := hqr.1; simp; ext x; simp; omega
                  exact (Finset.card_le_card hsub).trans (by simp)
                have hq : quads 3 ∅ = ∅ := by
                  ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
                  obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
                  have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; omega
                rw [hq, Finset.card_empty]; omega
              · by_cases hM4 : M = 4
                · subst hM4
                  have ht : triangles 4 ∅ = ∅ := by
                    ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
                    obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
                    have := hpq.1; have := hqr.1; have := hpr.2.1
                    rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
                      rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
                  have hq : (quads 4 ∅).card ≤ 1 := by
                    have hsub : quads 4 ∅ ⊆ {({0, 1, 2, 3} : Finset ℕ)} := by
                      intro S hS; obtain ⟨hp, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
                      have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; simp; ext x; simp; omega
                    exact (Finset.card_le_card hsub).trans (by simp)
                  rw [ht, Finset.card_empty]; omega
                · have ht : triangles M ∅ = ∅ := by
                    ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
                    obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
                    have := hpq.1; have := hqr.1; have := hpr.2.1
                    rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
                      rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
                  have hq : quads M ∅ = ∅ := by
                    ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
                    obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
                    have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1
                    rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
                      rcases hrs.2.2 with h3 | h3 | h3 <;> rcases hps.2.2 with h4 | h4 | h4 <;>
                      first | omega | simp at h1 | simp at h2 | simp at h3 | simp at h4
                  rw [ht, hq]; simp; omega
            exact this
          · obtain ⟨⟨c, d⟩, hcd⟩ := Finset.nonempty_iff_ne_empty.2 hE0
            have hdc := hE.1 (c, d) hcd; dsimp [IsDiagonal] at hdc
            have ⟨he1, he2⟩ := subD_isNoncrossing hE hcd
            have hds := split_pieces_disjoint hE hcd
            have hdt' := split_triangles hE hcd
            have hdq' := split_quads hE hcd
            have hdt1 : Disjoint ((triangles (d - c + 1) (subD1 c d E)).image (Finset.image (phi1 c)))
                ((triangles (M + 1 - (d - c)) (subD2 c d E)).image (Finset.image (phi2 c d))) :=
              hds.mono (Finset.image_subset_image Finset.subset_union_left) (Finset.image_subset_image Finset.subset_union_left)
            have hdq1 : Disjoint ((quads (d - c + 1) (subD1 c d E)).image (Finset.image (phi1 c)))
                ((quads (M + 1 - (d - c)) (subD2 c d E)).image (Finset.image (phi2 c d))) :=
              hds.mono (Finset.image_subset_image Finset.subset_union_right) (Finset.image_subset_image Finset.subset_union_right)
            rw [hdt', Finset.card_union_of_disjoint hdt1, hdq', Finset.card_union_of_disjoint hdq1,
                Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono c).injective),
                Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono c d).injective),
                Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono c).injective),
                Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono c d).injective)]
            have ha1 := ihM (d - c + 1) (by omega) (by omega) (subD1 c d E) he1
            have ha2 := ihM (M + 1 - (d - c)) (by omega) (by omega) (subD2 c d E) he2
            omega
      have hl1 := hle_sum (b - a + 1) (by omega) (subD1 a b D) hnc1
      have hl2 := hle_sum (N + 1 - (b - a)) (by omega) (subD2 a b D) hnc2
      have hih1 := ih (b - a + 1) (by omega) (by omega) hnc1 (by omega)
      have hih2 := ih (N + 1 - (b - a)) (by omega) (by omega) hnc2 (by omega)
      have hcD := card_D_split hD hab
      omega

/-! ### Polygon sides and diagonals lie in at most 1 / 2 pieces -/

private lemma side_at_most_one {N : ℕ} {D : Finset (ℕ × ℕ)} (hN : 3 ≤ N) (hD : IsNoncrossing N D)
    {u v : ℕ} (huv : (u < N ∧ v = u + 1 ∧ v < N) ∨ (u = 0 ∧ v = N - 1))
    {S1 S2 : Finset ℕ} (h1 : S1 ∈ triangles N D ∪ quads N D) (h2 : S2 ∈ triangles N D ∪ quads N D)
    (hu1 : u ∈ S1) (hv1 : v ∈ S1) (hu2 : u ∈ S2) (hv2 : v ∈ S2) : S1 = S2 := by
  induction N using Nat.strong_induction_on generalizing D u v S1 S2 with
  | h N ih =>
    by_cases hD0 : D = ∅
    · subst hD0
      have hj_empty : ∀ x y, Joined N ∅ x y → (y = x + 1 ∨ (x = 0 ∧ y + 1 = N)) ∧ x < y ∧ y < N :=
        fun x y ⟨h1, h2, h3⟩ => ⟨by rcases h3 with a | a | a; exact Or.inl a; exact Or.inr a; exact absurd a (by simp), h1, h2⟩
      have htri : ∀ S ∈ triangles N ∅, N = 3 ∧ S = {0, 1, 2} := by
        intro S hS; obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
        obtain ⟨h1, _, _⟩ := hj_empty p q hpq
        obtain ⟨h2, _, _⟩ := hj_empty q r hqr
        obtain ⟨h3, _, _⟩ := hj_empty p r hpr
        have hp : p = 0 := by omega
        have hq : q = 1 := by omega
        have hr : r = 2 := by omega
        subst hp hq hr; exact ⟨by omega, rfl⟩
      have hqu : ∀ S ∈ quads N ∅, N = 4 ∧ S = {0, 1, 2, 3} := by
        intro S hS; obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
        obtain ⟨h1, _, _⟩ := hj_empty p q hpq
        obtain ⟨h2, _, _⟩ := hj_empty q r hqr
        obtain ⟨h3, _, _⟩ := hj_empty r s hrs
        obtain ⟨h4, _, _⟩ := hj_empty p s hps
        have hp : p = 0 := by omega
        have hq : q = 1 := by omega
        have hr : r = 2 := by omega
        have hs : s = 3 := by omega
        subst hp hq hr hs; exact ⟨by omega, rfl⟩
      rcases Finset.mem_union.1 h1 with ha | ha <;> rcases Finset.mem_union.1 h2 with hb | hb
      · rw [(htri S1 ha).2, (htri S2 hb).2]
      · have := (htri S1 ha).1; have := (hqu S2 hb).1; omega
      · have := (hqu S1 ha).1; have := (htri S2 hb).1; omega
      · rw [(hqu S1 ha).2, (hqu S2 hb).2]
    · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.2 hD0
      have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
      have ⟨hnc1, hnc2⟩ := subD_isNoncrossing hD hab
      have hside1 := piece_side hD hab h1
      have hside2 := piece_side hD hab h2
      have hmap_mem : ∀ S ∈ triangles N D ∪ quads N D,
          ((∀ x ∈ S, a ≤ x ∧ x ≤ b) → S.image (psi1 a) ∈ triangles (b - a + 1) (subD1 a b D) ∪ quads (b - a + 1) (subD1 a b D)) ∧
          ((∀ x ∈ S, x ≤ a ∨ b ≤ x) → S.image (psi2 a b) ∈ triangles (N + 1 - (b - a)) (subD2 a b D) ∪ quads (N + 1 - (b - a)) (subD2 a b D)) := by
        intro S hS; constructor
        · intro hI
          have himg : (S.image (psi1 a)).image (phi1 a) = S := by
            ext x; simp only [Finset.mem_image]; constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
            · intro hx; have := hI x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
          rcases Finset.mem_union.1 hS with ht | hq
          · rw [split_triangles hD hab] at ht
            rcases Finset.mem_union.1 ht with hl | hr
            · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
              have : T = S.image (psi1 a) := Finset.image_injective (phi1_strictMono a).injective (hTeq.trans himg.symm)
              exact Finset.mem_union_left _ (this ▸ hT)
            · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
              have hsub2 : S ⊆ {a, b} := fun x hx => by
                have hIx := hI x hx; rw [← hQeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
                simp; dsimp [phi2] at hIx ⊢; split_ifs at hIx ⊢ <;> omega
              have hc3 : 3 ≤ S.card := by
                obtain ⟨_, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hQ
                rw [← hQeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective,
                    Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hqr.1; omega), Finset.card_singleton]
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · rw [split_quads hD hab] at hq
            rcases Finset.mem_union.1 hq with hl | hr
            · obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hl
              have : Q = S.image (psi1 a) := Finset.image_injective (phi1_strictMono a).injective (hQeq.trans himg.symm)
              exact Finset.mem_union_right _ (this ▸ hQ)
            · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
              have hsub2 : S ⊆ {a, b} := by
                intro x hx; have hx' := hI x hx; rw [← hQeq] at hx
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
                simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
              have hc4 : 3 ≤ S.card := by
                obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, _, _, _⟩ := Finset.mem_filter.1 hQ
                rw [← hQeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective,
                    Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; have := hrs.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hqr.1; have := hrs.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hrs.1; omega), Finset.card_singleton]; omega
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        · intro hO
          have himg : (S.image (psi2 a b)).image (phi2 a b) = S := by
            ext x; simp only [Finset.mem_image]; constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega]
            · intro hx; have := hO x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega⟩
          rcases Finset.mem_union.1 hS with ht | hq
          · rw [split_triangles hD hab] at ht
            rcases Finset.mem_union.1 ht with hl | hr
            · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
              have hsub2 : S ⊆ {a, b} := by
                intro x hx; have hx' := hO x hx; rw [← hTeq] at hx
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hz)
                simp; dsimp [phi1] at hx' ⊢; omega
              have hc3 : 3 ≤ S.card := by
                obtain ⟨_, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hT
                rw [← hTeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective,
                    Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hqr.1; omega), Finset.card_singleton]
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
            · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
              have : T = S.image (psi2 a b) := Finset.image_injective (phi2_strictMono a b).injective (hTeq.trans himg.symm)
              exact Finset.mem_union_left _ (this ▸ hT)
          · rw [split_quads hD hab] at hq
            rcases Finset.mem_union.1 hq with hl | hr
            · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hl
              have hsub2 : S ⊆ {a, b} := by
                intro x hx; have hx' := hO x hx; rw [← hQeq] at hx
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hQ).1 hz)
                simp; dsimp [phi1] at hx' ⊢; omega
              have hc4 : 3 ≤ S.card := by
                obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, _, _, _⟩ := Finset.mem_filter.1 hQ
                rw [← hQeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective,
                    Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; have := hrs.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hqr.1; have := hrs.1; omega),
                    Finset.card_insert_of_notMem (by simp; have := hrs.1; omega), Finset.card_singleton]; omega
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
            · obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
              have : Q = S.image (psi2 a b) := Finset.image_injective (phi2_strictMono a b).injective (hQeq.trans himg.symm)
              exact Finset.mem_union_right _ (this ▸ hQ)
      -- Check which side {u, v} falls on (strictly in I or strictly in O)!
      have hstrict : (a ≤ u ∧ v ≤ b) ∨ (v ≤ a ∨ b ≤ u ∨ (u = 0 ∧ v = N - 1)) := by omega
      rcases hstrict with ⟨hau, hvb⟩ | hOuv
      · -- u = v-1 in [a, b], so neither S1 nor S2 can be in O (since a < v-1 or v < b)
        have hI1 : ∀ x ∈ S1, a ≤ x ∧ x ≤ b := by
          rcases hside1 with h | h; · exact h
          exfalso; have := h u hu1; have := h v hv1; omega
        have hI2 : ∀ x ∈ S2, a ≤ x ∧ x ≤ b := by
          rcases hside2 with h | h; · exact h
          exfalso; have := h u hu2; have := h v hv2; omega
        have heq := ih (b - a + 1) (by omega) (by omega) hnc1 (u := psi1 a u) (v := psi1 a v)
          (Or.inl ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by dsimp [psi1]; omega⟩)
          ((hmap_mem S1 h1).1 hI1) ((hmap_mem S2 h2).1 hI2)
          (Finset.mem_image_of_mem _ hu1) (Finset.mem_image_of_mem _ hv1)
          (Finset.mem_image_of_mem _ hu2) (Finset.mem_image_of_mem _ hv2)
        have hi1 : (S1.image (psi1 a)).image (phi1 a) = S1 := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI1 y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
          · intro hx; have := hI1 x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
        have hi2 : (S2.image (psi1 a)).image (phi1 a) = S2 := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI2 y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
          · intro hx; have := hI2 x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
        rw [← hi1, heq, hi2]
      · have hO1 : ∀ x ∈ S1, x ≤ a ∨ b ≤ x := by
          rcases hside1 with h | h; swap; exact h
          exfalso; have := h u hu1; have := h v hv1; omega
        have hO2 : ∀ x ∈ S2, x ≤ a ∨ b ≤ x := by
          rcases hside2 with h | h; swap; exact h
          exfalso; have := h u hu2; have := h v hv2; omega
        have hside2_uv : (psi2 a b u < N + 1 - (b - a) ∧ psi2 a b v = psi2 a b u + 1 ∧ psi2 a b v < N + 1 - (b - a)) ∨
            (psi2 a b u = 0 ∧ psi2 a b v = N + 1 - (b - a) - 1) := by
          dsimp [psi2]
          rcases hOuv with hv' | hu' | ⟨rfl, rfl⟩
          · left; split_ifs <;> omega
          · left; split_ifs <;> omega
          · right; split_ifs <;> omega
        have heq := ih (N + 1 - (b - a)) (by omega) (by omega) hnc2 hside2_uv
          ((hmap_mem S1 h1).2 hO1) ((hmap_mem S2 h2).2 hO2)
          (Finset.mem_image_of_mem _ hu1) (Finset.mem_image_of_mem _ hv1)
          (Finset.mem_image_of_mem _ hu2) (Finset.mem_image_of_mem _ hv2)
        have hi1 : (S1.image (psi2 a b)).image (phi2 a b) = S1 := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO1 y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega]
          · intro hx; have := hO1 x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega⟩
        have hi2 : (S2.image (psi2 a b)).image (phi2 a b) = S2 := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO2 y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega]
          · intro hx; have := hO2 x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega⟩
        rw [← hi1, heq, hi2]

private lemma diag_at_most_two {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hN : 3 ≤ N) (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {S1 S2 S3 : Finset ℕ}
    (h1 : S1 ∈ triangles N D ∪ quads N D) (h2 : S2 ∈ triangles N D ∪ quads N D) (h3 : S3 ∈ triangles N D ∪ quads N D)
    (ha1 : a ∈ S1) (hb1 : b ∈ S1) (ha2 : a ∈ S2) (hb2 : b ∈ S2) (ha3 : a ∈ S3) (hb3 : b ∈ S3) :
    S1 = S2 ∨ S1 = S3 ∨ S2 = S3 := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  have ⟨hnc1, hnc2⟩ := subD_isNoncrossing hD hab
  -- Each S_k maps to either side 1 (containing side (0, b-a)) or side 2 (containing side (a, a+1))
  have hside_eq : ∀ S S', S ∈ triangles N D ∪ quads N D → S' ∈ triangles N D ∪ quads N D →
      a ∈ S → b ∈ S → a ∈ S' → b ∈ S' →
      (((∀ x ∈ S, a ≤ x ∧ x ≤ b) ∧ (∀ x ∈ S', a ≤ x ∧ x ≤ b)) ∨
       ((∀ x ∈ S, x ≤ a ∨ b ≤ x) ∧ (∀ x ∈ S', x ≤ a ∨ b ≤ x))) → S = S' := by
    intro S S' hS hS' haS hbS haS' hbS' hboth
    have get_img : ∀ R ∈ triangles N D ∪ quads N D,
        ((∀ x ∈ R, a ≤ x ∧ x ≤ b) → R.image (psi1 a) ∈ triangles (b - a + 1) (subD1 a b D) ∪ quads (b - a + 1) (subD1 a b D) ∧ (R.image (psi1 a)).image (phi1 a) = R) ∧
        ((∀ x ∈ R, x ≤ a ∨ b ≤ x) → R.image (psi2 a b) ∈ triangles (N + 1 - (b - a)) (subD2 a b D) ∪ quads (N + 1 - (b - a)) (subD2 a b D) ∧ (R.image (psi2 a b)).image (phi2 a b) = R) := by
      intro R hR; constructor
      · intro hI
        have himg : (R.image (psi1 a)).image (phi1 a) = R := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
          · intro hx; have := hI x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
        refine ⟨?_, himg⟩
        rcases Finset.mem_union.1 hR with ht | hq
        · rw [split_triangles hD hab] at ht; rcases Finset.mem_union.1 ht with hl | hr
          · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
            exact Finset.mem_union_left _ (Finset.image_injective (phi1_strictMono a).injective (hTeq.trans himg.symm) ▸ hT)
          · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
            have hsub2 : R ⊆ {a, b} := fun x hx => by
              have hx' := hI x hx; rw [← hTeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
              simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
            have hc3 : 3 ≤ R.card := by
              obtain ⟨_, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hT
              rw [← hTeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective,
                  Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hqr.1; omega), Finset.card_singleton]
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        · rw [split_quads hD hab] at hq; rcases Finset.mem_union.1 hq with hl | hr
          · obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hl
            exact Finset.mem_union_right _ (Finset.image_injective (phi1_strictMono a).injective (hQeq.trans himg.symm) ▸ hQ)
          · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
            have hsub2 : R ⊆ {a, b} := fun x hx => by
              have hx' := hI x hx; rw [← hQeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
              simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
            have hc3 : 3 ≤ R.card := by
              obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, _, _, _⟩ := Finset.mem_filter.1 hQ
              rw [← hQeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective,
                  Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; have := hrs.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hqr.1; have := hrs.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hrs.1; omega), Finset.card_singleton]; omega
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
      · intro hO
        have himg : (R.image (psi2 a b)).image (phi2 a b) = R := by
          ext x; simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega]
          · intro hx; have := hO x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h | h <;> split_ifs <;> omega⟩
        refine ⟨?_, himg⟩
        rcases Finset.mem_union.1 hR with ht | hq
        · rw [split_triangles hD hab] at ht; rcases Finset.mem_union.1 ht with hl | hr
          · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
            have hsub2 : R ⊆ {a, b} := fun x hx => by
              have hx' := hO x hx; rw [← hTeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
              have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hz)
              simp; dsimp [phi1] at hx' ⊢; omega
            have hc3 : 3 ≤ R.card := by
              obtain ⟨_, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hT
              rw [← hTeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective,
                  Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hqr.1; omega), Finset.card_singleton]
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
            exact Finset.mem_union_left _ (Finset.image_injective (phi2_strictMono a b).injective (hTeq.trans himg.symm) ▸ hT)
        · rw [split_quads hD hab] at hq; rcases Finset.mem_union.1 hq with hl | hr
          · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hl
            have hsub2 : R ⊆ {a, b} := fun x hx => by
              have hx' := hO x hx; rw [← hQeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
              have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hQ).1 hz)
              simp; dsimp [phi1] at hx' ⊢; omega
            have hc3 : 3 ≤ R.card := by
              obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, _, _, _⟩ := Finset.mem_filter.1 hQ
              rw [← hQeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective,
                  Finset.card_insert_of_notMem (by simp; have := hpq.1; have := hqr.1; have := hrs.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hqr.1; have := hrs.1; omega),
                  Finset.card_insert_of_notMem (by simp; have := hrs.1; omega), Finset.card_singleton]; omega
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
            exact Finset.mem_union_right _ (Finset.image_injective (phi2_strictMono a b).injective (hQeq.trans himg.symm) ▸ hQ)
    rcases hboth with ⟨hI, hI'⟩ | ⟨hO, hO'⟩
    · have ⟨hm1, hi1⟩ := (get_img S hS).1 hI
      have ⟨hm2, hi2⟩ := (get_img S' hS').1 hI'
      have heq := side_at_most_one (by omega) hnc1 (u := 0) (v := b - a) (Or.inr ⟨rfl, by omega⟩) hm1 hm2
        (Finset.mem_image.2 ⟨a, haS, by dsimp [psi1]; simp⟩)
        (Finset.mem_image.2 ⟨b, hbS, by dsimp [psi1]⟩)
        (Finset.mem_image.2 ⟨a, haS', by dsimp [psi1]; simp⟩)
        (Finset.mem_image.2 ⟨b, hbS', by dsimp [psi1]⟩)
      rw [← hi1, heq, hi2]
    · have ⟨hm1, hi1⟩ := (get_img S hS).2 hO
      have ⟨hm2, hi2⟩ := (get_img S' hS').2 hO'
      have heq := side_at_most_one (by omega) hnc2 (u := a) (v := a + 1) (Or.inl ⟨by omega, rfl, by omega⟩) hm1 hm2
        (Finset.mem_image.2 ⟨a, haS, by dsimp [psi2]; simp⟩)
        (Finset.mem_image.2 ⟨b, hbS, by dsimp [psi2]; rw [if_neg (by omega)]; omega⟩)
        (Finset.mem_image.2 ⟨a, haS', by dsimp [psi2]; simp⟩)
        (Finset.mem_image.2 ⟨b, hbS', by dsimp [psi2]; rw [if_neg (by omega)]; omega⟩)
      rw [← hi1, heq, hi2]
  rcases piece_side hD hab h1 with hI1 | hO1 <;>
    rcases piece_side hD hab h2 with hI2 | hO2 <;>
    rcases piece_side hD hab h3 with hI3 | hO3
  · exact Or.inl (hside_eq S1 S2 h1 h2 ha1 hb1 ha2 hb2 (Or.inl ⟨hI1, hI2⟩))
  · exact Or.inl (hside_eq S1 S2 h1 h2 ha1 hb1 ha2 hb2 (Or.inl ⟨hI1, hI2⟩))
  · exact Or.inr (Or.inl (hside_eq S1 S3 h1 h3 ha1 hb1 ha3 hb3 (Or.inl ⟨hI1, hI3⟩)))
  · exact Or.inr (Or.inr (hside_eq S2 S3 h2 h3 ha2 hb2 ha3 hb3 (Or.inr ⟨hO2, hO3⟩)))
  · exact Or.inr (Or.inr (hside_eq S2 S3 h2 h3 ha2 hb2 ha3 hb3 (Or.inl ⟨hI2, hI3⟩)))
  · exact Or.inr (Or.inl (hside_eq S1 S3 h1 h3 ha1 hb1 ha3 hb3 (Or.inr ⟨hO1, hO3⟩)))
  · exact Or.inl (hside_eq S1 S2 h1 h2 ha1 hb1 ha2 hb2 (Or.inr ⟨hO1, hO2⟩))
  · exact Or.inl (hside_eq S1 S2 h1 h2 ha1 hb1 ha2 hb2 (Or.inr ⟨hO1, hO2⟩))

/-! ### Cyclic rotation invariance and single-tower theorem -/

private def rotV (N r x : ℕ) : ℕ := (x + r) % N
private def rotE (N r : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := normE (rotV N r e.1) (rotV N r e.2)
private def rotD (N r : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.image (rotE N r)
private def rotF (N r : ℕ) (f : ℕ → ℕ → ℤ√2) (i j : ℕ) : ℤ√2 :=
  let a := rotV N (N - r % N) i; let b := rotV N (N - r % N) j
  if a < b then f a b else f b a

private lemma rotV_cancel {N r x : ℕ} (hx : x < N) : rotV N (N - r % N) (rotV N r x) = x := by
  dsimp [rotV]
  have hrm : r % N < N := Nat.mod_lt r (by omega)
  rw [Nat.mod_add_mod]
  have h1 : x + r + (N - r % N) = x + (r / N + 1) * N := by
    have hdm := Nat.div_add_mod r N
    have hmul : (r / N + 1) * N = N * (r / N) + N := by ring
    omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private lemma rotV_inj {N r : ℕ} : Set.InjOn (rotV N r) (Set.Iio N) := by
  intro x hx y hy hxy
  have hx' : x < N := hx; have hy' : y < N := hy
  have h := congrArg (rotV N (N - r % N)) hxy
  rwa [rotV_cancel hx', rotV_cancel hy'] at h

private lemma norm_cross_iff_cyc {x y z w : ℕ} :
    ((min x y < min z w ∧ min z w < max x y ∧ max x y < max z w) ∨
     (min z w < min x y ∧ min x y < max z w ∧ max z w < max x y)) ↔
    ((x < z ∧ z < y ∧ y < w) ∨ (z < y ∧ y < w ∧ w < x) ∨
     (y < w ∧ w < x ∧ x < z) ∨ (w < x ∧ x < z ∧ z < y) ∨
     (x < w ∧ w < y ∧ y < z) ∨ (w < y ∧ y < z ∧ z < x) ∨
     (y < z ∧ z < x ∧ x < w) ∨ (z < x ∧ x < w ∧ w < y)) := by
  by_cases h1 : x ≤ y <;> by_cases h2 : z ≤ w
  · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · intro h; rcases h with h | h | h | h | h | h | h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · rw [min_eq_left h1, max_eq_right h1, min_eq_right (le_of_not_ge h2), max_eq_left (le_of_not_ge h2)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · intro h; rcases h with h | h | h | h | h | h | h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · rw [min_eq_right (le_of_not_ge h1), max_eq_left (le_of_not_ge h1), min_eq_left h2, max_eq_right h2]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inl h)
    · intro h; rcases h with h | h | h | h | h | h | h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · rw [min_eq_right (le_of_not_ge h1), max_eq_left (le_of_not_ge h1), min_eq_right (le_of_not_ge h2), max_eq_left (le_of_not_ge h2)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · intro h; rcases h with h | h | h | h | h | h | h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)

private lemma rot_cross_iff {N r a b c d : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) (hab : a < b) (hcd : c < d) :
    (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) ↔
    let a' := rotV N r a; let b' := rotV N r b; let c' := rotV N r c; let d' := rotV N r d
    ((min a' b') < (min c' d') ∧ (min c' d') < (max a' b') ∧ (max a' b') < (max c' d')) ∨
    ((min c' d') < (min a' b') ∧ (min a' b') < (max c' d') ∧ (max c' d') < (max a' b')) := by
  have hcyc : ∀ (s : ℕ), s < N → ∀ x y z w : ℕ, x < N → y < N → z < N → w < N →
      ((x < y ∧ y < z ∧ z < w) ∨ (y < z ∧ z < w ∧ w < x) ∨
       (z < w ∧ w < x ∧ x < y) ∨ (w < x ∧ x < y ∧ y < z)) →
      let x' := (x + s) % N; let y' := (y + s) % N; let z' := (z + s) % N; let w' := (w + s) % N
      (x' < y' ∧ y' < z' ∧ z' < w') ∨ (y' < z' ∧ z' < w' ∧ w' < x') ∨
      (z' < w' ∧ w' < x' ∧ x' < y') ∨ (w' < x' ∧ x' < y' ∧ y' < z') := by
    intro s hs x y z w hx hy hz hw hor
    have hval : ∀ t, t < N → (t + s) % N = if t + s < N then t + s else t + s - N := by
      intro t ht; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · exact (Nat.mod_eq_sub_mod (le_of_not_gt h)).trans (Nat.mod_eq_of_lt (by omega))
    rw [hval x hx, hval y hy, hval z hz, hval w hw]
    have h1 : ∀ p q u v, p < N → q < N → u < N → v < N → p < q → q < u → u < v →
        let p' := if p + s < N then p + s else p + s - N
        let q' := if q + s < N then q + s else q + s - N
        let u' := if u + s < N then u + s else u + s - N
        let v' := if v + s < N then v + s else v + s - N
        (p' < q' ∧ q' < u' ∧ u' < v') ∨ (q' < u' ∧ u' < v' ∧ v' < p') ∨
        (u' < v' ∧ v' < p' ∧ p' < q') ∨ (v' < p' ∧ p' < q' ∧ q' < u') := by
      intro p q u v hp hq hu hv hpq hqu huv
      dsimp only
      by_cases d : v + s < N
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos d]; exact Or.inl (by omega)
      · by_cases c : u + s < N
        · rw [if_pos (by omega), if_pos (by omega), if_pos c, if_neg d]; exact Or.inr (Or.inr (Or.inr (by omega)))
        · by_cases b : q + s < N
          · rw [if_pos (by omega), if_pos b, if_neg c, if_neg d]; exact Or.inr (Or.inr (by omega))
          · by_cases a : p + s < N
            · rw [if_pos a, if_neg b, if_neg c, if_neg d]; exact Or.inr (Or.inl (by omega))
            · rw [if_neg a, if_neg b, if_neg c, if_neg d]; exact Or.inl (by omega)
    rcases hor with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact h1 x y z w hx hy hz hw a1 a2 a3
    · have := h1 y z w x hy hz hw hx a1 a2 a3; tauto
    · have := h1 z w x y hz hw hx hy a1 a2 a3; tauto
    · have := h1 w x y z hw hx hy hz a1 a2 a3; tauto
  have hN : 0 < N := by omega
  have hmod_eq : ∀ t, rotV N r t = (t + r % N) % N := fun t => by dsimp [rotV]; rw [Nat.add_mod_mod]
  dsimp only
  rw [norm_cross_iff_cyc]
  constructor
  · intro h
    simp only [hmod_eq]
    rcases h with h1 | h2
    · have hr := hcyc (r % N) (Nat.mod_lt r hN) a c b d ha hc hb hd (Or.inl h1)
      rcases hr with k | k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
    · have hr := hcyc (r % N) (Nat.mod_lt r hN) a d b c ha hd hb hc (Or.inr (Or.inr (Or.inr (by omega))))
      rcases hr with k | k | k | k
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))))
  · intro h
    have hback : ∀ t, t < N → (rotV N r t + (N - r % N) % N) % N = t := by
      intro t ht; rw [Nat.add_mod_mod]; exact rotV_cancel ht
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r c) (rotV N r b) (rotV N r d)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inl h1)
      rw [hback a ha, hback c hc, hback b hb, hback d hd] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r c) (rotV N r b) (rotV N r d)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inl h2))
      rw [hback a ha, hback c hc, hback b hb, hback d hd] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r c) (rotV N r b) (rotV N r d)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inr (Or.inl h3)))
      rw [hback a ha, hback c hc, hback b hb, hback d hd] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r c) (rotV N r b) (rotV N r d)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inr (Or.inr h4)))
      rw [hback a ha, hback c hc, hback b hb, hback d hd] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r d) (rotV N r b) (rotV N r c)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inl h5)
      rw [hback a ha, hback d hd, hback b hb, hback c hc] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r d) (rotV N r b) (rotV N r c)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inl h6))
      rw [hback a ha, hback d hd, hback b hb, hback c hc] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r d) (rotV N r b) (rotV N r c)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inr (Or.inl h7)))
      rw [hback a ha, hback d hd, hback b hb, hback c hc] at hr; omega
    · have hr := hcyc ((N - r % N) % N) (Nat.mod_lt _ hN) (rotV N r a) (rotV N r d) (rotV N r b) (rotV N r c)
        (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (Or.inr (Or.inr (Or.inr h8)))
      rw [hback a ha, hback d hd, hback b hb, hback c hc] at hr; omega

private lemma isDiag_rotE {N r : ℕ} {e : ℕ × ℕ} (he : IsDiagonal N e) : IsDiagonal N (rotE N r e) := by
  dsimp [IsDiagonal, rotE, normE] at he ⊢
  have hN : 0 < N := by omega
  have h1 : rotV N r e.1 < N := Nat.mod_lt _ hN
  have h2 : rotV N r e.2 < N := Nat.mod_lt _ hN
  have hne : rotV N r e.1 ≠ rotV N r e.2 := fun h => by
    have := rotV_inj (r := r) (show e.1 ∈ Set.Iio N from by change e.1 < N; omega) (show e.2 ∈ Set.Iio N from by change e.2 < N; omega) h; omega
  have hrm := Nat.mod_lt r hN
  have hval : ∀ t, t < N → rotV N r t = if t + r % N < N then t + r % N else t + r % N - N := by
    intro t ht; dsimp [rotV]; rw [← Nat.add_mod_mod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact (Nat.mod_eq_sub_mod (le_of_not_gt h)).trans (Nat.mod_eq_of_lt (by omega))
  rw [hval e.1 (by omega), hval e.2 (by omega)] at hne ⊢
  by_cases b2 : e.2 + r % N < N
  · rw [if_pos (by omega), if_pos b2] at hne ⊢
    rw [min_eq_left (by omega), max_eq_right (by omega)]; exact ⟨by omega, by omega, by omega⟩
  · by_cases b1 : e.1 + r % N < N
    · rw [if_pos b1, if_neg b2] at hne ⊢
      rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨by omega, by omega, by omega⟩
    · rw [if_neg b1, if_neg b2] at hne ⊢
      rw [min_eq_left (by omega), max_eq_right (by omega)]; exact ⟨by omega, by omega, by omega⟩

private lemma rotD_isNoncrossing {N r : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D) :
    IsNoncrossing N (rotD N r D) := by
  constructor
  · intro e he; obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    exact isDiag_rotE (hD.1 e0 he0)
  · intro e he e' he' hcr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.1 he'
    have h1 := hD.1 (a, b) hab; have h2 := hD.1 (c, d) hcd
    dsimp [IsDiagonal] at h1 h2
    have hor := (rot_cross_iff (r := r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2 (Or.inl hcr)
    rcases hor with hc1 | hc2
    · exact hD.2 (a, b) hab (c, d) hcd hc1
    · exact hD.2 (c, d) hcd (a, b) hab hc2

private lemma rotE_cancel {N r : ℕ} {e : ℕ × ℕ} (h1 : e.1 < e.2) (h2 : e.2 < N) :
    rotE N (N - r % N) (rotE N r e) = e := by
  dsimp [rotE]
  have ha' := rotV_cancel (r := r) (by omega : e.1 < N)
  have hb' := rotV_cancel (r := r) h2
  by_cases hlt : rotV N r e.1 < rotV N r e.2
  · rw [normE_of_lt hlt]; dsimp; rw [ha', hb']; exact normE_of_lt h1
  · have hgt : rotV N r e.2 < rotV N r e.1 := lt_of_le_of_ne (le_of_not_gt hlt) fun h => by
      have := rotV_inj (r := r) (show e.2 ∈ Set.Iio N from by change e.2 < N; omega) (show e.1 ∈ Set.Iio N from by change e.1 < N; omega) h; omega
    have hn : normE (rotV N r e.1) (rotV N r e.2) = (rotV N r e.2, rotV N r e.1) := by
      rw [normE_symm, normE_of_lt hgt]
    rw [hn]; dsimp; rw [hb', ha', normE_symm]; exact normE_of_lt h1

private lemma rotD_cancel {N r : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D) :
    rotD N (N - r % N) (rotD N r D) = D := by
  ext e; constructor
  · intro hm; obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he1
    have hd := hD.1 e0 he0; dsimp [IsDiagonal] at hd
    rw [rotE_cancel (by omega) hd.2.1]; exact he0
  · intro hm; have hd := hD.1 e hm; dsimp [IsDiagonal] at hd
    exact Finset.mem_image.2 ⟨rotE N r e, Finset.mem_image_of_mem _ hm, rotE_cancel (by omega) hd.2.1⟩

private lemma joined_rot {N r : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    Adj N D i j ↔ Adj N (rotD N r D) (rotV N r i) (rotV N r j) := by
  have hadj_one : ∀ (s : ℕ) (E : Finset (ℕ × ℕ)) (x y : ℕ), x < N → y < N →
      Adj N E x y → Adj N (rotD N s E) (rotV N s x) (rotV N s y) := by
    intro s E x y hx hy h
    have hN : 0 < N := by omega
    have hrm := Nat.mod_lt s hN
    have hval : ∀ t, t < N → rotV N s t = if t + s % N < N then t + s % N else t + s % N - N := by
      intro t ht; dsimp [rotV]; rw [← Nat.add_mod_mod]
      split_ifs with ht'
      · exact Nat.mod_eq_of_lt ht'
      · exact (Nat.mod_eq_sub_mod (le_of_not_gt ht')).trans (Nat.mod_eq_of_lt (by omega))
    have hstep : ∀ u v, Joined N E u v → Adj N (rotD N s E) (rotV N s u) (rotV N s v) := by
      intro u v ⟨huv, hv, hor⟩
      have hu' : rotV N s u < N := Nat.mod_lt _ hN
      have hv' : rotV N s v < N := Nat.mod_lt _ hN
      have hne : rotV N s u ≠ rotV N s v := fun he => by
        have := rotV_inj (r := s) (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hv) he; omega
      rcases hor with rfl | ⟨rfl, hvN⟩ | hm
      · rw [hval u (by omega), hval (u + 1) hv] at hne ⊢
        split_ifs at hne ⊢
        · exact Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · exact Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩
      · rw [hval 0 (by omega), hval v hv] at hne ⊢
        rw [if_pos (by omega : 0 + s % N < N)] at hne ⊢
        by_cases hvl : v + s % N < N
        · rw [if_pos hvl] at hne ⊢
          have hs0 : s % N = 0 := by omega
          simp only [hs0, Nat.add_zero]
          exact Or.inl ⟨by omega, hv, Or.inr (Or.inl ⟨rfl, hvN⟩)⟩
        · rw [if_neg hvl] at hne ⊢
          exact Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩
      · have hmem : normE (rotV N s u) (rotV N s v) ∈ rotD N s E :=
          Finset.mem_image.2 ⟨(u, v), hm, rfl⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [normE_of_lt hlt] at hmem; exact Or.inl ⟨hlt, hv', Or.inr (Or.inr hmem)⟩
        · rw [normE_symm, normE_of_lt hgt] at hmem; exact Or.inr ⟨hgt, hu', Or.inr (Or.inr hmem)⟩
    rcases h with h1 | h2
    · exact hstep x y h1
    · rcases hstep y x h2 with a | b
      · exact Or.inr a
      · exact Or.inl b
  constructor
  · exact hadj_one r D i j hi hj
  · intro h
    have hinv := hadj_one (N - r % N) (rotD N r D) (rotV N r i) (rotV N r j)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    rw [rotV_cancel hi, rotV_cancel hj, rotD_cancel hD] at hinv
    exact hinv

private lemma rotV_inv_left {N r x : ℕ} (hx : x < N) :
    rotV N r (rotV N (N - r % N) x) = x := by
  have hrm : r % N < N := Nat.mod_lt r (by omega)
  dsimp [rotV]
  rw [Nat.mod_add_mod]
  have h1 : x + (N - r % N) + r = x + (r / N + 1) * N := by
    have hdm := Nat.div_add_mod r N
    have hmul : (r / N + 1) * N = N * (r / N) + N := by ring
    omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private lemma rotV_inv_both {N r x : ℕ} (hx : x < N) :
    rotV N (N - r % N) (rotV N r x) = x ∧ rotV N r (rotV N (N - r % N) x) = x :=
  ⟨rotV_cancel hx, rotV_inv_left hx⟩

private lemma piece_rot {N r : ℕ} {D : Finset (ℕ × ℕ)} (hN : 3 ≤ N) (hD : IsNoncrossing N D)
    {S : Finset ℕ} (hS : S ∈ triangles N D ∪ quads N D) :
    S.image (rotV N r) ∈ triangles N (rotD N r D) ∪ quads N (rotD N r D) := by
  let s := N - r % N
  have hrm : r % N < N := Nat.mod_lt r (by omega)
  have hmod_eq : ∀ t, rotV N r t = (t + r % N) % N := fun t => by
    dsimp [rotV]; rw [Nat.add_mod_mod]
  have hval : ∀ t, t < N → rotV N r t = if t + r % N < N then t + r % N else t + r % N - N := by
    intro t ht; rw [hmod_eq]; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact (Nat.mod_eq_sub_mod (le_of_not_gt h)).trans (Nat.mod_eq_of_lt (by omega))
  have hnot_mem : ∀ x y, x < y → y < N → (x, y) ∉ D → normE (rotV N r x) (rotV N r y) ∉ rotD N r D := by
    intro x y hxy hy hnot hm
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.1 hm
    have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
    have hback := congrArg (rotE N s) heq
    rw [rotE_cancel (by omega) hd.2.1] at hback
    have hxy_b : rotE N s (normE (rotV N r x) (rotV N r y)) = (x, y) := by
      have := rotE_cancel (r := r) (e := (x, y)) hxy hy
      exact this
    rw [hxy_b] at hback; exact hnot (hback ▸ hab)
  have hadj_j : ∀ x y, Joined N D x y → Adj N (rotD N r D) (rotV N r x) (rotV N r y) :=
    fun x y h => (joined_rot hD (by have := h.1; have := h.2.1; omega) h.2.1).1 (Or.inl h)
  rcases Finset.mem_union.1 hS with ht | hq
  · obtain ⟨hpow, p, q, t, rfl, hpq, hqt, hpt⟩ := Finset.mem_filter.1 ht
    have hpN : p < N := by have := hpq.1; have := hqt.1; have := hqt.2.1; omega
    have hqN : q < N := by have := hqt.1; have := hqt.2.1; omega
    have htN : t < N := hqt.2.1
    have h1 := hadj_j p q hpq; have h2 := hadj_j q t hqt; have h3 := hadj_j p t hpt
    have hcyc : let a := rotV N r p; let b := rotV N r q; let c := rotV N r t
        (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
      have := hpq.1; have := hqt.1
      dsimp; rw [hval p hpN, hval q hqN, hval t htN]; split_ifs <;> omega
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩)
    · intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    · rcases hcyc with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
      · exact ⟨rotV N r p, rotV N r q, rotV N r t, by ext; simp,
          h1.elim id fun h => absurd h.1 (by omega),
          h2.elim id fun h => absurd h.1 (by omega),
          h3.elim id fun h => absurd h.1 (by omega)⟩
      · exact ⟨rotV N r q, rotV N r t, rotV N r p, by ext; simp; tauto,
          h2.elim id fun h => absurd h.1 (by omega),
          h3.elim (fun h => absurd h.1 (by omega)) id,
          h1.elim (fun h => absurd h.1 (by omega)) id⟩
      · exact ⟨rotV N r t, rotV N r p, rotV N r q, by ext; simp; tauto,
          h3.elim (fun h => absurd h.1 (by omega)) id,
          h1.elim id fun h => absurd h.1 (by omega),
          h2.elim (fun h => absurd h.1 (by omega)) id⟩
  · obtain ⟨hpow, p, q, t, w, rfl, hpq, hqt, htw, hpw, hpt, hqw⟩ := Finset.mem_filter.1 hq
    have hpN : p < N := by have := hpq.1; have := hqt.1; have := htw.1; have := htw.2.1; omega
    have hqN : q < N := by have := hqt.1; have := htw.1; have := htw.2.1; omega
    have htN : t < N := by have := htw.1; have := htw.2.1; omega
    have hwN : w < N := htw.2.1
    have h1 := hadj_j p q hpq; have h2 := hadj_j q t hqt
    have h3 := hadj_j t w htw; have h4 := hadj_j p w hpw
    have hn1 := hnot_mem p t (by have := hpq.1; have := hqt.1; omega) htN hpt
    have hn2 := hnot_mem q w (by have := hqt.1; have := htw.1; omega) hwN hqw
    have hcyc : let a := rotV N r p; let b := rotV N r q; let c := rotV N r t; let d := rotV N r w
        (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
        (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
      have := hpq.1; have := hqt.1; have := htw.1
      dsimp; rw [hval p hpN, hval q hqN, hval t htN, hval w hwN]; split_ifs <;> omega
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩)
    · intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    · rcases hcyc with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
      · exact ⟨rotV N r p, rotV N r q, rotV N r t, rotV N r w, by ext; simp,
          h1.elim id fun h => absurd h.1 (by omega),
          h2.elim id fun h => absurd h.1 (by omega),
          h3.elim id fun h => absurd h.1 (by omega),
          h4.elim id fun h => absurd h.1 (by omega),
          by rwa [normE_of_lt (by omega)] at hn1, by rwa [normE_of_lt (by omega)] at hn2⟩
      · exact ⟨rotV N r q, rotV N r t, rotV N r w, rotV N r p, by ext; simp; tauto,
          h2.elim id fun h => absurd h.1 (by omega),
          h3.elim id fun h => absurd h.1 (by omega),
          h4.elim (fun h => absurd h.1 (by omega)) id,
          h1.elim (fun h => absurd h.1 (by omega)) id,
          by rwa [normE_of_lt (by omega)] at hn2, by rwa [normE_symm, normE_of_lt (by omega)] at hn1⟩
      · exact ⟨rotV N r t, rotV N r w, rotV N r p, rotV N r q, by ext; simp; tauto,
          h3.elim id fun h => absurd h.1 (by omega),
          h4.elim (fun h => absurd h.1 (by omega)) id,
          h1.elim id fun h => absurd h.1 (by omega),
          h2.elim (fun h => absurd h.1 (by omega)) id,
          by rwa [normE_symm, normE_of_lt (by omega)] at hn1, by rwa [normE_symm, normE_of_lt (by omega)] at hn2⟩
      · exact ⟨rotV N r w, rotV N r p, rotV N r q, rotV N r t, by ext; simp; tauto,
          h4.elim (fun h => absurd h.1 (by omega)) id,
          h1.elim id fun h => absurd h.1 (by omega),
          h2.elim id fun h => absurd h.1 (by omega),
          h3.elim (fun h => absurd h.1 (by omega)) id,
          by rwa [normE_symm, normE_of_lt (by omega)] at hn2, by rwa [normE_of_lt (by omega)] at hn1⟩

private lemma card_tri {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ} (hS : S ∈ triangles N D) : S.card = 3 := by
  obtain ⟨_, p, q, t, rfl, hpq, hqt, _⟩ := Finset.mem_filter.1 hS
  have := hpq.1; have := hqt.1
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

private lemma card_quad {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ} (hS : S ∈ quads N D) : S.card = 4 := by
  obtain ⟨_, p, q, t, w, rfl, hpq, hqt, htw, _, _, _⟩ := Finset.mem_filter.1 hS
  have := hpq.1; have := hqt.1; have := htw.1
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

private lemma tower_pieces_pairwise {N n r : ℕ} {D : Finset (ℕ × ℕ)} {u v : ℕ → ℕ}
    (htri : ({r, u 0, v 0} : Finset ℕ) ∈ triangles N D)
    (hquad : ∀ i < n, ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ∈ quads N D)
    (hcard_S : (insert ({r, u 0, v 0} : Finset ℕ)
      ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))).card = n + 1) :
    let pc : ℕ → Finset ℕ := fun k =>
      if k = 0 then {r, u 0, v 0} else {u (k - 1), u k, v k, v (k - 1)}
    (∀ k ≤ n, pc k ∈ triangles N D ∪ quads N D) ∧
    (∀ i ≤ n, ∀ j ≤ n, pc i = pc j → i = j) := by
  intro pc
  have hmem : ∀ k ≤ n, pc k ∈ triangles N D ∪ quads N D := by
    intro k hk; cases k with
    | zero => exact Finset.mem_union_left _ htri
    | succ m => exact Finset.mem_union_right _ (hquad m (by omega))
  have hnot_tri : ({r, u 0, v 0} : Finset ℕ) ∉ (Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) := by
    intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
    have h3 := card_tri htri; have h4 := card_quad (hquad i (Finset.mem_range.1 hi)); rw [heq] at h4; omega
  have hcard_img : ((Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))).card = n := by
    rw [Finset.card_insert_of_notMem hnot_tri] at hcard_S; omega
  have hinj_q : Set.InjOn (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) (Finset.range n : Set ℕ) :=
    Finset.injOn_of_card_image_eq (by rw [Finset.card_range, hcard_img])
  refine ⟨hmem, ?_⟩
  intro i hi j hj hij
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' =>
      exfalso; have h3 := card_tri htri; have h4 := card_quad (hquad j' (by omega))
      change ({r, u 0, v 0} : Finset ℕ) = {u j', u (j' + 1), v (j' + 1), v j'} at hij
      rw [hij] at h3; omega
  | succ i' =>
    cases j with
    | zero =>
      exfalso; have h3 := card_tri htri; have h4 := card_quad (hquad i' (by omega))
      change ({u i', u (i' + 1), v (i' + 1), v i'} : Finset ℕ) = {r, u 0, v 0} at hij
      rw [hij] at h4; omega
    | succ j' =>
      have := hinj_q (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) hij
      omega

private lemma normE_mem_D_of_two_pieces {N : ℕ} {D : Finset (ℕ × ℕ)} (hN : 3 ≤ N) (hD : IsNoncrossing N D)
    {x y : ℕ} (hadj : Adj N D x y) {S1 S2 : Finset ℕ}
    (h1 : S1 ∈ triangles N D ∪ quads N D) (h2 : S2 ∈ triangles N D ∪ quads N D)
    (hne : S1 ≠ S2) (hx1 : x ∈ S1) (hy1 : y ∈ S1) (hx2 : x ∈ S2) (hy2 : y ∈ S2) :
    normE x y ∈ D := by
  have hjoin : Joined N D (min x y) (max x y) := by
    rcases hadj with h | h
    · rwa [min_eq_left h.1.le, max_eq_right h.1.le]
    · rwa [min_eq_right h.1.le, max_eq_left h.1.le]
  rcases hjoin.2.2 with hs | ⟨h0, hN'⟩ | hm
  · exfalso; apply hne
    refine side_at_most_one hN hD (Or.inl ⟨by have := hjoin.1; have := hjoin.2.1; omega, hs, hjoin.2.1⟩) h1 h2 ?_ ?_ ?_ ?_
    · rcases min_choice x y with h | h <;> rw [h] <;> assumption
    · rcases max_choice x y with h | h <;> rw [h] <;> assumption
    · rcases min_choice x y with h | h <;> rw [h] <;> assumption
    · rcases max_choice x y with h | h <;> rw [h] <;> assumption
  · exfalso; apply hne
    refine side_at_most_one hN hD (u := 0) (v := N - 1) (Or.inr ⟨rfl, by omega⟩) h1 h2 ?_ ?_ ?_ ?_
    · rcases min_choice x y with h | h <;> rw [← h0, h] <;> assumption
    · rcases max_choice x y with h | h <;> rw [show N - 1 = max x y by omega, h] <;> assumption
    · rcases min_choice x y with h | h <;> rw [← h0, h] <;> assumption
    · rcases max_choice x y with h | h <;> rw [show N - 1 = max x y by omega, h] <;> assumption
  · exact hm

private lemma isFriezeOf_rot {N r : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hN : 3 ≤ N) (hD : IsNoncrossing N D) (hf : IsFriezeOf N D f) :
    IsFriezeOf N (rotD N r D) (rotF N r f) := by
  let s := N - r % N
  have hrm : r % N < N := Nat.mod_lt r (by omega)
  have hval : ∀ t, t < N → rotV N s t = if t + s % N < N then t + s % N else t + s % N - N := by
    intro t ht; have hs := Nat.mod_lt s (by omega : 0 < N)
    dsimp [rotV]; rw [← Nat.add_mod_mod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact (Nat.mod_eq_sub_mod (le_of_not_gt h)).trans (Nat.mod_eq_of_lt (by omega))
  have hback_adj : ∀ i j, Joined N (rotD N r D) i j → Adj N D (rotV N s i) (rotV N s j) := by
    intro i j hj
    have hi : i < N := by have := hj.1; have := hj.2.1; omega
    have hj' : j < N := hj.2.1
    refine (joined_rot (r := r) hD (Nat.mod_lt _ (by omega : 0 < N)) (Nat.mod_lt _ (by omega : 0 < N))).2 ?_
    change Adj N (rotD N r D) (rotV N r (rotV N (N - r % N) i)) (rotV N r (rotV N (N - r % N) j))
    rw [rotV_inv_left hi, rotV_inv_left hj']; exact Or.inl hj
  have hnot_mem_lt : ∀ i j, i < j → j < N → (i, j) ∉ rotD N r D →
      normE (rotV N s i) (rotV N s j) ∉ D := by
    intro i j hij hj hnot hm
    apply hnot
    have h1 : rotE N r (normE (rotV N s i) (rotV N s j)) ∈ rotD N r D := Finset.mem_image_of_mem (rotE N r) hm
    have hne : rotV N s i ≠ rotV N s j := fun he => by
      have := rotV_inj (r := s) (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hj) he; omega
    have heq : rotE N r (normE (rotV N s i) (rotV N s j)) = (i, j) := by
      dsimp [rotE]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [normE_of_lt hlt]; dsimp; dsimp only [s]
        rw [rotV_inv_left (by omega), rotV_inv_left hj, normE_of_lt hij]
      · have hn : normE (rotV N s i) (rotV N s j) = (rotV N s j, rotV N s i) := by
          rw [normE_symm, normE_of_lt hgt]
        rw [hn]; dsimp; dsimp only [s]
        rw [rotV_inv_left hj, rotV_inv_left (by omega), normE_symm, normE_of_lt hij]
    rwa [heq] at h1
  have hcyc4 : ∀ p q u v, p < N → q < N → u < N → v < N → p < q → q < u → u < v →
      let p' := rotV N s p; let q' := rotV N s q; let u' := rotV N s u; let v' := rotV N s v
      (p' < q' ∧ q' < u' ∧ u' < v') ∨ (q' < u' ∧ u' < v' ∧ v' < p') ∨
      (u' < v' ∧ v' < p' ∧ p' < q') ∨ (v' < p' ∧ p' < q' ∧ q' < u') := by
    intro p q u v hp hq hu hv hpq hqu huv
    dsimp only; rw [hval p hp, hval q hq, hval u hu, hval v hv]
    by_cases d : v + s % N < N
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos d]; exact Or.inl (by omega)
    · by_cases c : u + s % N < N
      · rw [if_pos (by omega), if_pos (by omega), if_pos c, if_neg d]; exact Or.inr (Or.inr (Or.inr (by omega)))
      · by_cases b : q + s % N < N
        · rw [if_pos (by omega), if_pos b, if_neg c, if_neg d]; exact Or.inr (Or.inr (by omega))
        · by_cases a : p + s % N < N
          · rw [if_pos a, if_neg b, if_neg c, if_neg d]; exact Or.inr (Or.inl (by omega))
          · rw [if_neg a, if_neg b, if_neg c, if_neg d]; exact Or.inl (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj
    dsimp [rotF]
    rcases hback_adj i j hj with h1 | h2
    · rw [if_pos h1.1]; exact hf.1 _ _ h1
    · have hlt2 := h2.1; dsimp only [s] at hlt2; rw [if_neg (by omega)]; exact hf.1 _ _ h2
  · intro a b c d ⟨hab, hbc, hcd, had, hac, hbd⟩
    have haN : a < N := by have := hab.1; have := hbc.1; have := hcd.1; have := hcd.2.1; omega
    have hbN : b < N := by have := hbc.1; have := hcd.1; have := hcd.2.1; omega
    have hcN : c < N := by have := hcd.1; have := hcd.2.1; omega
    have hdN : d < N := hcd.2.1
    have h1 := hback_adj a b hab; have h2 := hback_adj b c hbc
    have h3 := hback_adj c d hcd; have h4 := hback_adj a d had
    have hn1 := hnot_mem_lt a c (by have := hab.1; have := hbc.1; omega) hcN hac
    have hn2 := hnot_mem_lt b d (by have := hbc.1; have := hcd.1; omega) hdN hbd
    change (if rotV N s a < rotV N s c then f (rotV N s a) (rotV N s c) else f (rotV N s c) (rotV N s a)) = _ ∧
      (if rotV N s b < rotV N s d then f (rotV N s b) (rotV N s d) else f (rotV N s d) (rotV N s b)) = _
    rcases hcyc4 a b c d haN hbN hcN hdN hab.1 hbc.1 hcd.1 with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
    · have hq : IsQuad N D (rotV N s a) (rotV N s b) (rotV N s c) (rotV N s d) :=
        ⟨h1.elim id fun h => absurd h.1 (by omega), h2.elim id fun h => absurd h.1 (by omega),
         h3.elim id fun h => absurd h.1 (by omega), h4.elim id fun h => absurd h.1 (by omega),
         by rwa [normE_of_lt (by omega)] at hn1, by rwa [normE_of_lt (by omega)] at hn2⟩
      rw [if_pos (show rotV N s a < rotV N s c by omega), if_pos (show rotV N s b < rotV N s d by omega)]; exact hf.2.1 _ _ _ _ hq
    · have hq : IsQuad N D (rotV N s b) (rotV N s c) (rotV N s d) (rotV N s a) :=
        ⟨h2.elim id fun h => absurd h.1 (by omega), h3.elim id fun h => absurd h.1 (by omega),
         h4.elim (fun h => absurd h.1 (by omega)) id, h1.elim (fun h => absurd h.1 (by omega)) id,
         by rwa [normE_of_lt (by omega)] at hn2, by rwa [normE_symm, normE_of_lt (by omega)] at hn1⟩
      rw [if_neg (show ¬ rotV N s a < rotV N s c by omega), if_pos (show rotV N s b < rotV N s d by omega)]
      have ⟨hx, hy⟩ := hf.2.1 _ _ _ _ hq; exact ⟨hy, hx⟩
    · have hq : IsQuad N D (rotV N s c) (rotV N s d) (rotV N s a) (rotV N s b) :=
        ⟨h3.elim id fun h => absurd h.1 (by omega), h4.elim (fun h => absurd h.1 (by omega)) id,
         h1.elim id fun h => absurd h.1 (by omega), h2.elim (fun h => absurd h.1 (by omega)) id,
         by rwa [normE_symm, normE_of_lt (by omega)] at hn1, by rwa [normE_symm, normE_of_lt (by omega)] at hn2⟩
      rw [if_neg (show ¬ rotV N s a < rotV N s c by omega), if_neg (show ¬ rotV N s b < rotV N s d by omega)]; exact hf.2.1 _ _ _ _ hq
    · have hq : IsQuad N D (rotV N s d) (rotV N s a) (rotV N s b) (rotV N s c) :=
        ⟨h4.elim (fun h => absurd h.1 (by omega)) id, h1.elim id fun h => absurd h.1 (by omega),
         h2.elim id fun h => absurd h.1 (by omega), h3.elim (fun h => absurd h.1 (by omega)) id,
         by rwa [normE_symm, normE_of_lt (by omega)] at hn2, by rwa [normE_of_lt (by omega)] at hn1⟩
      rw [if_pos (show rotV N s a < rotV N s c by omega), if_neg (show ¬ rotV N s b < rotV N s d by omega)]
      have ⟨hx, hy⟩ := hf.2.1 _ _ _ _ hq; exact ⟨hy, hx⟩
  · intro i k j l hik hkj hjl hlN
    have hiN : i < N := by omega
    have hkN : k < N := by omega
    have hjN : j < N := by omega
    have hlim : rotV N s i < N ∧ rotV N s k < N ∧ rotV N s j < N ∧ rotV N s l < N :=
      ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    change (if rotV N s i < rotV N s j then f (rotV N s i) (rotV N s j) else f (rotV N s j) (rotV N s i)) *
      (if rotV N s k < rotV N s l then f (rotV N s k) (rotV N s l) else f (rotV N s l) (rotV N s k)) =
      (if rotV N s i < rotV N s k then f (rotV N s i) (rotV N s k) else f (rotV N s k) (rotV N s i)) *
      (if rotV N s j < rotV N s l then f (rotV N s j) (rotV N s l) else f (rotV N s l) (rotV N s j)) +
      (if rotV N s i < rotV N s l then f (rotV N s i) (rotV N s l) else f (rotV N s l) (rotV N s i)) *
      (if rotV N s k < rotV N s j then f (rotV N s k) (rotV N s j) else f (rotV N s j) (rotV N s k))
    rcases hcyc4 i k j l hiN hkN hjN hlN hik hkj hjl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos (by omega : rotV N s i < rotV N s j), if_pos (by omega : rotV N s k < rotV N s l),
        if_pos h1, if_pos h2, if_pos (by omega : rotV N s i < rotV N s l), if_pos h3]
      exact hf.2.2 _ _ _ _ h1 h2 h3 hlim.2.2.2
    · rw [if_neg (by omega : ¬ rotV N s i < rotV N s j), if_pos (by omega : rotV N s k < rotV N s l),
        if_neg (by omega : ¬ rotV N s i < rotV N s k), if_pos (by omega : rotV N s j < rotV N s l),
        if_neg (by omega : ¬ rotV N s i < rotV N s l), if_pos h1]
      have hp := hf.2.2 _ _ _ _ h1 h2 h3 hlim.1
      calc f (rotV N s j) (rotV N s i) * f (rotV N s k) (rotV N s l)
          = f (rotV N s k) (rotV N s l) * f (rotV N s j) (rotV N s i) := mul_comm _ _
        _ = f (rotV N s k) (rotV N s j) * f (rotV N s l) (rotV N s i) +
            f (rotV N s k) (rotV N s i) * f (rotV N s j) (rotV N s l) := hp
        _ = _ := by ring
    · rw [if_neg (by omega : ¬ rotV N s i < rotV N s j), if_neg (by omega : ¬ rotV N s k < rotV N s l),
        if_pos (by omega : rotV N s i < rotV N s k), if_pos (by omega : rotV N s j < rotV N s l),
        if_neg (by omega : ¬ rotV N s i < rotV N s l), if_neg (by omega : ¬ rotV N s k < rotV N s j)]
      have hp := hf.2.2 _ _ _ _ h1 h2 h3 hlim.2.1
      calc f (rotV N s j) (rotV N s i) * f (rotV N s l) (rotV N s k)
          = f (rotV N s j) (rotV N s l) * f (rotV N s i) (rotV N s k) +
            f (rotV N s j) (rotV N s k) * f (rotV N s l) (rotV N s i) := hp
        _ = _ := by ring
    · rw [if_pos (by omega : rotV N s i < rotV N s j), if_neg (by omega : ¬ rotV N s k < rotV N s l),
        if_pos (by omega : rotV N s i < rotV N s k), if_neg (by omega : ¬ rotV N s j < rotV N s l),
        if_neg (by omega : ¬ rotV N s i < rotV N s l), if_pos (by omega : rotV N s k < rotV N s j)]
      have hp := hf.2.2 _ _ _ _ h1 h2 h3 hlim.2.2.1
      calc f (rotV N s i) (rotV N s j) * f (rotV N s l) (rotV N s k)
          = f (rotV N s l) (rotV N s k) * f (rotV N s i) (rotV N s j) := mul_comm _ _
        _ = f (rotV N s l) (rotV N s i) * f (rotV N s k) (rotV N s j) +
            f (rotV N s l) (rotV N s j) * f (rotV N s i) (rotV N s k) := hp
        _ = _ := by ring

private lemma single_tower_unitary {N : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hN : 3 ≤ N) (hD : IsDissection N D) (hf : IsFriezeOf N D f)
    {n r : ℕ} {u v : ℕ → ℕ}
    (htri : ({r, u 0, v 0} : Finset ℕ) ∈ triangles N D)
    (hquad : ∀ i < n, ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ∈ quads N D ∧
      Adj N D (u i) (u (i + 1)) ∧ Adj N D (v i) (v (i + 1)) ∧
      Adj N D (u i) (v i) ∧ Adj N D (u (i + 1)) (v (i + 1)))
    (hcard_S : (insert ({r, u 0, v 0} : Finset ℕ)
      ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))).card = n + 1)
    (hN_eq : N = 2 * n + 3) : IsUnitary N f := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨∅, ⟨by simp, by simp⟩, by simp; omega, by simp⟩
  have htr_lt : ∀ x ∈ ({r, u 0, v 0} : Finset ℕ), x < N := fun x hx =>
    Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 htri).1 hx)
  have hr_lt : r < N := htr_lt r (by simp)
  have hq_lt : ∀ i < n, u i < N ∧ u (i + 1) < N ∧ v i < N ∧ v (i + 1) < N := by
    intro i hi; have hpow := Finset.mem_powerset.1 (Finset.mem_filter.1 (hquad i hi).1).1
    exact ⟨Finset.mem_range.1 (hpow (by simp)), Finset.mem_range.1 (hpow (by simp)),
           Finset.mem_range.1 (hpow (by simp)), Finset.mem_range.1 (hpow (by simp))⟩
  have ⟨hpc_mem, hpc_inj⟩ := tower_pieces_pairwise htri (fun i hi => (hquad i hi).1) hcard_S
  let pc : ℕ → Finset ℕ := fun k => if k = 0 then {r, u 0, v 0} else {u (k - 1), u k, v k, v (k - 1)}
  let s := N - r
  let D' := rotD N s D
  let f' := rotF N s f
  have hD'_nc : IsNoncrossing N D' := rotD_isNoncrossing hD.1
  have hf' : IsFriezeOf N D' f' := isFriezeOf_rot hN hD.1 hf
  have hrot_r : rotV N s r = 0 := by dsimp [rotV, s]; rw [show r + (N - r) = N by omega, Nat.mod_self]
  let u' : ℕ → ℕ := fun i => rotV N s (u i)
  let v' : ℕ → ℕ := fun i => rotV N s (v i)
  have hpc'_mem : ∀ k ≤ n, (pc k).image (rotV N s) ∈ triangles N D' ∪ quads N D' :=
    fun k hk => piece_rot hN hD.1 (hpc_mem k hk)
  have hpc'_inj : ∀ i ≤ n, ∀ j ≤ n, (pc i).image (rotV N s) = (pc j).image (rotV N s) → i = j := by
    intro i hi j hj hij
    refine hpc_inj i hi j hj ?_
    ext x; have hsub : ∀ k ≤ n, ∀ y ∈ pc k, y < N := fun k hk y hy => by
      rcases Finset.mem_union.1 (hpc_mem k hk) with ht | hq
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1 hy)
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hq).1 hy)
    constructor
    · intro hx; have := hij ▸ Finset.mem_image_of_mem (rotV N s) hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 this
      rwa [rotV_inj (hsub j hj y hy) (hsub i hi x hx) heq] at hy
    · intro hx; have := hij.symm ▸ Finset.mem_image_of_mem (rotV N s) hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 this
      rwa [rotV_inj (hsub i hi y hy) (hsub j hj x hx) heq] at hy
  let a' : ℕ → ℕ := fun i => if u' 0 < v' 0 then u' i else v' i
  let b' : ℕ → ℕ := fun i => if u' 0 < v' 0 then v' i else u' i
  have hpc_ab : ∀ k ≤ n, (k = 0 → (0 ∈ (pc k).image (rotV N s) ∧ a' k ∈ (pc k).image (rotV N s) ∧ b' k ∈ (pc k).image (rotV N s))) ∧
      (∀ i < n, k = i + 1 → a' i ∈ (pc k).image (rotV N s) ∧ b' i ∈ (pc k).image (rotV N s) ∧
        a' (i + 1) ∈ (pc k).image (rotV N s) ∧ b' (i + 1) ∈ (pc k).image (rotV N s)) := by
    intro k hk; constructor
    · rintro rfl; dsimp [pc, a', b', u', v']; rw [← hrot_r]; split_ifs <;>
        exact ⟨Finset.mem_image_of_mem _ (by simp), Finset.mem_image_of_mem _ (by simp), Finset.mem_image_of_mem _ (by simp)⟩
    · intro i hi rfl; dsimp [pc, a', b', u', v']
      -- already simplified
      split_ifs <;> exact ⟨Finset.mem_image_of_mem _ (by simp), Finset.mem_image_of_mem _ (by simp),
        Finset.mem_image_of_mem _ (by simp), Finset.mem_image_of_mem _ (by simp)⟩
  have hadj_a : ∀ i < n, Adj N D' (a' i) (a' (i + 1)) := by
    intro i hi; dsimp [a', u', v']; split_ifs
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).1 (hq_lt i hi).2.1).1 (hquad i hi).2.1
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).2.2.1 (hq_lt i hi).2.2.2).1 (hquad i hi).2.2.1
  have hadj_b : ∀ i < n, Adj N D' (b' i) (b' (i + 1)) := by
    intro i hi; dsimp [b', u', v']; split_ifs
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).2.2.1 (hq_lt i hi).2.2.2).1 (hquad i hi).2.2.1
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).1 (hq_lt i hi).2.1).1 (hquad i hi).2.1
  have hadj_ab : ∀ i < n, Adj N D' (a' i) (b' i) := by
    intro i hi; dsimp [a', b', u', v']; split_ifs
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).1 (hq_lt i hi).2.2.1).1 (hquad i hi).2.2.2.1
    · exact (joined_rot (r := s) hD.1 (hq_lt i hi).2.2.1 (hq_lt i hi).1).1 (hquad i hi).2.2.2.1.symm
  have hint_mem : ∀ i < n, normE (a' i) (b' i) ∈ D' := fun i hi =>
    normE_mem_D_of_two_pieces hN hD'_nc (hadj_ab i hi) (hpc'_mem i (by omega)) (hpc'_mem (i + 1) (by omega))
      (fun he => by have := hpc'_inj i (by omega) (i + 1) (by omega) he; omega)
      (by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1)
      (by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2)
      ((hpc_ab (i + 1) (by omega)).2 i hi rfl).1
      ((hpc_ab (i + 1) (by omega)).2 i hi rfl).2.1
  have hint_inj : Set.InjOn (fun i => normE (a' i) (b' i)) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm hj' hi' (Ne.symm hne) (by omega)
    have hmem_e : normE (a' i) (b' i) ∈ D' := hint_mem i hi'
    have htri3 := diag_at_most_two hN hD'_nc hmem_e
      (hpc'_mem i (by omega)) (hpc'_mem (i + 1) (by omega)) (hpc'_mem (j + 1) (by omega))
      (by
        have hax : a' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
        have hbx : b' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
        rcases min_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
      (by
        have hax : a' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
        have hbx : b' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
        rcases max_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
      (by
        have hax := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).1
        have hbx := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).2.1
        rcases min_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
      (by
        have hax := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).1
        have hbx := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).2.1
        rcases max_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
      (by
        change (normE (a' i) (b' i)).1 ∈ _; rw [show normE (a' i) (b' i) = normE (a' j) (b' j) from hij]
        have hax := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).1
        have hbx := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).2.1
        rcases min_choice (a' j) (b' j) with h | h <;> rw [show (normE (a' j) (b' j)).1 = min (a' j) (b' j) from rfl, h] <;> assumption)
      (by
        change (normE (a' i) (b' i)).2 ∈ _; rw [show normE (a' i) (b' i) = normE (a' j) (b' j) from hij]
        have hax := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).1
        have hbx := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).2.1
        rcases max_choice (a' j) (b' j) with h | h <;> rw [show (normE (a' j) (b' j)).2 = max (a' j) (b' j) from rfl, h] <;> assumption)
    rcases htri3 with he | he | he
    · have := hpc'_inj i (by omega) (i + 1) (by omega) he; omega
    · have := hpc'_inj i (by omega) (j + 1) (by omega) he; omega
    · have := hpc'_inj (i + 1) (by omega) (j + 1) (by omega) he; omega
  have hcard_D' : D'.card = n := by
    have hpc := card_pieces_ge_of_nonempty hN hD.1 hD.2
    have htp : 1 ≤ (triangles N D).card := Finset.card_pos.2 ⟨_, htri⟩
    have hqp : n ≤ (quads N D).card := by
      have hnot_tri : ({r, u 0, v 0} : Finset ℕ) ∉ (Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) := by
        intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
        have h3 := card_tri htri; have h4 := card_quad (hquad i (Finset.mem_range.1 hi)).1; rw [heq] at h4; omega
      have hci : ((Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))).card = n := by
        rw [Finset.card_insert_of_notMem hnot_tri] at hcard_S; omega
      exact hci ▸ Finset.card_le_card fun Q hQ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ; exact (hquad i (Finset.mem_range.1 hi)).1
    have hD_n : D.card = n := by have := hD.2; omega
    rw [show D' = D.image (rotE N s) from rfl, Finset.card_image_of_injOn]
    · exact hD_n
    · intro x hx y hy hxy
      have dx := hD.1.1 x hx; have dy := hD.1.1 y hy; dsimp [IsDiagonal] at dx dy
      have h := congrArg (rotE N (N - s % N)) hxy
      rwa [rotE_cancel (by omega) dx.2.1, rotE_cancel (by omega) dy.2.1] at h
  have hD'_eq : D' = (Finset.range n).image fun i => normE (a' i) (b' i) := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he; exact hint_mem i (Finset.mem_range.1 hi)
    · rw [Finset.card_image_of_injOn hint_inj, Finset.card_range, hcard_D']
  -- Helper: any edge {x, y} belonging to piece k that is NOT equal to normE (a' i) (b' i) for i < n cannot be in D'!
  have hnot_D_of_piece : ∀ {k x y : ℕ}, k ≤ n → x ∈ (pc k).image (rotV N s) → y ∈ (pc k).image (rotV N s) →
      (∀ i < n, (k = i ∨ k = i + 1) → normE x y ≠ normE (a' i) (b' i)) →
      normE x y ∉ D' := by
    intro k x y hk hx hy hne2 hm
    rw [hD'_eq] at hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
    have hi' := Finset.mem_range.1 hi
    by_cases hki : k = i ∨ k = i + 1
    · exact hne2 i hi' hki heq.symm
    · push_neg at hki
      have htri3 := diag_at_most_two hN hD'_nc (hint_mem i hi')
        (hpc'_mem k hk) (hpc'_mem i (by omega)) (hpc'_mem (i + 1) (by omega))
        (by change (normE (a' i) (b' i)).1 ∈ _; rw [show normE (a' i) (b' i) = normE x y from heq]; rcases min_choice x y with h | h <;> rw [show (normE x y).1 = min x y from rfl, h] <;> assumption)
        (by change (normE (a' i) (b' i)).2 ∈ _; rw [show normE (a' i) (b' i) = normE x y from heq]; rcases max_choice x y with h | h <;> rw [show (normE x y).2 = max x y from rfl, h] <;> assumption)
        (by
          have ha : a' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
          have hb : b' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
          rcases min_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
        (by
          have ha : a' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
          have hb : b' i ∈ (pc i).image (rotV N s) := by cases i with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
          rcases max_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
        (by
          have ha := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).1
          have hb := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).2.1
          rcases min_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
        (by
          have ha := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).1
          have hb := ((hpc_ab (i + 1) (by omega)).2 i hi' rfl).2.1
          rcases max_choice (a' i) (b' i) with h | h <;> rw [h] <;> assumption)
      rcases htri3 with he | he | he
      · exact hki.1 (hpc'_inj k hk i (by omega) he)
      · exact hki.2 (hpc'_inj k hk (i + 1) (by omega) he)
      · have := hpc'_inj i (by omega) (i + 1) (by omega) he; omega
  -- Helper: four distinct vertices of quad k
  have h4_dist : ∀ i < n, a' i ≠ a' (i + 1) ∧ a' i ≠ b' (i + 1) ∧ a' i ≠ b' i ∧
      a' (i + 1) ≠ b' (i + 1) ∧ a' (i + 1) ≠ b' i ∧ b' (i + 1) ≠ b' i := by
    intro i hi
    have h4 : ((pc (i + 1)).image (rotV N s)).card = 4 := by
      have hq4 := card_quad (hquad i hi).1
      rw [Finset.card_image_of_injOn]
      · simpa [pc] using hq4
      · intro x hx y hy hxy
        have hlt' : ∀ z ∈ pc (i + 1), z < N := fun z hz =>
          Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (hquad i hi).1).1 (by simpa [pc] using hz))
        exact rotV_inj (hlt' x hx) (hlt' y hy) hxy
    have hset : (pc (i + 1)).image (rotV N s) = {a' i, a' (i + 1), b' (i + 1), b' i} := by
      dsimp [pc, a', b', u', v']
      by_cases h : rotV N s (u 0) < rotV N s (v 0) <;> simp only [h, ↓reduceIte] <;> ext x <;> simp <;> tauto
    rw [hset] at h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h4
    · have : ({a' (i + 1), a' (i + 1), b' (i + 1), b' i} : Finset ℕ).card ≤ 3 := by
        rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_three
      omega
    · have : ({b' (i + 1), a' (i + 1), b' (i + 1), b' i} : Finset ℕ).card ≤ 3 := by
        have : ({b' (i + 1), a' (i + 1), b' (i + 1), b' i} : Finset ℕ) = {a' (i + 1), b' (i + 1), b' i} := by ext; simp
        rw [this]; exact Finset.card_le_three
      omega
    · have : ({b' i, a' (i + 1), b' (i + 1), b' i} : Finset ℕ).card ≤ 3 := by
        have : ({b' i, a' (i + 1), b' (i + 1), b' i} : Finset ℕ) = {a' (i + 1), b' (i + 1), b' i} := by ext; simp
        rw [this]; exact Finset.card_le_three
      omega
    · have : ({a' i, b' (i + 1), b' (i + 1), b' i} : Finset ℕ).card ≤ 3 := by
        have : ({a' i, b' (i + 1), b' (i + 1), b' i} : Finset ℕ) = {a' i, b' (i + 1), b' i} := by ext; simp
        rw [this]; exact Finset.card_le_three
      omega
    · have : ({a' i, b' i, b' (i + 1), b' i} : Finset ℕ).card ≤ 3 := by
        have : ({a' i, b' i, b' (i + 1), b' i} : Finset ℕ) = {a' i, b' (i + 1), b' i} := by ext; simp
        rw [this]; exact Finset.card_le_three
      omega
    · have : ({a' i, a' (i + 1), b' i, b' i} : Finset ℕ).card ≤ 3 := by
        have : ({a' i, a' (i + 1), b' i, b' i} : Finset ℕ) = {a' i, a' (i + 1), b' i} := by ext; simp
        rw [this]; exact Finset.card_le_three
      omega
  have hside_of_not_D : ∀ {x y : ℕ}, Adj N D' x y → normE x y ∉ D' →
      (max x y = min x y + 1) ∨ (min x y = 0 ∧ max x y = N - 1) := by
    intro x y hadj hnot
    have hj : Joined N D' (min x y) (max x y) := by
      rcases hadj with h | h
      · rwa [min_eq_left h.1.le, max_eq_right h.1.le]
      · rwa [min_eq_right h.1.le, max_eq_left h.1.le]
    rcases hj.2.2 with hs | ⟨h0, hN'⟩ | hm
    · exact Or.inl hs
    · exact Or.inr ⟨h0, by omega⟩
    · exact absurd hm hnot
  -- Base: a' 0 = 1 and b' 0 = N - 1!
  have hab0 : a' 0 = 1 ∧ b' 0 = N - 1 := by
    have htri3 : ((pc 0).image (rotV N s)).card = 3 := by
      rw [Finset.card_image_of_injOn]
      · exact card_tri htri
      · intro x hx y hy hxy
        exact rotV_inj (htr_lt x (by simpa [pc] using hx)) (htr_lt y (by simpa [pc] using hy)) hxy
    have hset : (pc 0).image (rotV N s) = {0, a' 0, b' 0} := by
      dsimp [pc, a', b', u', v']
      by_cases h : rotV N s (u 0) < rotV N s (v 0) <;> simp only [h, ↓reduceIte] <;> ext x <;> simp [hrot_r] <;> tauto
    rw [hset] at htri3
    have h0a_ne : 0 ≠ a' 0 := by
      intro h; rw [← h] at htri3
      have : ({0, 0, b' 0} : Finset ℕ).card ≤ 2 := by
        have : ({0, 0, b' 0} : Finset ℕ) = {0, b' 0} := by ext; simp
        rw [this]; exact Finset.card_le_two
      omega
    have h0b_ne : 0 ≠ b' 0 := by
      intro h; rw [← h] at htri3
      have : ({0, a' 0, 0} : Finset ℕ).card ≤ 2 := by
        have : ({0, a' 0, 0} : Finset ℕ) = {0, a' 0} := by ext; simp; tauto
        rw [this]; exact Finset.card_le_two
      omega
    have hab_ne : a' 0 ≠ b' 0 := by
      intro h; rw [h] at htri3
      have : ({0, b' 0, b' 0} : Finset ℕ).card ≤ 2 := by
        have : ({0, b' 0, b' 0} : Finset ℕ) = {0, b' 0} := by ext; simp
        rw [this]; exact Finset.card_le_two
      omega
    have hlt0 : a' 0 < b' 0 := by
      have huv_ne : u' 0 ≠ v' 0 := fun h => hab_ne (by dsimp [a', b']; split_ifs <;> simp [h])
      dsimp [a', b']; split_ifs with h <;> omega
    have hru_ne : r ≠ u 0 := fun h => by
      have heq0 : u' 0 = 0 := by dsimp [u']; rw [← h, hrot_r]
      dsimp [a', b'] at h0a_ne h0b_ne; split_ifs at h0a_ne h0b_ne <;> exact absurd heq0.symm (by assumption)
    have hrv_ne : r ≠ v 0 := fun h => by
      have heq0 : v' 0 = 0 := by dsimp [v']; rw [← h, hrot_r]
      dsimp [a', b'] at h0a_ne h0b_ne; split_ifs at h0a_ne h0b_ne <;> exact absurd heq0.symm (by assumption)
    have hruv_adj : Adj N D r (u 0) ∧ Adj N D r (v 0) := by
      obtain ⟨_, p, q, t, hpe, hpq, hqt, hpt⟩ := Finset.mem_filter.1 htri
      have hmem : ∀ x ∈ ({r, u 0, v 0} : Finset ℕ), ∀ y ∈ ({r, u 0, v 0} : Finset ℕ), x ≠ y → Adj N D x y := by
        intro x hx y hy hxy; rw [hpe] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals try exact absurd rfl hxy
        all_goals first | exact Or.inl hpq | exact Or.inr hpq | exact Or.inl hqt | exact Or.inr hqt | exact Or.inl hpt | exact Or.inr hpt
      exact ⟨hmem r (by simp) (u 0) (by simp) hru_ne, hmem r (by simp) (v 0) (by simp) hrv_ne⟩
    have h0a_adj : Adj N D' 0 (a' 0) := by
      dsimp [a', u', v']; split_ifs
      · have h := (joined_rot (r := s) hD.1 hr_lt (htr_lt (u 0) (by simp))).1 hruv_adj.1; rwa [hrot_r] at h
      · have h := (joined_rot (r := s) hD.1 hr_lt (htr_lt (v 0) (by simp))).1 hruv_adj.2; rwa [hrot_r] at h
    have h0b_adj : Adj N D' 0 (b' 0) := by
      dsimp [b', u', v']; split_ifs
      · have h := (joined_rot (r := s) hD.1 hr_lt (htr_lt (v 0) (by simp))).1 hruv_adj.2; rwa [hrot_r] at h
      · have h := (joined_rot (r := s) hD.1 hr_lt (htr_lt (u 0) (by simp))).1 hruv_adj.1; rwa [hrot_r] at h
    have h0_not : normE 0 (a' 0) ∉ D' := hnot_D_of_piece (Nat.zero_le _)
      ((hpc_ab 0 (Nat.zero_le _)).1 rfl).1 ((hpc_ab 0 (Nat.zero_le _)).1 rfl).2.1
      (fun i _ h0 heq => by
        rcases h0 with h | h
        · have hi0 : i = 0 := h.symm; subst hi0
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp [normE] at h1 h2; omega
        · omega)
    have h0b_not : normE 0 (b' 0) ∉ D' := hnot_D_of_piece (Nat.zero_le _)
      ((hpc_ab 0 (Nat.zero_le _)).1 rfl).1 ((hpc_ab 0 (Nat.zero_le _)).1 rfl).2.2
      (fun i _ h0 heq => by
        rcases h0 with h | h
        · have hi0 : i = 0 := h.symm; subst hi0
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp [normE] at h1 h2; omega
        · omega)
    have h1 := hside_of_not_D h0a_adj h0_not
    have h2 := hside_of_not_D h0b_adj h0b_not
    dsimp [min, max] at h1 h2; omega
  -- Wait: in h0_not above, hki = (0 = i ∨ 0 = i + 1) implies i = 0, so normE 0 (a' 0) ≠ normE (a' 0) (b' 0) because 0 ≠ a' 0 and 0 ≠ b' 0!
  -- Now prove hab_val by induction on i!
  have hab_val : ∀ i ≤ n, a' i = i + 1 ∧ b' i = N - 1 - i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => simpa using hab0
      | succ i =>
        have hprev : ∀ j ≤ i, a' j = j + 1 ∧ b' j = N - 1 - j := fun j hj => ih j (by omega) (by omega)
        obtain ⟨hai, hbi⟩ := hprev i le_rfl
        have hdiag : (i + 1, N - 1 - i) ∈ D' := by
          have := hint_mem i (by omega)
          rwa [hai, hbi, normE_of_lt (by omega)] at this
        have hside := piece_side hD'_nc hdiag (hpc'_mem (i + 1) hi)
        have ha_in : ∀ x ∈ (pc (i + 1)).image (rotV N s), i + 1 ≤ x ∧ x ≤ N - 1 - i := by
          rcases hside with h | h; · exact h
          exfalso
          have hprev_in : ∀ x ∈ (pc i).image (rotV N s), x ≤ i + 1 ∨ N - 1 - i ≤ x := by
            rcases piece_side hD'_nc hdiag (hpc'_mem i (by omega)) with hpI | hpO
            · exfalso
              cases i with
              | zero =>
                have := hpI 0 ((hpc_ab 0 (Nat.zero_le _)).1 rfl).1; omega
              | succ m =>
                have ⟨hm1, _⟩ := hprev m (by omega)
                have := hpI (a' m) ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).1
                rw [hm1] at this; omega
            · exact hpO
          have h_i_side : ∀ x ∈ (pc (i + 1)).image (rotV N s), x ≤ i + 1 ∨ N - 1 - i ≤ x := h
          have get_sub2 : ∀ R ∈ triangles N D' ∪ quads N D', (∀ x ∈ R, x ≤ i + 1 ∨ N - 1 - i ≤ x) →
              R.image (psi2 (i + 1) (N - 1 - i)) ∈
                triangles (N + 1 - (N - 1 - i - (i + 1))) (subD2 (i + 1) (N - 1 - i) D') ∪
                quads (N + 1 - (N - 1 - i - (i + 1))) (subD2 (i + 1) (N - 1 - i) D') ∧
              (R.image (psi2 (i + 1) (N - 1 - i))).image (phi2 (i + 1) (N - 1 - i)) = R := by
            intro R hR hO
            let a := i + 1; let b := N - 1 - i
            have hd := hD'_nc.1 (a, b) hdiag; dsimp [IsDiagonal] at hd
            have himg : (R.image (psi2 a b)).image (phi2 a b) = R := by
              ext x; simp only [Finset.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
              · intro hx; have := hO x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
            refine ⟨?_, himg⟩
            rcases Finset.mem_union.1 hR with ht | hq
            · rw [split_triangles hD'_nc hdiag] at ht; rcases Finset.mem_union.1 ht with hl | hr
              · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
                have hsub2 : R ⊆ {a, b} := fun x hx => by
                  have hx' := hO x hx; rw [← hTeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                  have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hz)
                  simp; dsimp [phi1] at hx' ⊢; omega
                have hc3 : 3 ≤ R.card := by rw [← hTeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_tri hT]
                have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
              · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
                exact Finset.mem_union_left _ (Finset.image_injective (phi2_strictMono a b).injective (hTeq.trans himg.symm) ▸ hT)
            · rw [split_quads hD'_nc hdiag] at hq; rcases Finset.mem_union.1 hq with hl | hr
              · exfalso; obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hl
                have hsub2 : R ⊆ {a, b} := fun x hx => by
                  have hx' := hO x hx; rw [← hQeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                  have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hQ).1 hz)
                  simp; dsimp [phi1] at hx' ⊢; omega
                have hc4 : 3 ≤ R.card := by rw [← hQeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_quad hQ]; omega
                have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
              · obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hr
                exact Finset.mem_union_right _ (Finset.image_injective (phi2_strictMono a b).injective (hQeq.trans himg.symm) ▸ hQ)
          have ⟨hm1, hi1⟩ := get_sub2 _ (hpc'_mem (i + 1) hi) h_i_side
          have ⟨hm2, hi2⟩ := get_sub2 _ (hpc'_mem i (by omega)) hprev_in
          have hnc2 := (subD_isNoncrossing hD'_nc hdiag).2
          have hd := hD'_nc.1 (i + 1, N - 1 - i) hdiag; dsimp [IsDiagonal] at hd
          have heq2 := side_at_most_one (by omega) hnc2 (u := i + 1) (v := i + 2) (Or.inl ⟨by omega, rfl, by omega⟩) hm1 hm2
            (Finset.mem_image.2 ⟨i + 1, hai ▸ ((hpc_ab (i + 1) hi).2 i (by omega) rfl).1, by dsimp [psi2]; split_ifs <;> omega⟩)
            (Finset.mem_image.2 ⟨N - 1 - i, hbi ▸ ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.1, by dsimp [psi2]; split_ifs <;> omega⟩)
            (Finset.mem_image.2 ⟨i + 1, by cases i with | zero => rw [← hai]; exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => rw [← hai]; exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1, by dsimp [psi2]; split_ifs <;> omega⟩)
            (Finset.mem_image.2 ⟨N - 1 - i, by cases i with | zero => rw [← hbi]; exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => rw [← hbi]; exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2, by dsimp [psi2]; split_ifs <;> omega⟩)
          have hsame : (pc (i + 1)).image (rotV N s) = (pc i).image (rotV N s) := by rw [← hi1, heq2, hi2]
          have := hpc'_inj (i + 1) hi i (by omega) hsame; omega
        have hnot_eq_diag : ∀ {x y : ℕ}, x ∈ (pc (i + 1)).image (rotV N s) → y ∈ (pc (i + 1)).image (rotV N s) →
            normE x y ≠ normE (a' i) (b' i) →
            (i + 1 < n → normE x y ≠ normE (a' (i + 1)) (b' (i + 1))) →
            normE x y ∉ D' := by
          intro x y hx hy hne_i hne_i1 hm
          rw [hD'_eq] at hm; obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 hm
          have hj' := Finset.mem_range.1 hj
          by_cases hji : j = i
          · subst hji; exact hne_i heq.symm
          · by_cases hji1 : j = i + 1
            · subst hji1; exact hne_i1 hj' heq.symm
            · have htri3 := diag_at_most_two hN hD'_nc (hint_mem j hj')
                (hpc'_mem (i + 1) hi) (hpc'_mem j (by omega)) (hpc'_mem (j + 1) (by omega))
                (by change (normE (a' j) (b' j)).1 ∈ _; rw [show normE (a' j) (b' j) = normE x y from heq]; rcases min_choice x y with h | h <;> rw [show (normE x y).1 = min x y from rfl, h] <;> assumption)
                (by change (normE (a' j) (b' j)).2 ∈ _; rw [show normE (a' j) (b' j) = normE x y from heq]; rcases max_choice x y with h | h <;> rw [show (normE x y).2 = max x y from rfl, h] <;> assumption)
                (by
                  have ha : a' j ∈ (pc j).image (rotV N s) := by cases j with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
                  have hb : b' j ∈ (pc j).image (rotV N s) := by cases j with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
                  rcases min_choice (a' j) (b' j) with h | h <;> rw [h] <;> assumption)
                (by
                  have ha : a' j ∈ (pc j).image (rotV N s) := by cases j with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.1 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.1
                  have hb : b' j ∈ (pc j).image (rotV N s) := by cases j with | zero => exact ((hpc_ab 0 (by omega)).1 rfl).2.2 | succ m => exact ((hpc_ab (m + 1) (by omega)).2 m (by omega) rfl).2.2.2
                  rcases max_choice (a' j) (b' j) with h | h <;> rw [h] <;> assumption)
                (by
                  have ha := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).1
                  have hb := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).2.1
                  rcases min_choice (a' j) (b' j) with h | h <;> rw [h] <;> assumption)
                (by
                  have ha := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).1
                  have hb := ((hpc_ab (j + 1) (by omega)).2 j hj' rfl).2.1
                  rcases max_choice (a' j) (b' j) with h | h <;> rw [h] <;> assumption)
              rcases htri3 with he | he | he
              · exact hji1 (hpc'_inj (i + 1) hi j (by omega) he).symm
              · exact hji (by have := hpc'_inj (i + 1) hi (j + 1) (by omega) he; omega)
              · have := hpc'_inj j (by omega) (j + 1) (by omega) he; omega
        have hd := h4_dist i (by omega)
        have hna : normE (a' i) (a' (i + 1)) ∉ D' := hnot_eq_diag
          ((hpc_ab (i + 1) hi).2 i (by omega) rfl).1 ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.2.1
          (fun h => by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [normE] at h1 h2; omega)
          (fun _ h => by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [normE] at h1 h2; omega)
        have hnb : normE (b' i) (b' (i + 1)) ∉ D' := hnot_eq_diag
          ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.1 ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.2.2
          (fun h => by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [normE] at h1 h2; omega)
          (fun _ h => by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [normE] at h1 h2; omega)
        have h1 := hside_of_not_D (hadj_a i (by omega)) hna
        have h2 := hside_of_not_D (hadj_b i (by omega)) hnb
        have ha_rng := ha_in (a' (i + 1)) ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.2.1
        have hb_rng := ha_in (b' (i + 1)) ((hpc_ab (i + 1) hi).2 i (by omega) rfl).2.2.2
        rw [hai] at h1 hd; rw [hbi] at h2 hd
        rw [min_eq_left ha_rng.1, max_eq_right ha_rng.1] at h1
        rw [min_eq_right hb_rng.2, max_eq_left hb_rng.2] at h2
        omega
  -- Now compute f' 0 (i + 1) = (1 + √2)^i and f' 0 (N - 1 - i) = (1 + √2)^i!
  have hf_val : ∀ i ≤ n, f' 0 (i + 1) = (1 + Zsqrtd.sqrtd) ^ i ∧
      f' 0 (N - 1 - i) = (1 + Zsqrtd.sqrtd) ^ i := by
    intro i hi
    induction i with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero]
      exact ⟨hf'.1 0 1 ⟨by omega, by omega, Or.inl rfl⟩,
             hf'.1 0 (N - 1) ⟨by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩
    | succ i ih =>
      obtain ⟨hL, hR⟩ := ih (by omega)
      have hquad_i : IsQuad N D' (i + 1) (i + 2) (N - 2 - i) (N - 1 - i) := by
        refine ⟨⟨by omega, by omega, Or.inl rfl⟩, ?_, ⟨by omega, by omega, Or.inl (by omega)⟩, ?_, ?_, ?_⟩
        · by_cases hlast : i + 1 = n
          · exact ⟨by omega, by omega, Or.inl (by omega)⟩
          · refine ⟨by omega, by omega, Or.inr (Or.inr ?_)⟩
            rw [hD'_eq]; refine Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 (by omega), ?_⟩
            obtain ⟨ha, hb⟩ := hab_val (i + 1) (by omega)
            rw [ha, hb, normE_of_lt (by omega)]; ext <;> omega
        · refine ⟨by omega, by omega, Or.inr (Or.inr ?_)⟩
          rw [hD'_eq]; refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩
          obtain ⟨ha, hb⟩ := hab_val i (by omega)
          rw [ha, hb, normE_of_lt (by omega)]
        · rw [hD'_eq]; intro hm; obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 hm
          have hj' := Finset.mem_range.1 hj
          obtain ⟨ha, hb⟩ := hab_val j (by omega)
          rw [ha, hb, normE_of_lt (by omega)] at heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega
        · rw [hD'_eq]; intro hm; obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 hm
          have hj' := Finset.mem_range.1 hj
          obtain ⟨ha, hb⟩ := hab_val j (by omega)
          rw [ha, hb, normE_of_lt (by omega)] at heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega
      have hbase := hf'.1 (i + 1) (N - 1 - i) hquad_i.2.2.2.1
      have hs1 := hf'.1 (i + 1) (i + 2) hquad_i.1
      have hs2 := hf'.1 (N - 2 - i) (N - 1 - i) hquad_i.2.2.1
      have ⟨hd1, hd2⟩ := hf'.2.1 _ _ _ _ hquad_i
      have hp1 := hf'.2.2 0 (i + 1) (i + 2) (N - 1 - i) (by omega) (by omega) (by omega) (by omega)
      rw [hbase, mul_one, hL, hd2, hR, hs1, mul_one] at hp1
      have hp2 := hf'.2.2 0 (i + 1) (N - 2 - i) (N - 1 - i) (by omega) (by omega) (by omega) (by omega)
      rw [hbase, mul_one, hL, hs2, mul_one, hR, hd1] at hp2
      exact ⟨by rw [hp1, pow_succ]; ring, by rw [show N - 1 - (i + 1) = N - 2 - i by omega, hp2, pow_succ]; ring⟩
  let T' : Finset (ℕ × ℕ) :=
    ((Finset.range n).image fun i => (0, i + 2)) ∪
    ((Finset.range n).image fun i => (0, N - 2 - i))
  have hdisj : Disjoint ((Finset.range n).image fun i => (0, i + 2))
      ((Finset.range n).image fun i => (0, N - 2 - i)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h2
    have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
    have := congrArg Prod.snd heq; dsimp at this; omega
  have hT'_nc : IsNoncrossing N T' := by
    constructor
    · intro e he; rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
        have := Finset.mem_range.1 hi; dsimp [IsDiagonal]; omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h2
        have := Finset.mem_range.1 hi; dsimp [IsDiagonal]; omega
    · intro e he e' he' hcr
      have h0 : ∀ x ∈ T', x.1 = 0 := by
        intro x hx; rcases Finset.mem_union.1 hx with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1; rfl
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h2; rfl
      rw [h0 e he, h0 e' he'] at hcr; omega
  have hT'_card : T'.card + 3 = N := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => by have := congrArg Prod.snd h; dsimp at this; omega),
        Finset.card_image_of_injOn (fun a ha b hb h => by
          have ha' := Finset.mem_range.1 ha; have hb' := Finset.mem_range.1 hb
          have := congrArg Prod.snd h; dsimp at this; omega),
        Finset.card_range]; omega
  have hT'_unit : ∀ e ∈ T', IsUnit (f' e.1 e.2) := by
    intro e he; rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
      have hi' := Finset.mem_range.1 hi
      have := (hf_val (i + 1) (by omega)).1
      rw [show i + 1 + 1 = i + 2 by omega] at this; rw [this]
      exact isUnit_one_add_sqrtd.pow (i + 1)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h2
      have hi' := Finset.mem_range.1 hi
      have := (hf_val (i + 1) (by omega)).2
      rw [show N - 1 - (i + 1) = N - 2 - i by omega] at this; rw [this]
      exact isUnit_one_add_sqrtd.pow (i + 1)
  refine ⟨rotD N (N - s % N) T', rotD_isNoncrossing hT'_nc, ?_, ?_⟩
  · rw [show rotD N (N - s % N) T' = T'.image (rotE N (N - s % N)) from rfl, Finset.card_image_of_injOn]
    · exact hT'_card
    · intro x hx y hy hxy
      have dx := hT'_nc.1 x hx; have dy := hT'_nc.1 y hy; dsimp [IsDiagonal] at dx dy
      have hsr : N - (N - s % N) % N = s := by
        by_cases hr0 : r = 0
        · simp [s, hr0]
        · dsimp [s]; rw [Nat.mod_eq_of_lt (by omega : N - r < N),
            show N - (N - r) = r by omega, Nat.mod_eq_of_lt hr_lt]
      have h := congrArg (rotE N (N - (N - s % N) % N)) hxy
      rwa [rotE_cancel (by omega) dx.2.1, rotE_cancel (by omega) dy.2.1] at h
  · intro e he; obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    have hu := hT'_unit e0 he0
    have d0 := hT'_nc.1 e0 he0; dsimp [IsDiagonal] at d0
    have hEq : f (rotE N (N - s % N) e0).1 (rotE N (N - s % N) e0).2 = f' e0.1 e0.2 := by
      dsimp [f', rotF, rotE]
      have hne : rotV N (N - s % N) e0.1 ≠ rotV N (N - s % N) e0.2 := fun he => by
        have := rotV_inj (show e0.1 ∈ Set.Iio N from by change e0.1 < N; omega) (show e0.2 ∈ Set.Iio N from by change e0.2 < N; omega) he; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [normE_of_lt hlt]; dsimp; rw [if_pos hlt]
      · rw [normE_symm, normE_of_lt hgt]; dsimp; rw [if_neg (by omega)]
    rwa [hEq]

/-! ### Main strong induction on `N` -/

private lemma card_pieces_le {M : ℕ} (hM : 3 ≤ M) {E : Finset (ℕ × ℕ)} (hE : IsNoncrossing M E) :
    (triangles M E).card + 2 * (quads M E).card + 2 ≤ M := by
  induction M using Nat.strong_induction_on generalizing E with
  | h M ihM =>
    by_cases hE0 : E = ∅
    · subst hE0
      by_cases hM3 : M = 3
      · subst hM3
        have ht : (triangles 3 ∅).card ≤ 1 := by
          have hsub : triangles 3 ∅ ⊆ {({0, 1, 2} : Finset ℕ)} := by
            intro S hS; obtain ⟨hp, p, q, r, rfl, hpq, hqr, _⟩ := Finset.mem_filter.1 hS
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : p ∈ _))
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : q ∈ _))
            have := Finset.mem_range.1 (Finset.mem_powerset.1 hp (by simp : r ∈ _))
            have := hpq.1; have := hqr.1; simp; ext x; simp; omega
          exact (Finset.card_le_card hsub).trans (by simp)
        have hq : quads 3 ∅ = ∅ := by
          ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
          obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
          have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; omega
        rw [hq, Finset.card_empty]; omega
      · by_cases hM4 : M = 4
        · subst hM4
          have ht : triangles 4 ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hpr.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
          have hq : (quads 4 ∅).card ≤ 1 := by
            have hsub : quads 4 ∅ ⊆ {({0, 1, 2, 3} : Finset ℕ)} := by
              intro S hS; obtain ⟨hp, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
              have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1; simp; ext x; simp; omega
            exact (Finset.card_le_card hsub).trans (by simp)
          rw [ht, Finset.card_empty]; omega
        · have ht : triangles M ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, rfl, hpq, hqr, hpr⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hpr.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hpr.2.2 with h3 | h3 | h3 <;> first | omega | simp at h1 | simp at h2 | simp at h3
          have hq : quads M ∅ = ∅ := by
            ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
            obtain ⟨_, p, q, r, s, rfl, hpq, hqr, hrs, hps, _, _⟩ := Finset.mem_filter.1 hS
            have := hpq.1; have := hqr.1; have := hrs.1; have := hps.2.1
            rcases hpq.2.2 with h1 | h1 | h1 <;> rcases hqr.2.2 with h2 | h2 | h2 <;>
              rcases hrs.2.2 with h3 | h3 | h3 <;> rcases hps.2.2 with h4 | h4 | h4 <;>
              first | omega | simp at h1 | simp at h2 | simp at h3 | simp at h4
          rw [ht, hq]; simp; omega
    · obtain ⟨⟨c, d⟩, hcd⟩ := Finset.nonempty_iff_ne_empty.2 hE0
      have hdc := hE.1 (c, d) hcd; dsimp [IsDiagonal] at hdc
      have ⟨he1, he2⟩ := subD_isNoncrossing hE hcd
      have hds := split_pieces_disjoint hE hcd
      have hdt1 : Disjoint ((triangles (d - c + 1) (subD1 c d E)).image (Finset.image (phi1 c)))
          ((triangles (M + 1 - (d - c)) (subD2 c d E)).image (Finset.image (phi2 c d))) :=
        hds.mono (Finset.image_subset_image Finset.subset_union_left) (Finset.image_subset_image Finset.subset_union_left)
      have hdq1 : Disjoint ((quads (d - c + 1) (subD1 c d E)).image (Finset.image (phi1 c)))
          ((quads (M + 1 - (d - c)) (subD2 c d E)).image (Finset.image (phi2 c d))) :=
        hds.mono (Finset.image_subset_image Finset.subset_union_right) (Finset.image_subset_image Finset.subset_union_right)
      rw [split_triangles hE hcd, Finset.card_union_of_disjoint hdt1, split_quads hE hcd, Finset.card_union_of_disjoint hdq1,
          Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono c).injective),
          Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono c d).injective),
          Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono c).injective),
          Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono c d).injective)]
      have ha1 := ihM (d - c + 1) (by omega) (by omega) he1
      have ha2 := ihM (M + 1 - (d - c)) (by omega) (by omega) he2
      omega

private lemma isFriezeOf_sub1 {N a b : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) (hf : IsFriezeOf N D f) :
    IsFriezeOf (b - a + 1) (subD1 a b D) (fun i j => f (phi1 a i) (phi1 a j)) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  refine ⟨fun i j hj => hf.1 _ _ ((joined_subD1 hD hab).1 hj).2.2, ?_, ?_⟩
  · intro p q r s ⟨hpq, hqr, hrs, hps, hpr, hqs⟩
    have h1 := (joined_subD1 hD hab).1 hpq; have h2 := (joined_subD1 hD hab).1 hqr
    have h3 := (joined_subD1 hD hab).1 hrs; have h4 := (joined_subD1 hD hab).1 hps
    refine hf.2.1 _ _ _ _ ⟨h1.2.2, h2.2.2, h3.2.2, h4.2.2, ?_, ?_⟩
    · intro hm; apply hpr; exact (mem_subD1 hD hab).2 ⟨h2.2.1, hm, by
        intro h0; rcases Prod.mk.inj h0 with ⟨hp0, hr0⟩
        have := h1.2.2.1; have := h2.2.2.1; have := h3.2.2.1; dsimp [phi1] at *; omega⟩
    · intro hm; apply hqs; exact (mem_subD1 hD hab).2 ⟨h3.2.1, hm, by
        intro h0; rcases Prod.mk.inj h0 with ⟨hq0, hs0⟩
        have := h1.2.2.1; have := h2.2.2.1; have := h3.2.2.1; dsimp [phi1] at *; omega⟩
  · intro i k j l hik hkj hjl hl
    exact hf.2.2 _ _ _ _ (by dsimp [phi1]; omega) (by dsimp [phi1]; omega)
      (by dsimp [phi1]; omega) (by dsimp [phi1]; omega)

private lemma isFriezeOf_sub2 {N a b : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) (hf : IsFriezeOf N D f) :
    IsFriezeOf (N + 1 - (b - a)) (subD2 a b D) (fun i j => f (phi2 a b i) (phi2 a b j)) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  refine ⟨fun i j hj => hf.1 _ _ ((joined_subD2 hD hab).1 hj).2.2, ?_, ?_⟩
  · intro p q r s ⟨hpq, hqr, hrs, hps, hpr, hqs⟩
    have h1 := (joined_subD2 hD hab).1 hpq; have h2 := (joined_subD2 hD hab).1 hqr
    have h3 := (joined_subD2 hD hab).1 hrs; have h4 := (joined_subD2 hD hab).1 hps
    refine hf.2.1 _ _ _ _ ⟨h1.2.2, h2.2.2, h3.2.2, h4.2.2, ?_, ?_⟩
    · intro hm; apply hpr; exact (mem_subD2 hD hab).2 ⟨h1.1, h2.2.1, hm, by
        intro h0; rcases Prod.mk.inj h0 with ⟨hp0, hr0⟩
        have := (phi2_strictMono a b).lt_iff_lt.1 h1.2.2.1
        have := (phi2_strictMono a b).lt_iff_lt.1 h2.2.2.1; omega⟩
    · intro hm; apply hqs; exact (mem_subD2 hD hab).2 ⟨h1.2.1, h3.2.1, hm, by
        intro h0; rcases Prod.mk.inj h0 with ⟨hq0, hs0⟩
        have := (phi2_strictMono a b).lt_iff_lt.1 h2.2.2.1
        have := (phi2_strictMono a b).lt_iff_lt.1 h3.2.2.1; omega⟩
  · intro i k j l hik hkj hjl hl
    have hm := phi2_strictMono a b
    exact hf.2.2 _ _ _ _ (hm hik) (hm hkj) (hm hjl) (by dsimp [phi2]; split_ifs <;> omega)

private lemma isTower_pull1 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {S : Finset (Finset ℕ)} (hS : IsTower N D S)
    (hI : ∀ Q ∈ S, ∀ x ∈ Q, a ≤ x ∧ x ≤ b) :
    IsTower (b - a + 1) (subD1 a b D) (S.image (Finset.image (psi1 a))) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  obtain ⟨n, r, u, v, htri, hquad, hSeq, hcard⟩ := hS
  have hmem_S : ∀ Q, Q ∈ S ↔ Q = {r, u 0, v 0} ∨ ∃ i < n, Q = {u i, u (i + 1), v (i + 1), v i} := by
    intro Q; rw [hSeq]; simp [Finset.mem_insert, Finset.mem_image, Finset.mem_range]; tauto
  have hin_tri : ∀ x ∈ ({r, u 0, v 0} : Finset ℕ), a ≤ x ∧ x ≤ b := hI _ ((hmem_S _).2 (Or.inl rfl))
  have hin_q : ∀ i < n, ∀ x ∈ ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ), a ≤ x ∧ x ≤ b :=
    fun i hi => hI _ ((hmem_S _).2 (Or.inr ⟨i, hi, rfl⟩))
  have hadj_pull : ∀ x y, a ≤ x ∧ x ≤ b → a ≤ y ∧ y ≤ b → Adj N D x y →
      Adj (b - a + 1) (subD1 a b D) (psi1 a x) (psi1 a y) := by
    intro x y hx hy h
    rcases h with h1 | h2
    · exact Or.inl ((joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
        simpa [phi1, psi1, Nat.add_sub_of_le hx.1, Nat.add_sub_of_le hy.1] using h1⟩)
    · exact Or.inr ((joined_subD1 hD hab).2 ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by
        simpa [phi1, psi1, Nat.add_sub_of_le hy.1, Nat.add_sub_of_le hx.1] using h2⟩)
  refine ⟨n, psi1 a r, fun i => psi1 a (u i), fun i => psi1 a (v i), ?_, ?_, ?_, ?_⟩
  · have himg : (({r, u 0, v 0} : Finset ℕ).image (psi1 a)).image (phi1 a) = {r, u 0, v 0} := by
      ext x; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hin_tri y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
      · intro hx; have := hin_tri x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
    rw [split_triangles hD hab] at htri
    rcases Finset.mem_union.1 htri with hl | hr
    · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
      have : T = ({psi1 a r, psi1 a (u 0), psi1 a (v 0)} : Finset ℕ) := by
        have h1 : T = ({r, u 0, v 0} : Finset ℕ).image (psi1 a) :=
          Finset.image_injective (phi1_strictMono a).injective (hTeq.trans himg.symm)
        rw [h1]; ext; simp
      exact this ▸ hT
    · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
      have hsub2 : ({r, u 0, v 0} : Finset ℕ) ⊆ {a, b} := fun x hx => by
        have hx' := hin_tri x hx; rw [← hTeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
        simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
      have hc3 : 3 ≤ ({r, u 0, v 0} : Finset ℕ).card := by
        rw [← hTeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective, card_tri hT]
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
  · intro i hi
    refine ⟨?_,
      hadj_pull _ _ (hin_q i hi _ (by simp)) (hin_q i hi _ (by simp)) (hquad i hi).2.1,
      hadj_pull _ _ (hin_q i hi _ (by simp)) (hin_q i hi _ (by simp)) (hquad i hi).2.2.1,
      hadj_pull _ _ (hin_q i hi _ (by simp)) (hin_q i hi _ (by simp)) (hquad i hi).2.2.2.1,
      hadj_pull _ _ (hin_q i hi _ (by simp)) (hin_q i hi _ (by simp)) (hquad i hi).2.2.2.2⟩
    have hQ := (hquad i hi).1
    have himg : (({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).image (psi1 a)).image (phi1 a) = {u i, u (i + 1), v (i + 1), v i} := by
      ext x; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hin_q i hi y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
      · intro hx; have := hin_q i hi x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
    rw [split_quads hD hab] at hQ
    rcases Finset.mem_union.1 hQ with hl | hr
    · obtain ⟨Q, hQ', hQeq⟩ := Finset.mem_image.1 hl
      have : Q = ({psi1 a (u i), psi1 a (u (i + 1)), psi1 a (v (i + 1)), psi1 a (v i)} : Finset ℕ) := by
        have h1 : Q = ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).image (psi1 a) :=
          Finset.image_injective (phi1_strictMono a).injective (hQeq.trans himg.symm)
        rw [h1]; ext; simp
      exact this ▸ hQ'
    · exfalso; obtain ⟨Q, hQ', hQeq⟩ := Finset.mem_image.1 hr
      have hsub2 : ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ⊆ {a, b} := fun x hx => by
        have hx' := hin_q i hi x hx; rw [← hQeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
        simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
      have hc4 : 3 ≤ ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).card := by
        rw [← hQeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective, card_quad hQ']; omega
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
  · rw [hSeq]; ext Q; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_range]; constructor
    · rintro ⟨R, rfl | ⟨i, hi, rfl⟩, rfl⟩
      · left; ext; simp
      · right; exact ⟨i, hi, by ext; simp⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨{r, u 0, v 0}, Or.inl rfl, by ext; simp⟩
      · exact ⟨{u i, u (i + 1), v (i + 1), v i}, Or.inr ⟨i, hi, rfl⟩, by ext; simp⟩
  · rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro Q1 hQ1 Q2 hQ2 hEq
      have hrec : ∀ Q ∈ S, (Q.image (psi1 a)).image (phi1 a) = Q := fun Q hQ => by
        ext x; simp only [Finset.mem_image]; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI Q hQ y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
        · intro hx; have := hI Q hQ x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
      rw [← hrec Q1 hQ1, hEq, hrec Q2 hQ2]

private lemma isTower_pull2 {N a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsNoncrossing N D)
    (hab : (a, b) ∈ D) {S : Finset (Finset ℕ)} (hS : IsTower N D S)
    (hO : ∀ Q ∈ S, ∀ x ∈ Q, x ≤ a ∨ b ≤ x) :
    IsTower (N + 1 - (b - a)) (subD2 a b D) (S.image (Finset.image (psi2 a b))) := by
  have hd := hD.1 (a, b) hab; dsimp [IsDiagonal] at hd
  obtain ⟨n, r, u, v, htri, hquad, hSeq, hcard⟩ := hS
  have hmem_S : ∀ Q, Q ∈ S ↔ Q = {r, u 0, v 0} ∨ ∃ i < n, Q = {u i, u (i + 1), v (i + 1), v i} := by
    intro Q; rw [hSeq]; simp [Finset.mem_insert, Finset.mem_image, Finset.mem_range]; tauto
  have hlt_S : ∀ Q ∈ S, ∀ x ∈ Q, x < N := fun Q hQ x hx => by
    rcases (hmem_S Q).1 hQ with rfl | ⟨i, hi, rfl⟩
    · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 htri).1 hx)
    · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (hquad i hi).1).1 hx)
  have hout_tri : ∀ x ∈ ({r, u 0, v 0} : Finset ℕ), x ≤ a ∨ b ≤ x := hO _ ((hmem_S _).2 (Or.inl rfl))
  have hout_q : ∀ i < n, ∀ x ∈ ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ), x ≤ a ∨ b ≤ x :=
    fun i hi => hO _ ((hmem_S _).2 (Or.inr ⟨i, hi, rfl⟩))
  have hadj_pull : ∀ x y, x < N → y < N → (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → Adj N D x y →
      Adj (N + 1 - (b - a)) (subD2 a b D) (psi2 a b x) (psi2 a b y) := by
    intro x y hxN hyN hx hy h
    have hfx : phi2 a b (psi2 a b x) = x := by dsimp [phi2, psi2]; rcases hx with h' | h' <;> split_ifs <;> omega
    have hfy : phi2 a b (psi2 a b y) = y := by dsimp [phi2, psi2]; rcases hy with h' | h' <;> split_ifs <;> omega
    have hpx : psi2 a b x < N + 1 - (b - a) := by dsimp [psi2]; rcases hx with h' | h' <;> split_ifs <;> omega
    have hpy : psi2 a b y < N + 1 - (b - a) := by dsimp [psi2]; rcases hy with h' | h' <;> split_ifs <;> omega
    rcases h with h1 | h2
    · exact Or.inl ((joined_subD2 hD hab).2 ⟨hpx, hpy, by rwa [hfx, hfy]⟩)
    · exact Or.inr ((joined_subD2 hD hab).2 ⟨hpy, hpx, by rwa [hfy, hfx]⟩)
  refine ⟨n, psi2 a b r, fun i => psi2 a b (u i), fun i => psi2 a b (v i), ?_, ?_, ?_, ?_⟩
  · have himg : (({r, u 0, v 0} : Finset ℕ).image (psi2 a b)).image (phi2 a b) = {r, u 0, v 0} := by
      ext x; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hout_tri y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
      · intro hx; have := hout_tri x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
    rw [split_triangles hD hab] at htri
    rcases Finset.mem_union.1 htri with hl | hr
    · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
      have hsub2 : ({r, u 0, v 0} : Finset ℕ) ⊆ {a, b} := fun x hx => by
        have hx' := hout_tri x hx; rw [← hTeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
        have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hz)
        simp; dsimp [phi1] at hx' ⊢; omega
      have hc3 : 3 ≤ ({r, u 0, v 0} : Finset ℕ).card := by
        rw [← hTeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_tri hT]
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
    · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
      have : T = ({psi2 a b r, psi2 a b (u 0), psi2 a b (v 0)} : Finset ℕ) := by
        have h1 : T = ({r, u 0, v 0} : Finset ℕ).image (psi2 a b) :=
          Finset.image_injective (phi2_strictMono a b).injective (hTeq.trans himg.symm)
        rw [h1]; ext; simp
      exact this ▸ hT
  · intro i hi
    have hlt_q : ∀ x ∈ ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ), x < N :=
      hlt_S _ ((hmem_S _).2 (Or.inr ⟨i, hi, rfl⟩))
    refine ⟨?_,
      hadj_pull _ _ (hlt_q _ (by simp)) (hlt_q _ (by simp)) (hout_q i hi _ (by simp)) (hout_q i hi _ (by simp)) (hquad i hi).2.1,
      hadj_pull _ _ (hlt_q _ (by simp)) (hlt_q _ (by simp)) (hout_q i hi _ (by simp)) (hout_q i hi _ (by simp)) (hquad i hi).2.2.1,
      hadj_pull _ _ (hlt_q _ (by simp)) (hlt_q _ (by simp)) (hout_q i hi _ (by simp)) (hout_q i hi _ (by simp)) (hquad i hi).2.2.2.1,
      hadj_pull _ _ (hlt_q _ (by simp)) (hlt_q _ (by simp)) (hout_q i hi _ (by simp)) (hout_q i hi _ (by simp)) (hquad i hi).2.2.2.2⟩
    have hQ := (hquad i hi).1
    have himg : (({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).image (psi2 a b)).image (phi2 a b) = {u i, u (i + 1), v (i + 1), v i} := by
      ext x; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hout_q i hi y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
      · intro hx; have := hout_q i hi x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
    rw [split_quads hD hab] at hQ
    rcases Finset.mem_union.1 hQ with hl | hr
    · exfalso; obtain ⟨Q, hQ', hQeq⟩ := Finset.mem_image.1 hl
      have hsub2 : ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ⊆ {a, b} := fun x hx => by
        have hx' := hout_q i hi x hx; rw [← hQeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
        have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hQ').1 hz)
        simp; dsimp [phi1] at hx' ⊢; omega
      have hc4 : 3 ≤ ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).card := by
        rw [← hQeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_quad hQ']; omega
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
    · obtain ⟨Q, hQ', hQeq⟩ := Finset.mem_image.1 hr
      have : Q = ({psi2 a b (u i), psi2 a b (u (i + 1)), psi2 a b (v (i + 1)), psi2 a b (v i)} : Finset ℕ) := by
        have h1 : Q = ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ).image (psi2 a b) :=
          Finset.image_injective (phi2_strictMono a b).injective (hQeq.trans himg.symm)
        rw [h1]; ext; simp
      exact this ▸ hQ'
  · rw [hSeq]; ext Q; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_range]; constructor
    · rintro ⟨R, rfl | ⟨i, hi, rfl⟩, rfl⟩
      · left; ext; simp
      · right; exact ⟨i, hi, by ext; simp⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨{r, u 0, v 0}, Or.inl rfl, by ext; simp⟩
      · exact ⟨{u i, u (i + 1), v (i + 1), v i}, Or.inr ⟨i, hi, rfl⟩, by ext; simp⟩
  · rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro Q1 hQ1 Q2 hQ2 hEq
      have hrec : ∀ Q ∈ S, (Q.image (psi2 a b)).image (phi2 a b) = Q := fun Q hQ => by
        ext x; simp only [Finset.mem_image]; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO Q hQ y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
        · intro hx; have := hO Q hQ x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
      rw [← hrec Q1 hQ1, hEq, hrec Q2 hQ2]

private lemma H1_proof : OMA.R_arxiv_2307_00440_c2_R1.H1 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D f hN hD hf ⟨P, hP⟩
    have hsum_tri : P.parts.card = (triangles N D).card := by
      have h1 : ∀ S ∈ P.parts, (S ∩ triangles N D).card = 1 := by
        intro S hS; obtain ⟨n, r, u, v, htri, hquad, hSeq, _⟩ := hP S hS
        have heq : S ∩ triangles N D = {{r, u 0, v 0}} := by
          ext Q; simp only [Finset.mem_inter, Finset.mem_singleton, hSeq, Finset.mem_insert,
            Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨rfl | ⟨i, hi, rfl⟩, hQt⟩
            · rfl
            · exfalso; have h3 := card_tri hQt; have h4 := card_quad (hquad i hi).1; omega
          · rintro rfl; exact ⟨Or.inl rfl, htri⟩
        rw [heq, Finset.card_singleton]
      have hsum : (triangles N D).card = ∑ S ∈ P.parts, (S ∩ triangles N D).card := by
        have hsup : triangles N D = P.parts.biUnion fun S => S ∩ triangles N D := by
          ext Q; simp only [Finset.mem_biUnion, Finset.mem_inter]; constructor
          · intro hQ
            have hm : Q ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_union_left _ hQ
            obtain ⟨S, hS, hQS⟩ := Finset.mem_sup.1 hm
            exact ⟨S, hS, hQS, hQ⟩
          · rintro ⟨_, _, _, hQ⟩; exact hQ
        conv_lhs => rw [hsup]
        rw [Finset.card_biUnion]
        intro S1 h1 S2 h2 hne
        exact (P.disjoint h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [hsum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_quad : (quads N D).card = ∑ S ∈ P.parts, (S ∩ quads N D).card := by
      have hsup : quads N D = P.parts.biUnion fun S => S ∩ quads N D := by
        ext Q; simp only [Finset.mem_biUnion, Finset.mem_inter]; constructor
        · intro hQ
          have hm : Q ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_union_right _ hQ
          obtain ⟨S, hS, hQS⟩ := Finset.mem_sup.1 hm
          exact ⟨S, hS, hQS, hQ⟩
        · rintro ⟨_, _, _, hQ⟩; exact hQ
      conv_lhs => rw [hsup]
      rw [Finset.card_biUnion]
      intro S1 h1 S2 h2 hne
      exact (P.disjoint h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hpc := card_pieces_ge_of_nonempty hN hD.1 hD.2
    have htri_pos : 1 ≤ (triangles N D).card := by
      by_contra h0
      have hp0 : P.parts = ∅ := Finset.card_eq_zero.1 (by omega)
      have hq0 : (quads N D).card = 0 := by rw [hsum_quad, hp0]; simp
      have ht0 : (triangles N D).card = 0 := by omega
      have := hD.2; omega
    by_cases h1 : P.parts.card = 1
    · obtain ⟨S, hSeq⟩ := Finset.card_eq_one.1 h1
      have hS : S ∈ P.parts := by rw [hSeq]; simp
      obtain ⟨n, r, u, v, htri, hquad, hS_eq, hcard⟩ := hP S hS
      have hq_n : (S ∩ quads N D).card = n := by
        have hnot : ({r, u 0, v 0} : Finset ℕ) ∉ (Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) := by
          intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
          have h3 := card_tri htri; have h4 := card_quad (hquad i (Finset.mem_range.1 hi)).1
          have h34 : (3 : ℕ) = 4 := h3.symm.trans ((congrArg Finset.card heq).symm.trans h4); omega
        have heq : S ∩ quads N D = (Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) := by
          ext Q; simp only [Finset.mem_inter, hS_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨rfl | hq, hQq⟩
            · exfalso; have h3 := card_tri htri; have h4 := card_quad hQq; omega
            · exact hq
          · rintro ⟨i, hi, rfl⟩; exact ⟨Or.inr ⟨i, hi, rfl⟩, (hquad i hi).1⟩
        rw [heq]; rw [hS_eq, Finset.card_insert_of_notMem hnot] at hcard; omega
      have hq_tot : (quads N D).card = n := by rw [hsum_quad, hSeq, Finset.sum_singleton, hq_n]
      have hN_eq : N = 2 * n + 3 := by have := hD.2; omega
      exact single_tower_unitary hN hD hf htri hquad (hS_eq ▸ hcard) hN_eq
    · have hge2 : 2 ≤ P.parts.card := by omega
      let intOf : Finset (Finset ℕ) → Finset (ℕ × ℕ) := fun S =>
        if hS : S ∈ P.parts then
          let hT := hP S hS
          let n := Classical.choose hT
          let u := Classical.choose (Classical.choose_spec (Classical.choose_spec hT))
          let v := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT)))
          (Finset.range n).image fun i => normE (u i) (v i)
        else ∅
      have hint_card : ∀ S ∈ P.parts, (intOf S).card ≤ (S ∩ quads N D).card := by
        intro S hS; dsimp only [intOf]; rw [dif_pos hS]
        set n := Classical.choose (hP S hS)
        set r := Classical.choose (Classical.choose_spec (hP S hS))
        set u := Classical.choose (Classical.choose_spec (Classical.choose_spec (hP S hS)))
        set v := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hP S hS))))
        obtain ⟨htri, hquad, hS_eq, hcard⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hP S hS))))
        have hnot : ({r, u 0, v 0} : Finset ℕ) ∉ (Finset.range n).image (fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) := by
          intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
          have h3 := card_tri htri; have h4 := card_quad (hquad i (Finset.mem_range.1 hi)).1
          have h34 : (3 : ℕ) = 4 := h3.symm.trans ((congrArg Finset.card heq).symm.trans h4); omega
        have heq : S ∩ quads N D = (Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) := by
          ext Q; rw [Finset.mem_inter, hS_eq, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hq, hQq⟩
            · exfalso; have h3 := card_tri htri; have h4 := card_quad hQq; omega
            · exact hq
          · intro hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
            exact ⟨Or.inr hq, (hquad i (Finset.mem_range.1 hi)).1⟩
        have hqn : (S ∩ quads N D).card = n := by
          have hc : (insert ({r, u 0, v 0} : Finset ℕ) ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))).card = n + 1 :=
            (congrArg Finset.card hS_eq).symm.trans hcard
          rw [Finset.card_insert_of_notMem hnot] at hc
          rw [heq]; omega
        rw [hqn]; exact Finset.card_image_le.trans_eq (Finset.card_range n)
      let allInt := P.parts.biUnion intOf
      have hall_lt : allInt.card < D.card := by
        have h1' : allInt.card ≤ ∑ S ∈ P.parts, (intOf S).card := Finset.card_biUnion_le
        have h2' : ∑ S ∈ P.parts, (intOf S).card ≤ ∑ S ∈ P.parts, (S ∩ quads N D).card := Finset.sum_le_sum hint_card
        omega
      obtain ⟨⟨a, b⟩, habD, hab_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
      have hd := hD.1.1 (a, b) habD; dsimp [IsDiagonal] at hd
      have hS_side : ∀ S ∈ P.parts, (∀ Q ∈ S, ∀ x ∈ Q, a ≤ x ∧ x ≤ b) ∨ (∀ Q ∈ S, ∀ x ∈ Q, x ≤ a ∨ b ≤ x) := by
        intro S hS
        set hT := hP S hS
        set n := Classical.choose hT
        set r := Classical.choose (Classical.choose_spec hT)
        set u := Classical.choose (Classical.choose_spec (Classical.choose_spec hT))
        set v := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT)))
        obtain ⟨htri, hquad, hS_eq, hcard⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT)))
        have ⟨hpc_mem, hpc_inj⟩ := tower_pieces_pairwise htri (fun i hi => (hquad i hi).1) (hS_eq ▸ hcard)
        let pc : ℕ → Finset ℕ := fun k => if k = 0 then {r, u 0, v 0} else {u (k - 1), u k, v k, v (k - 1)}
        have hsame_step : ∀ i < n,
            ((∀ x ∈ pc i, a ≤ x ∧ x ≤ b) ↔ (∀ x ∈ pc (i + 1), a ≤ x ∧ x ≤ b)) := by
          intro i hi
          have hne_ab : normE (u i) (v i) ≠ (a, b) := fun he => hab_not (by
            refine Finset.mem_biUnion.2 ⟨S, hS, ?_⟩
            dsimp [intOf]; rw [dif_pos hS]; exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, he⟩)
          have hu_i : u i ∈ pc i ∧ u i ∈ pc (i + 1) :=
            ⟨by cases i with | zero => simp [pc] | succ m => dsimp only [pc]; rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]; simp,
             by dsimp only [pc]; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]; simp⟩
          have hv_i : v i ∈ pc i ∧ v i ∈ pc (i + 1) :=
            ⟨by cases i with | zero => simp [pc] | succ m => dsimp only [pc]; rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]; simp,
             by dsimp only [pc]; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]; simp⟩
          have hmem_D : normE (u i) (v i) ∈ D :=
            normE_mem_D_of_two_pieces hN hD.1 (hquad i hi).2.2.2.1 (hpc_mem i (by omega)) (hpc_mem (i + 1) (by omega))
              (fun he => by have := hpc_inj i (by omega) (i + 1) (by omega) he; omega)
              hu_i.1 hv_i.1 hu_i.2 hv_i.2
          have huv_ne : u i ≠ v i := by
            rcases (hquad i hi).2.2.2.1 with h | h
            · exact ne_of_lt h.1
            · exact ne_of_gt h.1
          constructor <;> intro hI
          · rcases piece_side hD.1 habD (hpc_mem (i + 1) (by omega)) with h | h; · exact h
            exfalso; have h1 := h (u i) hu_i.2; have h2 := h (v i) hv_i.2
            have h3 := hI (u i) hu_i.1; have h4 := hI (v i) hv_i.1
            apply hne_ab; apply Prod.ext <;> dsimp [normE] <;> omega
          · rcases piece_side hD.1 habD (hpc_mem i (by omega)) with h | h; · exact h
            exfalso; have h1 := h (u i) hu_i.1; have h2 := h (v i) hv_i.1
            have h3 := hI (u i) hu_i.2; have h4 := hI (v i) hv_i.2
            apply hne_ab; apply Prod.ext <;> dsimp [normE] <;> omega
        have hall_eq : ∀ k ≤ n, (∀ x ∈ pc 0, a ≤ x ∧ x ≤ b) ↔ (∀ x ∈ pc k, a ≤ x ∧ x ≤ b) := by
          intro k hk; induction k with
          | zero => rfl
          | succ m ih' => exact (ih' (by omega)).trans (hsame_step m (by omega))
        have hmem_pc : ∀ Q ∈ S, ∃ k ≤ n, Q = pc k := by
          intro Q hQ; rw [hS_eq] at hQ
          rcases Finset.mem_insert.1 hQ with rfl | hm
          · exact ⟨0, Nat.zero_le _, rfl⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
            have hi' := Finset.mem_range.1 hi
            exact ⟨i + 1, by omega, by dsimp only [pc]; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]⟩
        rcases piece_side hD.1 habD (hpc_mem 0 (Nat.zero_le _)) with h0I | h0O
        · left; intro Q hQ; obtain ⟨k, hk, rfl⟩ := hmem_pc Q hQ; exact (hall_eq k hk).1 h0I
        · right; intro Q hQ; obtain ⟨k, hk, rfl⟩ := hmem_pc Q hQ
          rcases piece_side hD.1 habD (hpc_mem k hk) with hkI | hkO
          · exfalso
            have h0I := (hall_eq k hk).2 hkI
            have hsub2 : pc 0 ⊆ {a, b} := fun x hx => by
              have h1 := h0I x hx; have h2 := h0O x hx; simp; omega
            have hc3 : (pc 0).card = 3 := card_tri htri
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · exact hkO
      let P1s := P.parts.filter fun S => ∀ Q ∈ S, ∀ x ∈ Q, a ≤ x ∧ x ≤ b
      let P2s := P.parts.filter fun S => ¬ (∀ Q ∈ S, ∀ x ∈ Q, a ≤ x ∧ x ≤ b)
      have hP1_disj : ∀ S ∈ P1s, ∀ Q ∈ S, ∀ x ∈ Q, a ≤ x ∧ x ≤ b := fun S hS => (Finset.mem_filter.1 hS).2
      have hP2_out : ∀ S ∈ P2s, ∀ Q ∈ S, ∀ x ∈ Q, x ≤ a ∨ b ≤ x := fun S hS => by
        obtain ⟨hm, hnot⟩ := Finset.mem_filter.1 hS
        exact (hS_side S hm).resolve_left hnot
      have ⟨hnc1, hnc2⟩ := subD_isNoncrossing hD.1 habD
      have hdisj_p := split_pieces_disjoint hD.1 habD
      have hmem_all : ∀ S ∈ P.parts, ∀ Q ∈ S, Q ∈ triangles N D ∪ quads N D := by
        intro S hS Q hQ; rw [← P.sup_parts]; exact Finset.mem_sup.2 ⟨S, hS, hQ⟩
      have hnot_both : ∀ Q ∈ triangles N D ∪ quads N D,
          (∀ x ∈ Q, a ≤ x ∧ x ≤ b) → ¬ (∀ x ∈ Q, x ≤ a ∨ b ≤ x) := by
        intro Q hQ h1 h2
        have hsub : Q ⊆ {a, b} := fun x hx => by have := h1 x hx; have := h2 x hx; simp; omega
        have hc3 : 3 ≤ Q.card := by
          rcases Finset.mem_union.1 hQ with ht | hq
          · rw [card_tri ht]
          · rw [card_quad hq]; omega
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      have hsup1 : (P1s.image (Finset.image (Finset.image (psi1 a)))).sup id =
          triangles (b - a + 1) (subD1 a b D) ∪ quads (b - a + 1) (subD1 a b D) := by
        ext Q1; simp only [Finset.mem_sup, Finset.mem_image, id_eq]; constructor
        · rintro ⟨_, ⟨S, hS, rfl⟩, hQ1⟩
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ1
          have hI := hP1_disj S hS Q hQ
          have himg : (Q.image (psi1 a)).image (phi1 a) = Q := by
            ext x; simp only [Finset.mem_image]; constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hI y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
            · intro hx; have := hI x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
          have hQm := hmem_all S (Finset.mem_filter.1 hS).1 Q hQ
          rcases Finset.mem_union.1 hQm with ht | hq
          · rw [split_triangles hD.1 habD] at ht; rcases Finset.mem_union.1 ht with hl | hr
            · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
              exact Finset.mem_union_left _ (Finset.image_injective (phi1_strictMono a).injective (hTeq.trans himg.symm) ▸ hT)
            · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
              have hsub2 : Q ⊆ {a, b} := fun x hx => by
                have hx' := hI x hx; rw [← hTeq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
                simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
              have hc3 : 3 ≤ Q.card := by rw [← hTeq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective, card_tri hT]
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · rw [split_quads hD.1 habD] at hq; rcases Finset.mem_union.1 hq with hl | hr
            · obtain ⟨R, hR, hReq⟩ := Finset.mem_image.1 hl
              exact Finset.mem_union_right _ (Finset.image_injective (phi1_strictMono a).injective (hReq.trans himg.symm) ▸ hR)
            · exfalso; obtain ⟨R, hR, hReq⟩ := Finset.mem_image.1 hr
              have hsub2 : Q ⊆ {a, b} := fun x hx => by
                have hx' := hI x hx; rw [← hReq] at hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
                simp; dsimp [phi2] at hx' ⊢; split_ifs at hx' ⊢ <;> omega
              have hc4 : 3 ≤ Q.card := by rw [← hReq, Finset.card_image_of_injective _ (phi2_strictMono a b).injective, card_quad hR]; omega
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        · intro hQ1
          let Q := Q1.image (phi1 a)
          have hQm : Q ∈ triangles N D ∪ quads N D := by
            rcases Finset.mem_union.1 hQ1 with ht | hq
            · exact Finset.mem_union_left _ ((Finset.ext_iff.1 (split_triangles hD.1 habD) Q).2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨Q1, ht, rfl⟩)))
            · exact Finset.mem_union_right _ ((Finset.ext_iff.1 (split_quads hD.1 habD) Q).2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨Q1, hq, rfl⟩)))
          have hm : Q ∈ P.parts.sup id := by rw [P.sup_parts]; exact hQm
          obtain ⟨S, hS, hQS⟩ := Finset.mem_sup.1 hm
          have hI_Q : ∀ x ∈ Q, a ≤ x ∧ x ≤ b := fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
            have hy' : y < b - a + 1 := by
              rcases Finset.mem_union.1 hQ1 with ht | hq
              · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1 hy)
              · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hq).1 hy)
            dsimp [phi1]; omega
          have hS1 : S ∈ P1s := Finset.mem_filter.2 ⟨hS, (hS_side S hS).resolve_right fun hO => hnot_both Q hQm hI_Q (hO Q hQS)⟩
          have hback : Q.image (psi1 a) = Q1 := by ext y; simp [Q, phi1, psi1]
          exact ⟨S.image (Finset.image (psi1 a)), ⟨S, hS1, rfl⟩, Finset.mem_image.2 ⟨Q, hQS, hback⟩⟩
      have hsup2 : (P2s.image (Finset.image (Finset.image (psi2 a b)))).sup id =
          triangles (N + 1 - (b - a)) (subD2 a b D) ∪ quads (N + 1 - (b - a)) (subD2 a b D) := by
        ext Q2; simp only [Finset.mem_sup, Finset.mem_image, id_eq]; constructor
        · rintro ⟨_, ⟨S, hS, rfl⟩, hQ2⟩
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ2
          have hO := hP2_out S hS Q hQ
          have himg : (Q.image (psi2 a b)).image (phi2 a b) = Q := by
            ext x; simp only [Finset.mem_image]; constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hO y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
            · intro hx; have := hO x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
          have hQm := hmem_all S (Finset.mem_filter.1 hS).1 Q hQ
          rcases Finset.mem_union.1 hQm with ht | hq
          · rw [split_triangles hD.1 habD] at ht; rcases Finset.mem_union.1 ht with hl | hr
            · exfalso; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hl
              have hsub2 : Q ⊆ {a, b} := fun x hx => by
                have hx' := hO x hx; rw [← hTeq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hz)
                simp; dsimp [phi1] at hx' ⊢; omega
              have hc3 : 3 ≤ Q.card := by rw [← hTeq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_tri hT]
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
            · obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.1 hr
              exact Finset.mem_union_left _ (Finset.image_injective (phi2_strictMono a b).injective (hTeq.trans himg.symm) ▸ hT)
          · rw [split_quads hD.1 habD] at hq; rcases Finset.mem_union.1 hq with hl | hr
            · exfalso; obtain ⟨R, hR, hReq⟩ := Finset.mem_image.1 hl
              have hsub2 : Q ⊆ {a, b} := fun x hx => by
                have hx' := hO x hx; rw [← hReq] at hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
                have hz' := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hR).1 hz)
                simp; dsimp [phi1] at hx' ⊢; omega
              have hc4 : 3 ≤ Q.card := by rw [← hReq, Finset.card_image_of_injective _ (phi1_strictMono a).injective, card_quad hR]; omega
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
            · obtain ⟨R, hR, hReq⟩ := Finset.mem_image.1 hr
              exact Finset.mem_union_right _ (Finset.image_injective (phi2_strictMono a b).injective (hReq.trans himg.symm) ▸ hR)
        · intro hQ2
          let Q := Q2.image (phi2 a b)
          have hQm : Q ∈ triangles N D ∪ quads N D := by
            rcases Finset.mem_union.1 hQ2 with ht | hq
            · exact Finset.mem_union_left _ ((Finset.ext_iff.1 (split_triangles hD.1 habD) Q).2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨Q2, ht, rfl⟩)))
            · exact Finset.mem_union_right _ ((Finset.ext_iff.1 (split_quads hD.1 habD) Q).2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨Q2, hq, rfl⟩)))
          have hm : Q ∈ P.parts.sup id := by rw [P.sup_parts]; exact hQm
          obtain ⟨S, hS, hQS⟩ := Finset.mem_sup.1 hm
          have hO_Q : ∀ x ∈ Q, x ≤ a ∨ b ≤ x := fun x hx => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx; dsimp [phi2]; split_ifs <;> omega
          have hS2 : S ∈ P2s := Finset.mem_filter.2 ⟨hS, fun hI => hnot_both Q hQm (hI Q hQS) hO_Q⟩
          have hback : Q.image (psi2 a b) = Q2 := by
            ext y; simp only [Q, Finset.mem_image]; constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [show psi2 a b (phi2 a b z) = z by dsimp [phi2, psi2]; split_ifs <;> omega]
            · intro hy; exact ⟨phi2 a b y, ⟨y, hy, rfl⟩, by dsimp [phi2, psi2]; split_ifs <;> omega⟩
          exact ⟨S.image (Finset.image (psi2 a b)), ⟨S, hS2, rfl⟩, Finset.mem_image.2 ⟨Q, hQS, hback⟩⟩
      let P1 : Finpartition (triangles (b - a + 1) (subD1 a b D) ∪ quads (b - a + 1) (subD1 a b D)) :=
        { parts := P1s.image (Finset.image (Finset.image (psi1 a)))
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hne
            obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.1 hA
            obtain ⟨S2, hS2, rfl⟩ := Finset.mem_image.1 hB
            have hS12 : S1 ≠ S2 := fun h => hne (by rw [h])
            change Disjoint _ _; rw [Finset.disjoint_left]; intro Q1 h1 h2
            obtain ⟨R1, hR1, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨R2, hR2, heq⟩ := Finset.mem_image.1 h2
            have hi1 : (R1.image (psi1 a)).image (phi1 a) = R1 := by
              ext x; simp only [Finset.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hP1_disj S1 hS1 R1 hR1 y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
              · intro hx; have := hP1_disj S1 hS1 R1 hR1 x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
            have hi2 : (R2.image (psi1 a)).image (phi1 a) = R2 := by
              ext x; simp only [Finset.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hP1_disj S2 hS2 R2 hR2 y hy; rwa [show phi1 a (psi1 a y) = y by dsimp [phi1, psi1]; omega]
              · intro hx; have := hP1_disj S2 hS2 R2 hR2 x hx; exact ⟨psi1 a x, ⟨x, hx, rfl⟩, by dsimp [phi1, psi1]; omega⟩
            have hReq : R1 = R2 := by rw [← hi1, ← heq, hi2]
            exact Finset.disjoint_left.1 (P.disjoint (Finset.mem_filter.1 hS1).1 (Finset.mem_filter.1 hS2).1 hS12) hR1 (hReq ▸ hR2)
          sup_parts := hsup1
          bot_notMem := by
            simp only [Finset.mem_image, not_exists, not_and]; intro S hS hemp
            exact P.bot_notMem (by
              have : S = ∅ := Finset.eq_empty_of_forall_notMem fun Q hQ => by
                have := hemp ▸ Finset.mem_image_of_mem (Finset.image (psi1 a)) hQ; exact Finset.notMem_empty _ this
              change (∅ : Finset (Finset ℕ)) ∈ P.parts
              exact this ▸ (Finset.mem_filter.1 hS).1) }
      let P2 : Finpartition (triangles (N + 1 - (b - a)) (subD2 a b D) ∪ quads (N + 1 - (b - a)) (subD2 a b D)) :=
        { parts := P2s.image (Finset.image (Finset.image (psi2 a b)))
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hne
            obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.1 hA
            obtain ⟨S2, hS2, rfl⟩ := Finset.mem_image.1 hB
            have hS12 : S1 ≠ S2 := fun h => hne (by rw [h])
            change Disjoint _ _; rw [Finset.disjoint_left]; intro Q2 h1 h2
            obtain ⟨R1, hR1, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨R2, hR2, heq⟩ := Finset.mem_image.1 h2
            have hi1 : (R1.image (psi2 a b)).image (phi2 a b) = R1 := by
              ext x; simp only [Finset.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hP2_out S1 hS1 R1 hR1 y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
              · intro hx; have := hP2_out S1 hS1 R1 hR1 x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
            have hi2 : (R2.image (psi2 a b)).image (phi2 a b) = R2 := by
              ext x; simp only [Finset.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := hP2_out S2 hS2 R2 hR2 y hy; rwa [show phi2 a b (psi2 a b y) = y by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega]
              · intro hx; have := hP2_out S2 hS2 R2 hR2 x hx; exact ⟨psi2 a b x, ⟨x, hx, rfl⟩, by dsimp [phi2, psi2]; rcases this with h' | h' <;> split_ifs <;> omega⟩
            have hReq : R1 = R2 := by rw [← hi1, ← heq, hi2]
            exact Finset.disjoint_left.1 (P.disjoint (Finset.mem_filter.1 hS1).1 (Finset.mem_filter.1 hS2).1 hS12) hR1 (hReq ▸ hR2)
          sup_parts := hsup2
          bot_notMem := by
            simp only [Finset.mem_image, not_exists, not_and]; intro S hS hemp
            exact P.bot_notMem (by
              have : S = ∅ := Finset.eq_empty_of_forall_notMem fun Q hQ => by
                have := hemp ▸ Finset.mem_image_of_mem (Finset.image (psi2 a b)) hQ; exact Finset.notMem_empty _ this
              change (∅ : Finset (Finset ℕ)) ∈ P.parts
              exact this ▸ (Finset.mem_filter.1 hS).1) }
      have hdis1 : IsDissection (b - a + 1) (subD1 a b D) := by
        refine ⟨hnc1, ?_⟩
        have h1_sum := card_pieces_le (by omega) hnc1
        have h2_sum := card_pieces_le (by omega) hnc2
        have htc : (triangles N D).card = (triangles (b - a + 1) (subD1 a b D)).card + (triangles (N + 1 - (b - a)) (subD2 a b D)).card := by
          rw [split_triangles hD.1 habD, Finset.card_union_of_disjoint (hdisj_p.mono (Finset.image_subset_image Finset.subset_union_left) (Finset.image_subset_image Finset.subset_union_left)),
              Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
              Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
        have hqc : (quads N D).card = (quads (b - a + 1) (subD1 a b D)).card + (quads (N + 1 - (b - a)) (subD2 a b D)).card := by
          rw [split_quads hD.1 habD, Finset.card_union_of_disjoint (hdisj_p.mono (Finset.image_subset_image Finset.subset_union_right) (Finset.image_subset_image Finset.subset_union_right)),
              Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
              Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
        have := hD.2; omega
      have hdis2 : IsDissection (N + 1 - (b - a)) (subD2 a b D) := by
        refine ⟨hnc2, ?_⟩
        have htc : (triangles N D).card = (triangles (b - a + 1) (subD1 a b D)).card + (triangles (N + 1 - (b - a)) (subD2 a b D)).card := by
          rw [split_triangles hD.1 habD, Finset.card_union_of_disjoint (hdisj_p.mono (Finset.image_subset_image Finset.subset_union_left) (Finset.image_subset_image Finset.subset_union_left)),
              Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
              Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
        have hqc : (quads N D).card = (quads (b - a + 1) (subD1 a b D)).card + (quads (N + 1 - (b - a)) (subD2 a b D)).card := by
          rw [split_quads hD.1 habD, Finset.card_union_of_disjoint (hdisj_p.mono (Finset.image_subset_image Finset.subset_union_right) (Finset.image_subset_image Finset.subset_union_right)),
              Finset.card_image_of_injective _ (Finset.image_injective (phi1_strictMono a).injective),
              Finset.card_image_of_injective _ (Finset.image_injective (phi2_strictMono a b).injective)]
        have := hD.2; have := hdis1.2; omega
      obtain ⟨T1, hT1nc, hT1c, hT1u⟩ := ih (b - a + 1) (by omega) (subD1 a b D) _ (by omega) hdis1 (isFriezeOf_sub1 hD.1 habD hf)
        ⟨P1, fun A hA => by obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA; exact isTower_pull1 hD.1 habD (hP S (Finset.mem_filter.1 hS).1) (hP1_disj S hS)⟩
      obtain ⟨T2, hT2nc, hT2c, hT2u⟩ := ih (N + 1 - (b - a)) (by omega) (subD2 a b D) _ (by omega) hdis2 (isFriezeOf_sub2 hD.1 habD hf)
        ⟨P2, fun A hA => by obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA; exact isTower_pull2 hD.1 habD (hP S (Finset.mem_filter.1 hS).1) (hP2_out S hS)⟩
      let M1 := T1.image fun e => (phi1 a e.1, phi1 a e.2)
      let M2 := T2.image fun e => (phi2 a b e.1, phi2 a b e.2)
      have hM12 : Disjoint M1 M2 := by
        rw [Finset.disjoint_left]; intro e h1' h2'
        obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1'
        obtain ⟨e2, he2, heq⟩ := Finset.mem_image.1 h2'
        have d1 := hT1nc.1 e1 he1; have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal] at d1 d2
        rcases Prod.mk.inj heq with ⟨hx, hy⟩; dsimp [phi1, phi2] at hx hy; split_ifs at hx hy <;> omega
      have hnot1 : (a, b) ∉ M1 := by
        intro hm; obtain ⟨e1, he1, heq⟩ := Finset.mem_image.1 hm
        have d1 := hT1nc.1 e1 he1; dsimp [IsDiagonal] at d1
        rcases Prod.mk.inj heq with ⟨hx, hy⟩; dsimp [phi1] at hx hy; omega
      have hnot2 : (a, b) ∉ M2 := by
        intro hm; obtain ⟨e2, he2, heq⟩ := Finset.mem_image.1 hm
        have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal] at d2
        rcases Prod.mk.inj heq with ⟨hx, hy⟩; dsimp [phi2] at hx hy; split_ifs at hx hy <;> omega
      refine ⟨insert (a, b) (M1 ∪ M2), ?_, ?_, ?_⟩
      · constructor
        · intro e he; rcases Finset.mem_insert.1 he with rfl | hu
          · exact hd
          · rcases Finset.mem_union.1 hu with h1' | h2'
            · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1'
              have d1 := hT1nc.1 e1 he1; dsimp [IsDiagonal, phi1] at d1 ⊢; omega
            · obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 h2'
              have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal, phi2] at d2 ⊢; split_ifs <;> omega
        · intro e he e' he' hcr
          have hsub_side : ∀ x ∈ insert (a, b) (M1 ∪ M2), x = (a, b) ∨
              (a ≤ x.1 ∧ x.2 ≤ b ∧ x ≠ (a, b)) ∨
              ((x.2 ≤ a ∨ b ≤ x.1 ∨ (x.1 ≤ a ∧ b ≤ x.2)) ∧ x ≠ (a, b)) := by
            intro x hx; rcases Finset.mem_insert.1 hx with rfl | hu
            · exact Or.inl rfl
            · rcases Finset.mem_union.1 hu with h1' | h2'
              · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1'
                have d1 := hT1nc.1 e1 he1; dsimp [IsDiagonal, phi1] at d1 ⊢
                right; left; refine ⟨by omega, by omega, fun h0 => by rcases Prod.mk.inj h0 with ⟨_, _⟩; omega⟩
              · obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 h2'
                have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal, phi2] at d2 ⊢
                right; right; refine ⟨by split_ifs <;> omega, fun h0 => by rcases Prod.mk.inj h0 with ⟨_, _⟩; split_ifs at * <;> omega⟩
          rcases hsub_side e he with rfl | h1a | h2a <;> rcases hsub_side e' he' with rfl | h1b | h2b
          · omega
          · omega
          · omega
          · omega
          · rcases Finset.mem_insert.1 he with rfl | hu1; · omega
            rcases Finset.mem_union.1 hu1 with hm1 | hm1
            · rcases Finset.mem_insert.1 he' with rfl | hu2; · omega
              rcases Finset.mem_union.1 hu2 with hm2 | hm2
              · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hm1
                obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 hm2
                exact hT1nc.2 e1 he1 e2 he2 (by dsimp [phi1] at hcr; omega)
              · obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 hm2
                have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal, phi2] at d2 h1b; split_ifs at h1b <;> omega
            · obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 hm1
              have d2 := hT2nc.1 e2 he2; dsimp [IsDiagonal, phi2] at d2 h1a; split_ifs at h1a <;> omega
          · omega
          · omega
          · omega
          · rcases Finset.mem_insert.1 he with rfl | hu1; · omega
            rcases Finset.mem_union.1 hu1 with hm1 | hm1
            · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hm1
              have d1 := hT1nc.1 e1 he1; dsimp [IsDiagonal, phi1] at d1 h2a; omega
            · rcases Finset.mem_insert.1 he' with rfl | hu2; · omega
              rcases Finset.mem_union.1 hu2 with hm2 | hm2
              · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hm2
                have d1 := hT1nc.1 e1 he1; dsimp [IsDiagonal, phi1] at d1 h2b; omega
              · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hm1
                obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 hm2
                have hm := phi2_strictMono a b
                exact hT2nc.2 e1 he1 e2 he2 ⟨hm.lt_iff_lt.1 hcr.1, hm.lt_iff_lt.1 hcr.2.1, hm.lt_iff_lt.1 hcr.2.2⟩
      · rw [Finset.card_insert_of_notMem (by simp [hnot1, hnot2]), Finset.card_union_of_disjoint hM12,
            Finset.card_image_of_injective _ (fun x y h => by
              rcases Prod.mk.inj h with ⟨hx, hy⟩; ext <;> exact (phi1_strictMono a).injective (by assumption)),
            Finset.card_image_of_injective _ (fun x y h => by
              rcases Prod.mk.inj h with ⟨hx, hy⟩; ext <;> exact (phi2_strictMono a b).injective (by assumption))]
        omega
      · intro e he; rcases Finset.mem_insert.1 he with rfl | hu
        · rw [hf.1 a b ⟨by omega, hd.2.1, Or.inr (Or.inr habD)⟩]; exact isUnit_one
        · rcases Finset.mem_union.1 hu with h1' | h2'
          · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1'; exact hT1u e1 he1
          · obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 h2'; exact hT2u e2 he2

end OMA.Arxiv230700440H1

theorem OMA.solution : OMA.R_arxiv_2307_00440_c2_R1.H1 :=
  OMA.Arxiv230700440H1.H1_proof

