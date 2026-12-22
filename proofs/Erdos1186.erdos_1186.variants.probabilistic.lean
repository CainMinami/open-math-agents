import FormalConjectures.ErdosProblems.«1186»


/-!
# A strict finite bound for monochromatic progressions
The project credits @luciusacarr with the original result.
Retain the prior proof's count by restriction off a progression and injection
into ordered endpoints. A constant colouring witnesses strictness in averaging.
-/
-- Source: https://www.erdosproblems.com/1186
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b30a2461d03f943f0c574537237cf39e61aa3a4e/proofs/Erdos1186.erdos_1186.variants.probabilistic.lean (via LTS Wiki)
open Finset Filter
namespace OMA.Progressions
open Erdos1186

private def extC (n : ℕ) (g : Fin (n + 1) → Bool) (x : ℕ) : Bool :=
  if h : x < n + 1 then g ⟨x, h⟩ else true

private def aps (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + m * p.2 ≤ n

private lemma mono_card (n k a d : ℕ) (hd : 1 ≤ d) (h : a + (k - 1) * d ≤ n) :
    (univ.filter fun g : Fin (n + 1) → Bool => ∀ i < k, extC n g (a + i * d) = extC n g a).card * 2 ^ k ≤
      2 * 2 ^ (n + 1) := by
  classical
  have hlt (i : Fin k) : a + i.1 * d < n + 1 := by
    have := Nat.mul_le_mul_right d (show i.1 ≤ k - 1 by omega); omega
  have ha : a < n + 1 := by omega
  set S : Finset (Fin (n + 1)) := univ.image fun i : Fin k => ⟨a + i.1 * d, hlt i⟩
  have hSc : S.card = k := by
    rw [card_image_of_injective _ fun i j e => Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by simpa using e)),
      card_univ, Fintype.card_fin]
  let Φ : (Fin (n + 1) → Bool) → Bool × ((Sᶜ : Finset (Fin (n + 1))) → Bool) := fun g => (g ⟨a, ha⟩, fun j => g j.1)
  have hinj : Set.InjOn Φ ((univ.filter fun g : Fin (n + 1) → Bool =>
      ∀ i < k, extC n g (a + i * d) = extC n g a : Finset _) : Set _) := fun g hg g' hg' hΦ => by
    simp at hg hg'
    obtain ⟨h0, hr⟩ := Prod.mk.inj hΦ
    funext x
    by_cases hx : x ∈ S
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      have e1 := hg i i.2; have e2 := hg' i i.2
      simp only [extC, dif_pos (hlt i), dif_pos ha] at e1 e2; rw [e1, e2, h0]
    · exact congrFun hr ⟨x, mem_compl.2 hx⟩
  have hc := card_le_card_of_injOn (t := univ) Φ (fun _ _ => mem_univ _) hinj
  simp [hSc] at hc
  have hkn : k ≤ n + 1 := by simpa [hSc] using card_le_univ S
  calc _ ≤ (2 * 2 ^ (n + 1 - k)) * 2 ^ k := Nat.mul_le_mul_right _ hc
    _ = 2 * 2 ^ (n + 1) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]

private lemma aps_card (m n : ℕ) : (aps m n).card * m * 2 ≤ n * (n-1) := by
  let L := (Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => p.1 < p.2
  have hle : (aps m n ×ˢ range m).card ≤ L.card := card_le_card_of_injOn
    (fun x : (ℕ × ℕ) × ℕ => (x.1.1, x.1.1 + m * x.1.2 - x.2))
    (by rintro ⟨⟨a, d⟩, j⟩ hx; simp [aps, L] at hx ⊢
        have := Nat.le_mul_of_pos_right m hx.1.1.2.1; omega)
    (by rintro ⟨⟨a, d⟩, j⟩ hx ⟨⟨a', d'⟩, j'⟩ hx' hF
        simp [aps] at hx hx'
        dsimp at hF; obtain ⟨rfl, hy⟩ := Prod.mk.inj hF
        have := Nat.le_mul_of_pos_right m hx.1.1.2.1; have := Nat.le_mul_of_pos_right m hx'.1.1.2.1
        have hd : d = d' := by
          rcases lt_trichotomy d d' with h | h | h
          · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega
          · exact h
          · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega
        subst hd; congr 1; omega)
  rw [card_product, card_range] at hle
  have hL : L.card * 2 ≤ n * (n-1) := by
    rw [card_product_filter_lt, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right]
    exact Nat.div_mul_le_self _ 2
  exact (Nat.mul_le_mul_right 2 hle).trans hL

theorem strict {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    minMonoCount k n * 2^k * (k-1) < n*(n-1) := by
  classical
  let F (g : Fin (n+1) → Bool) := monoCount k n (extC n g)
  let P := aps (k-1) n
  have hsum g : F g = ∑ p ∈ P, if (∀ i < k, extC n g (p.1+i*p.2) = extC n g p.1) then 1 else 0 := by
    unfold F monoCount P aps
    rw [← filter_filter, card_filter]
  have total : (∑ g, F g) * 2^k ≤ P.card * 2 * 2^(n+1) := by
    simp only [hsum]
    rw [sum_comm,sum_mul,mul_assoc P.card,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    simp [P,aps] at hp
    rw [← card_filter]
    exact mono_card n k p.1 p.2 hp.1.2.1 hp.2
  by_contra! bad
  have cap : P.card * 2 * (k-1) ≤ n*(n-1) := by
    rw [mul_right_comm]
    exact aps_card _ _
  have base g (_ : g ∈ univ) : P.card * 2 ≤ F g * 2^k :=
    Nat.le_of_mul_le_mul_right ((cap.trans bad).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (minMonoCount_le _ _ _)))) (by omega)
  have peak : F (fun _ => true) = P.card := by simp [F,monoCount,extC,P,aps]
  have pos : 0 < P.card := by
    have hz : minMonoCount k n ≤ P.card := (minMonoCount_le _ _ _).trans_eq peak
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero fun e => by simp [e] at bad; omega) hz
  have pow : 2 < (2:ℕ)^k := by
    simpa using pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) (show 1 < k from hk)
  have low := sum_lt_sum base ⟨fun _ => true,mem_univ _,by rw [peak]; exact Nat.mul_lt_mul_of_pos_left pow pos⟩
  simp [← sum_mul] at low
  rw [mul_comm] at low
  exact low.not_ge total

end OMA.Progressions

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.probabilistic := by
  intro k hk
  apply liminf_le_of_le ⟨0,eventually_map.mpr (.of_forall fun _ => by positivity)⟩
  intro b hb
  obtain ⟨n,lo,hn⟩ := (hb.and (eventually_ge_atTop 2)).exists
  apply lo.trans
  have bound := (OMA.Progressions.strict hk hn).le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have bound := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at bound
  have : (1:ℝ) < k := by exact_mod_cast hk
  have : (1:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
