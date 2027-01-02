import OMAReductions.R_oeis_a003016_R1
import Mathlib

/-!
For three equal interior entries, strict inequalities for discrete log
factorial slopes place successive rational secants in disjoint intervals.
Their determinant has absolute value at least one, while the change in
the bounding slopes is controlled by log differences. If W is the sum
of the row and column spans, the first column must be less than W³.
Selecting alternate entries therefore leaves a family with pairwise
cubic separation and at least half the original size.
-/

namespace OMA.R_oeis_a003016_R1_H1_R1

open Finset OMA.R_oeis_a003016_R1

def H1 : Prop :=
  ∀ r k s l : ℕ, 0 < k → k < l → 2*l ≤ s → r.choose k = s.choose l →
    s < r ∧
    ((r-s+(l-k):ℕ):ℝ)*(Real.log (r:ℝ) - Real.log ((r:ℝ)-k)) <
      ((l-k:ℕ):ℝ)*(Real.log (r:ℝ) - Real.log (k:ℝ)) ∧
    ((l-k:ℕ):ℝ)*(Real.log (s:ℝ) - Real.log (l:ℝ)) <
      ((r-s+(l-k):ℕ):ℝ)*(Real.log (s:ℝ) - Real.log ((s:ℝ)-l))

def H2 : Prop :=
  ∀ (u v b d : ℕ) (A B C D E F e : ℝ),
    0 < u → 0 < v → d ≤ v → 1/2 ≤ D → 0 < E → 0 ≤ e →
    u*A < b*D → b*E < u*B → v*B < d*E → d*F < v*C →
    C-A ≤ e → D-F ≤ e → 1 < 4*u*v*e

def H3 : Prop :=
  ∀ r k t m : ℕ, 0 < k → k ≤ m → 2*m ≤ t → t ≤ r →
    let e := ((r-t+(m-k):ℕ):ℝ) / k
    1/2 ≤ Real.log (r:ℝ) - Real.log (k:ℝ) ∧
    (Real.log (t:ℝ) - Real.log ((t:ℝ)-m)) -
      (Real.log (r:ℝ) - Real.log ((r:ℝ)-k)) ≤ e ∧
    (Real.log (r:ℝ) - Real.log (k:ℝ)) -
      (Real.log (t:ℝ) - Real.log (m:ℝ)) ≤ e

def H4 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ s : Finset (ℕ × ℕ),
    (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧
      rk.1.choose rk.2 = n ∧
      Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (rk.2 : ℝ)) →
    (∀ a ∈ s, ∀ b ∈ s, a.2 < b.2 → a.2 < (a.1-b.1+(b.2-a.2))^3) →
    s.card ≤ C

theorem triple_gap (h1 : H1) (h2 : H2) (h3 : H3)
    (r k s l t m : ℕ) (hk : 0 < k) (hkl : k < l) (hlm : l < m)
    (hs : 2*l ≤ s) (ht : 2*m ≤ t)
    (h12 : r.choose k = s.choose l) (h23 : s.choose l = t.choose m) :
    k < (r-t+(m-k))^3 := by
  obtain ⟨hr,hA,hB⟩ := h1 r k s l hk hkl hs h12
  obtain ⟨hst,hC,hD⟩ := h1 s l t m (by omega) hlm ht h23
  obtain ⟨hl,hu,hv⟩ := h3 r k t m hk (by omega) ht (by omega)
  have hE : 0 < Real.log (s:ℝ) - Real.log (l:ℝ) :=
    sub_pos.mpr (Real.log_lt_log (by exact_mod_cast (show 0 < l by omega)) (by exact_mod_cast (show l < s by omega)))
  let u := r-s+(l-k)
  let v := s-t+(m-l)
  let w := r-t+(m-k)
  have hw : w = u+v := by unfold w u v; omega
  have hsep : (1:ℝ) < 4*u*v*((w:ℝ)/k) := by
    refine h2 u v (l-k) (m-l)
      (Real.log (r:ℝ) - Real.log ((r:ℝ)-k))
      (Real.log (s:ℝ) - Real.log ((s:ℝ)-l))
      (Real.log (t:ℝ) - Real.log ((t:ℝ)-m))
      (Real.log (r:ℝ) - Real.log (k:ℝ))
      (Real.log (s:ℝ) - Real.log (l:ℝ))
      (Real.log (t:ℝ) - Real.log (m:ℝ)) ((w:ℝ)/k)
      (by unfold u; omega) (by unfold v; omega) (by unfold v; omega) hl hE
      (by positivity) hA hB hC hD hu hv
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hsep
  have hnat : k < 4*u*v*w := by exact_mod_cast hsep
  have hsq : 4*u*v ≤ w^2 := by
    rw [hw]
    have hh : 4*(u:ℤ)*v ≤ ((u:ℤ)+v)^2 := by nlinarith [sq_nonneg ((u:ℤ)-(v:ℤ))]
    exact_mod_cast hh
  exact hnat.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_right w hsq)

theorem thin_family (s : Finset (ℕ × ℕ))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, a.2 = b.2 → a = b)
    (gap : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a.2 < b.2 → b.2 < c.2 →
      a.2 < (a.1-c.1+(c.2-a.2))^3) :
    ∃ t ⊆ s, s.card ≤ 2*t.card ∧
      ∀ a ∈ t, ∀ b ∈ t, a.2 < b.2 → a.2 < (a.1-b.1+(b.2-a.2))^3 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ 1
    · refine ⟨s,Subset.rfl,by omega,?_⟩
      intro a ha b hb hab
      exact (hab.ne (congrArg Prod.snd (card_le_one.mp hs a ha b hb))).elim
    obtain ⟨x,hx,hxmin⟩ := exists_min_image s Prod.snd (card_pos.mp (by omega))
    have hc := card_erase_add_one hx
    obtain ⟨y,hy,hymin⟩ := exists_min_image (s.erase x) Prod.snd (card_pos.mp (by omega))
    let r := (s.erase x).erase y
    have hr : r ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    obtain ⟨t,ht,hsize,htgap⟩ := ih r hr
      (fun a ha b hb => hinj a (hr.1 ha) b (hr.1 hb))
      (fun a ha b hb c hc => gap a (hr.1 ha) b (hr.1 hb) c (hr.1 hc))
    have hsub : t ⊆ s := ht.trans hr.1
    have hxnot : x ∉ t := fun h => (mem_erase.mp (mem_erase.mp (ht h)).2).1 rfl
    refine ⟨insert x t,insert_subset hx hsub,?_,?_⟩
    · rw [card_insert_of_notMem hxnot]
      have hrsize : r.card+1 = (s.erase x).card := card_erase_add_one hy
      omega
    intro a hain b hbin hab
    rcases mem_insert.mp hbin with rfl|hb
    · exact (hab.not_ge (hxmin a ((insert_subset hx hsub) hain))).elim
    rcases mem_insert.mp hain with rfl|ha
    · have hys := (mem_erase.mp hy).2
      have hxy := lt_of_le_of_ne (hxmin _ hys) (fun h =>
        (mem_erase.mp hy).1 (hinj _ hx _ hys h).symm)
      have hyb := lt_of_le_of_ne (hymin b (mem_erase.mp (ht hb)).2)
        (fun h => (mem_erase.mp (ht hb)).1 (hinj _ hys _ (hsub hb) h).symm)
      exact gap _ hx _ hys _ (hsub hb) hxy hyb
    exact htgap a ha b hb hab

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003016_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨C,hC⟩ := h4
  refine ⟨2*C,?_⟩
  intro n hn s hs
  have hinj : ∀ a ∈ s, ∀ b ∈ s, a.2 = b.2 → a = b := by
    intro a ha b hb he
    obtain ⟨_,hk,hka,hva,_⟩ := hs a ha
    obtain ⟨_,_,hkb,hvb,_⟩ := hs b hb
    rw [← he] at hvb
    exact Prod.ext (choose_row_inj (by omega) (by omega) (by omega)
      (hva.trans hvb.symm)) he
  have gap : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a.2 < b.2 → b.2 < c.2 →
      a.2 < (a.1-c.1+(c.2-a.2))^3 := by
    intro a ha b hb c hc hab hbc
    obtain ⟨_,hk,_,hva,_⟩ := hs a ha
    obtain ⟨_,_,hl,hvb,_⟩ := hs b hb
    obtain ⟨_,_,hm,hvc,_⟩ := hs c hc
    exact triple_gap h1 h2 h3 a.1 a.2 b.1 b.2 c.1 c.2 (by omega) hab hbc hl hm
      (hva.trans hvb.symm) (hvb.trans hvc.symm)
  obtain ⟨t,ht,hsize,hg⟩ := thin_family s hinj gap
  exact hsize.trans (Nat.mul_le_mul_left _ (hC n hn t (fun a ha => hs a (ht ha)) hg))

end OMA.R_oeis_a003016_R1_H1_R1
