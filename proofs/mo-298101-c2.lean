import OMAStatements.S_mo_298101_c2
import Mathlib

namespace W298101

variable {R : Type*} [CommRing R]

/-- Comparability of two elements of `R` near the maximal ideal `m`, written inside `R`. -/
def Cmp (m : Ideal R) (a b : R) : Prop := ∃ s, s ∉ m ∧ ∃ c, s * a = c * b

theorem cmp_of_bezout [IsBezout R] (m : Ideal R) [hm : m.IsMaximal] (a b : R) :
    Cmp m a b ∨ Cmp m b a := by
  obtain ⟨d, hd⟩ := (IsBezout.iff_span_pair_isPrincipal.mp ‹_› a b).principal
  have hd' : (Ideal.span {a, b} : Ideal R) = Ideal.span {d} := hd
  have ha : a ∈ Ideal.span {d} := by rw [← hd']; exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span {d} := by rw [← hd']; exact Ideal.subset_span (by simp)
  have hdm : d ∈ Ideal.span {a, b} := by rw [hd']; exact Ideal.subset_span rfl
  obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hdm
  by_cases h : p * a' + q * b' ∈ m
  · left
    refine ⟨1 - (p * a' + q * b'), ?_, 0, ?_⟩
    · intro hw
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using add_mem hw h))
    · linear_combination (-a') * hpq
  · have h' : a' ∉ m ∨ b' ∉ m := by
      by_contra hc
      push Not at hc
      exact h (add_mem (m.mul_mem_left p hc.1) (m.mul_mem_left q hc.2))
    rcases h' with h1 | h1
    · right; exact ⟨a', h1, b', by ring⟩
    · left; exact ⟨b', h1, a', by ring⟩

theorem mem_of_cmp (m : Ideal R) [m.IsMaximal] (K : Ideal (Localization.AtPrime m)) (a b : R)
    (s t : m.primeCompl) (h : Cmp m a b)
    (hb : IsLocalization.mk' (Localization.AtPrime m) b t ∈ K) :
    IsLocalization.mk' (Localization.AtPrime m) a s ∈ K := by
  obtain ⟨s0, hs0, c, e⟩ := h
  have key : IsLocalization.mk' (Localization.AtPrime m) a s =
      IsLocalization.mk' (Localization.AtPrime m) (c * t) ((⟨s0, hs0⟩ : m.primeCompl) * s) *
        IsLocalization.mk' (Localization.AtPrime m) b t := by
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    linear_combination ((t : R) * s) * e
  rw [key]
  exact K.mul_mem_left _ hb

theorem total_of_cmp (m : Ideal R) [m.IsMaximal] (h : ∀ a b : R, Cmp m a b ∨ Cmp m b a)
    (I J : Ideal (Localization.AtPrime m)) : I ≤ J ∨ J ≤ I := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hxI, hxJ⟩ := SetLike.not_le_iff_exists.mp hc.1
  obtain ⟨y, hyJ, hyI⟩ := SetLike.not_le_iff_exists.mp hc.2
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
  rcases h a b with h1 | h1
  · exact hxJ (mem_of_cmp m J a b s t h1 hyJ)
  · exact hyI (mem_of_cmp m I b a t s h1 hxI)

theorem cmp_of_mem (m : Ideal R) [m.IsMaximal] (a b : R)
    (h : algebraMap R (Localization.AtPrime m) a ∈
      Ideal.span {algebraMap R (Localization.AtPrime m) b}) : Cmp m a b := by
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
  have e : algebraMap R (Localization.AtPrime m) (t * a) =
      algebraMap R (Localization.AtPrime m) (r * b) := by
    rw [map_mul, map_mul, ← hx, ← IsLocalization.mk'_spec (Localization.AtPrime m) r t]
    ring
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl _).mp e
  refine ⟨c * t, ?_, c * r, ?_⟩
  · exact (c * t).2
  · linear_combination hc

theorem cmp_of_total (m : Ideal R) [m.IsMaximal]
    (h : ∀ I J : Ideal (Localization.AtPrime m), I ≤ J ∨ J ≤ I) (a b : R) :
    Cmp m a b ∨ Cmp m b a := by
  rcases h (Ideal.span {algebraMap R (Localization.AtPrime m) a})
      (Ideal.span {algebraMap R (Localization.AtPrime m) b}) with h1 | h1
  · exact Or.inl (cmp_of_mem m a b (h1 (Ideal.subset_span rfl)))
  · exact Or.inr (cmp_of_mem m b a (h1 (Ideal.subset_span rfl)))

theorem principal_of_cmp (hfin : {m : Ideal R | m.IsMaximal}.Finite)
    (h : ∀ (m : Ideal R) [m.IsMaximal] (a b : R), Cmp m a b ∨ Cmp m b a) (a b : R) :
    (Ideal.span {a, b} : Ideal R).IsPrincipal := by
  classical
  have : Finite {m : Ideal R | m.IsMaximal} := hfin.to_subtype
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun i : {m : Ideal R | m.IsMaximal} => (i : Ideal R))) := by
    intro i j hij
    have hi : (i : Ideal R).IsMaximal := i.2
    have hj : (j : Ideal R).IsMaximal := j.2
    change IsCoprime (i : Ideal R) (j : Ideal R)
    exact Ideal.isCoprime_of_isMaximal (fun e => hij (Subtype.ext e))
  obtain ⟨t, ht⟩ := Ideal.exists_forall_sub_mem_ideal hcop
    (fun i => if Cmp (i : Ideal R) b a then 0 else 1)
  -- the generator
  let K : Ideal R :=
    { carrier := {r | r * a ∈ Ideal.span {a + t * b} ∧ r * b ∈ Ideal.span {a + t * b}}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, add_mul] at *
        exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *
        exact ⟨Ideal.mul_mem_left _ c hx.1, Ideal.mul_mem_left _ c hx.2⟩ }
  have hK : K = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K hne
    have htm := ht ⟨m, hm⟩
    simp only at htm
    by_cases hP : Cmp m b a
    · rw [if_pos hP, sub_zero] at htm
      obtain ⟨s, hs, c, e⟩ := hP
      have hu : (s + t * c) * s ∈ K := by
        refine ⟨Ideal.mem_span_singleton'.mpr ⟨s * s, ?_⟩,
          Ideal.mem_span_singleton'.mpr ⟨c * s, ?_⟩⟩
        · linear_combination (s * t) * e
        · linear_combination (-s) * e
      have hnu : (s + t * c) * s ∉ m := by
        intro hmem
        rcases hm.isPrime.mem_or_mem hmem with h1 | h1
        · exact hs (by simpa using sub_mem h1 (m.mul_mem_right c htm))
        · exact hs h1
      exact hnu (hKm hu)
    · rw [if_neg hP] at htm
      have hab : Cmp m a b := (h m a b).resolve_right hP
      obtain ⟨s, hs, c, e⟩ := hab
      have hc : c ∈ m := by
        by_contra hc
        exact hP ⟨c, hc, s, e.symm⟩
      have ht' : t ∉ m := by
        intro htmem
        exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using sub_mem htmem htm))
      have hu : (c + s * t) * s ∈ K := by
        refine ⟨Ideal.mem_span_singleton'.mpr ⟨c * s, ?_⟩,
          Ideal.mem_span_singleton'.mpr ⟨s * s, ?_⟩⟩
        · linear_combination (-(s * t)) * e
        · linear_combination s * e
      have hnu : (c + s * t) * s ∉ m := by
        intro hmem
        rcases hm.isPrime.mem_or_mem hmem with h1 | h1
        · have h2 : s * t ∈ m := by simpa using sub_mem h1 hc
          rcases hm.isPrime.mem_or_mem h2 with h3 | h3
          · exact hs h3
          · exact ht' h3
        · exact hs h1
      exact hnu (hKm hu)
  have h1 : (1 : R) ∈ K := by rw [hK]; trivial
  refine ⟨⟨a + t * b, ?_⟩⟩
  change (Ideal.span {a, b} : Ideal R) = Ideal.span {a + t * b}
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · simpa using h1.1
    · simpa using h1.2
  · rw [Ideal.span_le]
    rintro x rfl
    exact add_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ t (Ideal.subset_span (by simp)))

end W298101

theorem OMA.solution : type_of% @OMA.S_mo_298101_c2.main := by
  intro R _ hfin
  constructor
  · intro hB m _ I J
    exact W298101.total_of_cmp m (fun a b => W298101.cmp_of_bezout m a b) I J
  · intro h
    rw [IsBezout.iff_span_pair_isPrincipal]
    intro a b
    exact W298101.principal_of_cmp hfin (fun m _ a b => W298101.cmp_of_total m (h m) a b) a b
