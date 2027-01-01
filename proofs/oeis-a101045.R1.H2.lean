import OMAReductions.R_oeis_a101045_R1

open scoped Classical
open OMA.S_oeis_a101045 Finset

namespace Coverage101045

private lemma firstGap (x : ℕ) :
    sInf {m : ℕ |
      (∃ p : ℕ, p.Prime ∧ (p+2*m).Prime) ∧
      ∀ q : ℕ, q ≤ x → q.Prime → ¬ (q+2*m).Prime} =
      sInf {m : ℕ | x < lp m} := by
  congr 1
  ext m
  let S := {p : ℕ | p.Prime ∧ (p+2*m).Prime}
  change ((∃ p : ℕ, p.Prime ∧ (p+2*m).Prime) ∧ _) ↔ x < sInf S
  constructor
  · rintro ⟨⟨p,hp,hq⟩,h⟩
    have hmin : sInf S ∈ S := Nat.sInf_mem ⟨p,hp,hq⟩
    exact lt_of_not_ge fun e => h _ e hmin.1 hmin.2
  · intro h
    have ne : S.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he,Nat.sInf_empty] at h
      omega
    refine ⟨ne,fun q hq hp hr => h.not_ge ?_⟩
    exact (Nat.sInf_le (show q ∈ S from ⟨hp,hr⟩)).trans hq

private lemma notZero : ¬ isRecord 0 := by
  rintro ⟨m,hm,prev⟩
  have hm0 : m = 0 := by
    by_contra! h
    have := prev 0 (by omega)
    omega
  subst m
  have : (lp 0).Prime ∧ (lp 0 + 2*0).Prime :=
    Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ (p+2*0).Prime}) ⟨2,by decide,by decide⟩
  have := this.1.pos
  omega

end Coverage101045

open Coverage101045

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a101045_R1.H2 := by
  intro h
  let G := fun x : ℕ => sInf {m : ℕ | x < lp m}
  have occurs (x : ℕ) : x < lp (G x) := by
    obtain ⟨m,hm⟩ := h x
    exact Nat.sInf_mem (s := {m | x < lp m}) ⟨m,hm⟩
  have le {x m : ℕ} (hm : x < lp m) : G x ≤ m :=
    Nat.sInf_le (show m ∈ {j | x < lp j} from hm)
  have mono : Monotone G := fun i j hij => le (hij.trans_lt (occurs j))
  have prev {x i : ℕ} (hi : i < G x) : lp i ≤ x :=
    le_of_not_gt fun ht => hi.not_ge (le ht)
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro x
    exact ⟨lp (G x),⟨G x,rfl,fun i hi => (prev hi).trans_lt (occurs x)⟩,occurs x⟩
  have jump (x : ℕ) : isRecord (x+1) ↔ G x < G (x+1) := by
    constructor
    · rintro ⟨m,hm,prior⟩
      have hn : G x ≤ m := le (by omega)
      have hlt : m < G (x+1) := by
        have hg := occurs (x+1)
        rcases lt_trichotomy (G (x+1)) m with hy|hy|hy
        · exact (hg.not_ge (prior _ hy).le).elim
        · rw [hy] at hg; omega
        · exact hy
      exact hn.trans_lt hlt
    · intro hj
      have he : lp (G x) = x+1 := le_antisymm (prev hj) (occurs x)
      exact ⟨G x,he,fun _ hi => Nat.lt_succ_of_le (prev hi)⟩
  change ∀ X : ℕ, 0 < X → ((Finset.range X).image
    (fun x : ℕ => sInf {m : ℕ |
      (∃ p : ℕ, p.Prime ∧ (p+2*m).Prime) ∧
      ∀ q : ℕ, q ≤ x → q.Prime → ¬ (q+2*m).Prime})).card = Nat.count isRecord X + 1
  simp_rw [firstGap]
  change ∀ X : ℕ, 0 < X → ((Finset.range X).image G).card = Nat.count isRecord X + 1
  rintro (_|n) hn
  · omega
  clear hn
  induction n with
  | zero =>
    rw [Nat.count_succ,Nat.count_zero,if_neg notZero]
    simp
  | succ n ih =>
    rw [Nat.count_succ,range_add_one,image_insert]
    by_cases hp : isRecord (n+1)
    · have hs : G (n+1) ∉ (Finset.range (n+1)).image G := by
        intro he
        obtain ⟨j,hj,he⟩ := mem_image.mp he
        have := mono (show j ≤ n from Nat.le_of_lt_succ (mem_range.mp hj))
        exact ((jump n).mp hp).not_ge (he ▸ this)
      rw [if_pos hp,card_insert_of_notMem hs,ih]
    · have he : G n = G (n+1) := le_antisymm (mono (by omega))
        (le_of_not_gt fun h => hp ((jump n).mpr h))
      have hmem : G (n+1) ∈ (Finset.range (n+1)).image G :=
        mem_image.mpr ⟨n,mem_range.mpr (by omega),he⟩
      rw [if_neg hp,insert_eq_of_mem hmem,ih,add_zero]

