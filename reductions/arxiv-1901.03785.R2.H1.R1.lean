import OMAReductions.R_arxiv_1901_03785_R2

/-!
# Counting shared endpoints by sliding windows

Credit: @djinyus
Source: https://arxiv.org/abs/1901.03785 (Section 4, via reduction R2).

At scale X = 2^m use a length unit L based on the empirical mean spacing
up to X. The two gap witnesses supply a lower bound for the comparison
annulus. An adjacent pair beating it gives L+1 different open windows
of width 7L with exactly one start. These blocks of centers are disjoint.
A budget of 2L therefore permits at most one such pair on this scale.

Both distribution estimates below are conjectural. Neither refers to
record events. Finite sets of starts are handled unconditionally.
-/

namespace OMA.R_arxiv_1901_03785_R2_H1_R1
open Filter Finset
open scoped Classical

/-- Two earlier bands each contain the end of a gap of length at least 4L. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ H : Finset ℕ, H.card = k → 0 ∈ H →
      (∀ l : ℕ, l.Prime → ∃ c : Fin l, ∀ h ∈ H, ¬ l ∣ c.val + h) →
      ∀ q r : ℕ, 1 ≤ r → r < q → r.Coprime q →
        (∀ h ∈ H, (r + h).Coprime q) →
        let S := fun p : ℕ => p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
          (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)
        let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
        {p | S p}.Infinite → ∀ᶠ m : ℕ in atTop,
          let X := 2^m
          let N := ((Finset.range (X+1)).filter S).card
          let L := max 1 (m*X/(8*N))
          (∃ v w, 3*X ≤ 8*w ∧ 2*w ≤ X ∧ G v w ∧ 4*L ≤ w-v) ∧
          (∃ v w, X ≤ 2*w ∧ 4*w ≤ 3*X ∧ G v w ∧ 4*L ≤ w-v)

/-- An aggregate bound on windows containing exactly one start. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ H : Finset ℕ, H.card = k → 0 ∈ H →
      (∀ l : ℕ, l.Prime → ∃ c : Fin l, ∀ h ∈ H, ¬ l ∣ c.val + h) →
      ∀ q r : ℕ, 1 ≤ r → r < q → r.Coprime q →
        (∀ h ∈ H, (r + h).Coprime q) →
        let S := fun p : ℕ => p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
          (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)
        {p | S p}.Infinite → ∀ᶠ m : ℕ in atTop,
          let X := 2^m
          let N := ((Finset.range (X+1)).filter S).card
          let L := max 1 (m*X/(8*N))
          ((range (2*X)).filter (fun i : ℕ => ∃ a : ℕ, S a ∧ i < a+4*L ∧ a < i+3*L ∧
            ∀ z, S z → i < z+4*L → z < i+3*L → z = a)).card ≤ 2*L

theorem onePerBand (S : ℕ → Prop) (X L : ℕ) (hL : 0 < L) :
    let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
    let D := (range (2*X)).filter (fun i : ℕ => ∃ a : ℕ, S a ∧ i < a+4*L ∧ a < i+3*L ∧
            ∀ z, S z → i < z+4*L → z < i+3*L → z = a)
    let E := fun b : ℕ => ∃ a t u : ℕ, G a b ∧ G t u ∧ u = a ∧
      b < 2*u ∧ u-t < b-a ∧ b-a < 2*(u-t) ∧
      ∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t
    ((∃ v w, 3*X ≤ 8*w ∧ 2*w ≤ X ∧ G v w ∧ 4*L ≤ w-v) ∧
      (∃ v w, X ≤ 2*w ∧ 4*w ≤ 3*X ∧ G v w ∧ 4*L ≤ w-v)) →
    D.card ≤ 2*L →
    ∀ b c, X ≤ b → b < 2*X → E b → X ≤ c → c < 2*X → E c → b = c := by
  intro G D E bands budget
  have block (b) (lo : X ≤ b) (hi : b < 2*X) (hb : E b) :
      ∃ a, G a b ∧ a+L < b ∧ Icc a (a+L) ⊆ D := by
    obtain ⟨a,t,u,g,h,heq,_,inc,_,win⟩ := hb
    subst a
    have big : 4*L < u-t := by
      by_cases split : 2*b ≤ 3*X
      · obtain ⟨v,w,p,q,f,r⟩ := bands.1
        exact r.trans_lt (win v w (by omega) (by omega) f)
      · obtain ⟨v,w,p,q,f,r⟩ := bands.2
        exact r.trans_lt (win v w (by omega) (by omega) f)
    refine ⟨u,g,by omega,?_⟩
    intro i hi'
    obtain ⟨p,q⟩ := mem_Icc.mp hi'
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),u,g.2.1,by omega,by omega,?_⟩
    intro z hz hleft hright
    rcases lt_trichotomy z u with lt|eq|gt
    · exact (h.2.2.2 z (by omega) lt hz).elim
    · exact eq
    · exact (g.2.2.2 z gt (by omega) hz).elim
  have ordered (b c) (lo : X ≤ b) (hi : b < 2*X) (hb : E b)
      (lo' : X ≤ c) (hi' : c < 2*X) (hc : E c) (bc : b < c) : False := by
    obtain ⟨a,g,ha,p⟩ := block b lo hi hb
    obtain ⟨d,f,_,q⟩ := block c lo' hi' hc
    have bd : b ≤ d := le_of_not_gt fun h => f.2.2.2 b h bc g.2.2.1
    have dis : Disjoint (Icc a (a+L)) (Icc d (d+L)) := by
      apply disjoint_left.mpr
      intro i h k
      have := (mem_Icc.mp h).2
      have := (mem_Icc.mp k).1
      omega
    have count := (card_le_card (union_subset p q)).trans budget
    rw [card_union_of_disjoint dis, Nat.card_Icc, Nat.card_Icc] at count
    omega
  intro b c l h p u v q
  exact le_antisymm (le_of_not_gt (ordered c b u v q l h p))
    (le_of_not_gt (ordered b c l h p u v q))

/-- The finite exceptional prefix only affects the threshold for x. -/
theorem dyadicCount (E : ℕ → Prop)
    (h : ∀ᶠ m : ℕ in atTop, ∀ b c, 2^m ≤ b → b < 2*2^m → E b →
      2^m ≤ c → c < 2*2^m → E c → b = c) :
    ∀ᶠ x : ℝ in atTop, ({b : ℕ | (b : ℝ) ≤ x ∧ E b}.ncard : ℝ) ≤
      (3 / Real.log 2) * Real.log x := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  let T : ℕ := 2^M
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((2 : ℝ)^T)]
    with x hx hT
  let R := {b : ℕ | (b : ℝ) ≤ x ∧ E b}
  let idx (b : ℕ) := if b < T then b else T + Nat.log 2 b
  have maps (b) (hb : b ∈ R) : idx b ∈ Set.Iic (T + Nat.log 2 ⌊x⌋₊) := by
    have le := Nat.log_mono_right (b := 2) (Nat.le_floor hb.1)
    change idx b ≤ _
    unfold idx
    split <;> omega
  have inj : Set.InjOn idx R := by
    intro b hb c hc eq
    unfold idx at eq
    split at eq <;> split at eq <;> try omega
    have bt : 2^M ≤ b := by change T ≤ b; omega
    have ct : 2^M ≤ c := by change T ≤ c; omega
    have pos : 0 < (2:ℕ)^M := by positivity
    have same : Nat.log 2 b = Nat.log 2 c := by omega
    have band (n : ℕ) (hn : 0 < n) :
        2^Nat.log 2 n ≤ n ∧ n < 2*2^Nat.log 2 n := by
      exact ⟨Nat.pow_log_le_self 2 hn.ne',
        by simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩
    obtain ⟨lb,ub⟩ := band b (pos.trans_le bt)
    have sc := band c (pos.trans_le ct)
    rw [← same] at sc
    exact hM (Nat.log 2 b) (Nat.le_log_of_pow_le (by decide) bt)
      b c lb ub hb.2 sc.1 sc.2 hc.2
  have card := Set.ncard_le_ncard_of_injOn idx maps inj (Set.finite_Iic _)
  rw [Set.ncard_Iic_nat] at card
  have p : 2^T ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have cut : T ≤ Nat.log 2 ⌊x⌋₊ := Nat.le_log_of_pow_le (by decide) p
  have tot : R.ncard ≤ 2 * Nat.log 2 ⌊x⌋₊ + 1 := by omega
  refine le_trans ?_ (OMA.R_arxiv_1901_03785_R2.scalesBound hx)
  exact_mod_cast tot

theorem main : H1 → H2 → OMA.R_arxiv_1901_03785_R2.H1 := by
  intro h₁ h₂ k hk
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / Real.log 2, by positivity, ?_⟩
  intro H hH h0 ha q r hr hq hc hh S G
  let E := fun b : ℕ => ∃ a t u : ℕ, G a b ∧ G t u ∧ u = a ∧
      b < 2*u ∧ u-t < b-a ∧ b-a < 2*(u-t) ∧
      ∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t
  apply dyadicCount E
  by_cases inf : {p | S p}.Infinite
  · filter_upwards [h₁ k hk H hH h0 ha q r hr hq hc hh inf,
      h₂ k hk H hH h0 ha q r hr hq hc hh inf] with m gaps count
    let X := 2^m
    let N := ((range (X+1)).filter S).card
    exact onePerBand S X (max 1 (m*X/(8*N))) (by omega) gaps count
  · have fin : {p | S p}.Finite := Set.not_infinite.mp inf
    obtain ⟨N,hN⟩ := fin.bddAbove
    filter_upwards [eventually_ge_atTop N] with m hm
    intro b c lb _ hb
    obtain ⟨a,_,_,g,_⟩ := hb
    have le : b ≤ N := hN (show b ∈ {p | S p} from g.2.2.1)
    have := Nat.lt_two_pow_self (n := m)
    omega

end OMA.R_arxiv_1901_03785_R2_H1_R1
