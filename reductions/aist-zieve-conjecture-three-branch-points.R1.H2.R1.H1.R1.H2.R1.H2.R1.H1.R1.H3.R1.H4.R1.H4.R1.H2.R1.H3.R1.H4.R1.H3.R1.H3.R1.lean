import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H4.R1.H3.R1.H3.R1 for F3-A b4_cge5_clean2 Terminal Cert

Splits `H_clean2_term_cert` directly into universal `H1` (`Dm <= 2`) and `H2` (`Dm >= 3`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Universal F3-A low-regime Dm <= 2 theta-certificate producer. -/
def H1 : Prop :=
  ∀ (n p q t sr b₁ c₁ : ℕ) (D : Bool → Fin (n + 3) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
  let M := n + 3; let df s := ∑ i, (O s i).sum
  2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
  (∀ s i, 2 ≤ D s i ∧ ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ 2) →
  (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (O s i).sum ≥ (O s j).sum) →
  (∀ s, 3 ≤ D s 0) → (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
  p + q + t = 2 * M + 1 + df true + df false + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  (∀ s i, D s i = 2 → 2 * (O s i).sum ≤ df s + 2) →
  ((∃ s, ∀ i, D s i = 2 → (O s i).count 1 = 0 → O s i = []) ∨ D true 0 ≤ 4 ∨ D false 0 ≤ 4) →
  (df true + df false = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
  ¬((∀ s i, D s i = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
  (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
  ∃ (π : Bool → Perm (Fin M)) (d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ)
    (j : Bool → Fin (n + 2)) (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ)
    (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
    let U k := univ.filter (P · = k); let o s i := O s (π s i); let d s i := D s (π s i)
    let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((o s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
    (∀ s i, (tg s i).length = (o s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
    (0 < e0 true → 0 < e0 false → j true ≠ j false) ∧ d0 + e0 true + e0 false + (∑ u, di u) = sr ∧
    k0 true + (∑ u, ek true u) = c₁ ∧ k0 false + (∑ u, ek false u) = b₁ ∧ (∀ s, 3 + d0 + e0 s + k0 s = d s 0) ∧
    (∀ s u, 2 + di u + (if u = j !s then e0 !s else 0) + ek s u = d s u.succ) ∧
    (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
    ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

/-- Universal F3-A low-regime Dm >= 3 (on_c / bswap) theta-certificate producer. -/
def H2 : Prop :=
 ∀ (n p q t s b c k : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let u i:=(O i).count 1; let v i:=((O i).filter (2≤·)).sum; let U:=b+c+A+∑ i, u i
 let hA:=(∀ i, 3≤B i)∧3≤b+c; let gB x:=x≤a 0∨∃ w, 3≤B w∧x≤a w∧(4≤B w∨hA)
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→3≤k→
 (∀ i, 2≤B i∧2≤C i∧∀ x∈O i, 1≤x∧x≤k)→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 3≤B 0→3≤C 0→(∀ i, B i=2→a i=0∨∃ j≠i, a i≤a j+1)→
 (∀ i, 3≤B i→a 0<a i→B 0≤B i+C (Fin.last N))→
 (∀ i, 3≤C i→(f 0+k<f i∨¬(k-2≤a 0)∧f 0<f i)→C 0≤C i+B (Fin.last N))→
 (gB (k-2)∨(∃ w, 3≤B w∧(k-1≤a w∨k-2≤a w∧(3≤(univ.filter (1≤a ·)).card∨4≤C 0∧∀ i, C i=3→f i≤f 0)))∨
  (∃ i, k≤v i)∧(∀ i, 0<v i→3≤C i)∧((∀ i, 0<v i→k-2≤a 0+u i)∨∃ x y, k≤2+x+y∧(∀ i, y≤u i)∧gB x))→
 2*(k-1)≤U→(∀ i j, k+a i+u j≤U)→3*k-2≤b+c+A+F→k≤F→
 (∀ i, C i=2→f i≤f 0+k∨(∃ j, 3≤C j∧f i≤f j)∨v i=0∧2*f i+k≤F+1)→
 (∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
 s+3≤M+c→3+s+A≤M+b→¬(s=M-2∧b=1∧c=1∧∀ i, B i=3∧C i=3)→(s≤(∑ i, min (B i-2) (C i-2))-1∨M=3)→
 ∃ (π σ:Perm (Fin M)) (d eb ec gb gc:ℕ) (m:Fin 3→ℕ) (jb jc:Fin N) (r hb hc:Fin N→ℕ) (P:Fin N→Fin 3) (Q:Fin M→Fin 3→ℕ) (T:Fin M→Fin 3→List ℕ),
  let S x:=univ.filter (P ·=x); let K x:=(S x).card+(S (x+2)).card+1+(∑ i, (Q i x+(T i x).sum))+m x
  (∀ i, (∑ x:Fin 3, Q i x)=a (π i)∧(T i 0++T i 1++T i 2).Perm (O (σ i)))∧(d=0∨∃ x, S x=∅)∧
  (0<eb→0<ec→jb≠jc)∧d+eb+ec+∑ x, r x=s∧gb+∑ x, hb x=c∧gc+∑ x, hc x=b∧
  3+d+eb+gb=B (π 0)∧3+d+ec+gc=C (σ 0)∧
  (∀ x, 2+r x+(if x=jc then ec else 0)+hb x=B (π x.succ)∧
   2+r x+(if x=jb then eb else 0)+hc x=C (σ x.succ)∧Q x.succ (P x+2)=0∧T x.succ (P x+2)=[])∧
  (∑ x, m x)=b+c∧K 0=t∧K 1=p∧K 2=q∧∀ x, (∑ y∈S x, (hb y+hc y))≤ m x+m (x+1)

section

private lemma s5_nat_tagged_fin3_props (L : List (ℕ × Fin 3)) :
    let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
    (part 0 ++ part 1 ++ part 2).Perm (L.map Prod.fst) ∧
    (∀ k : Fin 3, (part k).sum = (L.map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum) ∧
    (∀ k : Fin 3, (∀ z ∈ L, z.2 ≠ k) → part k = []) := by
  induction L with
  | nil => exact ⟨List.Perm.refl _, fun _ => rfl, fun _ _ => rfl⟩
  | cons a tl ih =>
    rcases ih with ⟨hp, hsum, hnil⟩
    refine ⟨?_, fun k => ?_, fun k hne => ?_⟩
    · simp only [List.filter_cons, List.map_cons]
      generalize ha : a.2 = k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · exact hp.cons a.1
      · exact (List.perm_middle.append_right _).trans (hp.cons a.1)
      · exact List.perm_middle.trans (hp.cons a.1)
    · simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hk : a.2 = k
      · simp only [hk, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hsum k]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, hsum k]
    · simp only [List.filter_cons]
      have hne0 : a.2 ≠ k := hne a (by simp)
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hnil k (fun z hz => hne z (by simp [hz]))

private lemma s5_list_count_fin3_sum (tg : List (Fin 3)) :
    (∑ k : Fin 3, tg.count k) = tg.length := by
  induction tg with
  | nil => simp
  | cons a tl ih =>
    simp only [Fin.sum_univ_three, List.count_cons, List.length_cons] at ih ⊢
    fin_cases a <;> simp <;> omega

private lemma s5_zip_ones_sum_cert (xs : List ℕ) (tg : List (Fin 3))
    (hlen : xs.length = tg.length) (h1 : ∀ x ∈ xs, x = 1) (k : Fin 3) :
    ((xs.zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum = tg.count k := by
  induction xs generalizing tg with
  | nil => cases tg with | nil => rfl | cons _ _ => simp at hlen
  | cons x tl ih =>
    cases tg with
    | nil => simp at hlen
    | cons b ftl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx : x = 1 := h1 x (by simp)
      subst hx
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.count_cons,
        ih ftl hlen (fun y hy => h1 y (by simp [hy]))]
      by_cases hbk : b = k
      · subst hbk; simp [Nat.add_comm]
      · simp [hbk]

end

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro hH1 hH2 n p q t sr b₁ c₁ Dm bhi B C a O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm1 hBCO hB03 hB04 hC03 hlex hBd2t hC2cl hCgap hDmle hDcge hbhiex hCapb
    hs1 hs2 hsumf hsrc hubb hna3 hn33 hsr
  by_cases hDm2 : Dm ≤ 2
  · dsimp only [H1] at hH1
    let D (s : Bool) (i : Fin (n + 3)) : ℕ := if s then B i else C i
    let Ob (s : Bool) (i : Fin (n + 3)) : List ℕ := if s then List.replicate (a i) 1 else O i
    rcases hH1 n p q t sr b₁ c₁ D Ob hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1
        (fun s i => by
          cases s
          · exact ⟨(hBCO i).2.1, fun x hx => ⟨((hBCO i).2.2 x hx).1, le_trans ((hBCO i).2.2 x hx).2 hDm2⟩⟩
          · exact ⟨(hBCO i).1, fun x hx => by have h1 := (List.mem_replicate.mp hx).2; subst h1; omega⟩)
        (fun s i j hij => by cases s; exact (hlex i j hij).2; simpa [D, Ob] using (hlex i j hij).1)
        (fun s => by cases s; exact hC03; exact hB03)
        hs1 hs2 (by simpa [Ob] using hsumf) hsrc (by clear * - hubb; omega)
        (fun s i h2 => by
          cases s
          · simp only [Ob, Bool.false_eq_true, ↓reduceIte, hC2cl i h2, List.sum_nil]; omega
          · simp only [D, ↓reduceIte] at h2
            simp only [Ob, ↓reduceIte, List.sum_replicate, smul_eq_mul, mul_one]
            rcases hBd2t i h2 with h0 | hle
            · omega
            · have hi0 : i ≠ 0 := fun h => by subst h; clear * - h2 hB03; omega
              have h2s := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({0, i} : Finset (Fin (n + 3))))
              rw [Finset.sum_pair (Ne.symm hi0)] at h2s; clear * - hle h2s; omega)
        (Or.inl ⟨false, fun i h2 _ => hC2cl i h2⟩)
        (by simpa [Ob, D] using hn33)
        (fun ⟨hall, hsr', hb1', hc1'⟩ => hna3 ⟨hsr', hb1', hc1', fun i => ⟨hall true i, hall false i⟩⟩)
        hsr with
      ⟨πb, d0, e0, k0, m, j, di, ek, P, tg, htg_len, hd0, hj, hsr_e, hkt, hkf, hd0s, hdIs, hforb, hm, hF0, hF1, hF2, hW⟩
    let Q (i : Fin (n + 3)) (k : Fin 3) : ℕ := (tg true i).count k
    let T (i : Fin (n + 3)) (k : Fin 3) : List ℕ :=
      (((O (πb false i)).zip (tg false i)).filter (fun z => decide (z.2 = k))).map Prod.fst
    have hQ_sum : ∀ i k, (((Ob true (πb true i)).zip (tg true i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k =>
      s5_zip_ones_sum_cert _ _ (htg_len true i).symm (fun x hx => (List.mem_replicate.mp hx).2) k
    have hT_sum : ∀ i k, (((Ob false (πb false i)).zip (tg false i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k =>
      ((s5_nat_tagged_fin3_props ((O (πb false i)).zip (tg false i))).2.1 k).symm
    have hface_eq : ∀ k : Fin 3,
        (∑ i : Fin (n + 3), (Q i k + (T i k).sum)) =
        ∑ s : Bool, ∑ i : Fin (n + 3), (((Ob s (πb s i)).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum := fun k => by
      rw [Fintype.sum_bool, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => (hQ_sum i k).symm))
        (Finset.sum_congr rfl (fun i _ => (hT_sum i k).symm))
    refine ⟨πb true, πb false, d0, e0 true, e0 false, k0 true, k0 false, m, j true, j false, di, ek true, ek false, P, Q, T,
      ?_, ?_, hj, hsr_e, hkt, hkf, hd0s true, hd0s false, ?_, hm,
      by rw [hface_eq 0]; exact hF0, by rw [hface_eq 1]; exact hF1, by rw [hface_eq 2]; exact hF2, hW⟩
    · intro i; refine ⟨?_, ?_⟩
      · rw [s5_list_count_fin3_sum (tg true i), htg_len true i]; simp [Ob]
      · have hlen := htg_len false i; simp only [Ob, Bool.false_eq_true, ↓reduceIte] at hlen
        have hp := (s5_nat_tagged_fin3_props ((O (πb false i)).zip (tg false i))).1
        rwa [List.map_fst_zip (le_of_eq hlen.symm)] at hp
    · rcases hd0 with h0 | h1 | h2 | h3
      · exact Or.inr ⟨0, Finset.card_eq_zero.mp h0⟩
      · exact Or.inr ⟨1, Finset.card_eq_zero.mp h1⟩
      · exact Or.inr ⟨2, Finset.card_eq_zero.mp h2⟩
      · exact Or.inl h3
    · intro x
      refine ⟨by simpa [D] using hdIs true x, by simpa [D] using hdIs false x, ?_, ?_⟩
      · dsimp only [Q]; exact List.count_eq_zero.mpr (fun hm => hforb true x (P x + 2) hm rfl)
      · exact (s5_nat_tagged_fin3_props ((O (πb false x.succ)).zip (tg false x.succ))).2.2 (P x + 2)
          (fun z hz => hforb false x z.2 (List.of_mem_zip hz).2)
  · have hDm3 : 3 ≤ Dm := by clear * - hDm2; omega
    have hDc : (∑ i : Fin (n + 3), (O i).count 1) + Dm ≤ ∑ i : Fin (n + 3), (O i).sum :=
      hDcge.resolve_left (by clear * - hDm3; omega)
    have hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + (∑ i, a i) + ∑ i, (O i).count 1 := by
      rcases hCapb with ⟨w1, w2, hne, _, _, hd1, hd2⟩ | hb1ok
      · have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({w1, w2} : Finset (Fin (n + 3))))
        rw [Finset.sum_pair hne] at hle; clear * - hle hd1 hd2 hDmle hb1 hc1 hDm3; omega
      · clear * - hb1ok hDmle hc1 hDm3; omega
    dsimp only [H2] at hH2
    refine hH2 n p q t sr b₁ c₁ Dm B C a O hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hBCO hlex hB03 hC03
      (fun i h2 => by
        rcases hBd2t i h2 with h0 | hle
        · exact Or.inl h0
        · exact Or.inr ⟨0, fun h => by subst h; clear * - h2 hB03; omega, hle⟩)
      (fun i h3 _ => by have := (hBCO (Fin.last (n + 2))).2.1; clear * - hB04 h3 this; omega)
      (fun i _ hgt => by
        have hne : O i ≠ [] := fun hnil => by
          have : (O i).sum = 0 := by simp [hnil]
          rcases hgt with h | ⟨_, h⟩ <;> (clear * - h this; omega)
        exact hCgap i hne)
      ?_ hCap0 ?_ (by clear * - hCap0 hDc hDm3; omega) (by clear * - hDc; omega)
      (fun i h2 => Or.inl (by simp [hC2cl i h2])) hs1 hs2 hsumf hsrc hubb hna3 hsr
    · rcases hbhiex with h0 | ⟨hall3, hcnt3⟩
      · exact Or.inl (Or.inl (by clear * - h0 hDmle; omega))
      · have hne : (univ.filter (B · = 3)).Nonempty := Finset.card_pos.mp (by clear * - hcnt3; omega)
        rcases hne with ⟨w, hw⟩
        have hw3 : B w = 3 := (Finset.mem_filter.mp hw).2
        have hsub : univ.filter (B · = 3) ⊆ univ.filter (1 ≤ a ·) := fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, by have := hall3 i hi.2; clear * - this hDmle hDm3; omega⟩
        exact Or.inr (Or.inl ⟨w, by omega, Or.inr ⟨by have := hall3 w hw3; clear * - this hDmle; omega,
          Or.inl (le_trans hcnt3 (Finset.card_le_card hsub))⟩⟩)
    · intro i j
      have hj := Finset.single_le_sum (f := fun r : Fin (n + 3) => (O r).count 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rcases hCapb with ⟨w1, w2, hne, _, _, hd1, hd2⟩ | hb1ok
      · have hsum_b : a i + bhi ≤ ∑ r : Fin (n + 3), a r := by
          by_cases h1 : w1 = i
          · have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({i, w2} : Finset (Fin (n + 3))))
            rw [Finset.sum_pair (by intro h; exact hne (h1.trans h))] at hle; clear * - hle hd2; omega
          · have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({w1, i} : Finset (Fin (n + 3))))
            rw [Finset.sum_pair h1] at hle; clear * - hle hd1; omega
        clear * - hDmle hb1 hc1 hsum_b hj; omega
      · have hi := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        clear * - hb1ok hDmle hc1 hi hj; omega

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
