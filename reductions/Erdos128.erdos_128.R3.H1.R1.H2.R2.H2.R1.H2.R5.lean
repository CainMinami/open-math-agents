import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic
/-!
# A finite sparse half at ordered density 3961/10000

Every finite triangle-free graph with 20000 m ≥ 3961 n² contains a
set of exactly floor(n/2) vertices spanning at most n²/50 edges. Thus
the ordered edge-density assumption is 2m/n² ≥ 0.3961, including
equality, odd orders and the empty graph. The mathematical theorem
has no other assumptions; only its attachment uses the inherited ones.

Assume a counterexample and normalize all vertex weights to one.
Independent sets and degrees have mass at most 2/5. A shortest odd
walk in the high-degree part supplies a five-cycle. Choose a pentagon
of maximum degree sum. Replacing a single anchor by any vertex in
its common-neighbour class gives a genuine pentagon, so the anchor's
degree shortage lower-bounds the entire class's shortage. With r the
exceptional mass and D its integrated degree shortage, this yields
r(1/5-r)+D ≤ 39/10000 and r ≤ 11/500.

If M is the missing core-edge mass, colour an exceptional vertex by
its best two nonadjacent classes. Write β for its uncovered contacts.
Besides the quadratic five-contact inequality, it pays a linear price.
A new stability dichotomy shows that if β> s and M≤ s², the weight of
the best pair is ≤3s. Thus large-penalty vertices have substantial
degree shortage; the others admit a sharper tangent charge. Integrate
that charge, keeping the exterior's Mantel bound and the coupled
core-capacity deficit. An exact 208-leaf rational chart places the
resulting colouring inside the merged one-sided pentagon edit theorem.

Credit: @damred for the contact dichotomy, integrated deficit
envelope, rational chart and this assembly; @JinhyeokYun's open batch
#309054 for the maximum-degree-sum replacement idea and the previous
0.3964 range (no unmerged files used); @iskamag for the shortest-walk
lemmas; Razborov for the independence bound; @Need17Bread and @damred
for sharpFiveCover and fullPentagon2000. Earlier density/stability
work: Keevash–Sudakov, Norin–Yepremyan, Cui Xinghui. No optimality
or unrestricted Erdős #128 claim.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5
namespace ComplementaryShore32
open Finset
private def total {V:Type} [Fintype V] (w:V→ℚ):ℚ:=∑i,w i
end ComplementaryShore32
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32
variable {V:Type} [Fintype V]
private def av (w f:V→ℚ):ℚ:=∑i,w i*f i
theorem av_congr(w:V→ℚ){f g:V→ℚ}(h:∀i,f i=g i):av w f=av w g:=congrArg (av w) (funext h)
theorem av_mono{w f g:V→ℚ}(wn:∀i,0≤ w i)(h:∀i,f i≤ g i):av w f≤ av w g:=
  sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (wn i))
theorem av_const(w:V→ℚ)(c:ℚ):av w (fun _=>c)=c*total w:=by
  unfold av total;rw[←sum_mul,mul_comm]
theorem av_add(w f g:V→ℚ):av w (fun i=>f i+g i)=av w f+av w g:=by
  unfold av;simp only[mul_add,sum_add_distrib]
theorem av_sub(w f g:V→ℚ):av w (fun i=>f i-g i)=av w f-av w g:=by
  unfold av;simp only[mul_sub,sum_sub_distrib]
theorem av_scale(w f:V→ℚ)(c:ℚ):av w (fun i=>c*f i)=c*av w f:=by
  unfold av;rw[mul_sum];apply sum_congr rfl;intro i _;ring
end DensityPair42


/- # Finite pentagon contact types and the missing-edge price. -/
namespace HighCore44
open Finset
noncomputable section
private abbrev I := Fin 5
private def cyc(i j:I):Bool := i+1==j || j+1==i
private def cls(m:I→ Bool):Fin 6 :=
 if m 1 && m 4 then 0 else if m 2 && m 0 then 1 else if m 3 && m 1 then 2 else if m 4 && m 2 then 3 else if m 0 && m 3 then 4 else 5
private def legal(m:I→ Bool):Bool := (List.finRange 5).all fun i=> !(m i && m (i+1))
private def num(m:I→ Bool):Nat := ((List.finRange 5).filter (fun i=>m i)).length
theorem mask_count : ∀m:I→ Bool, legal m=true → num m+(if cls m=5 then 1 else 0)≤2:=by decide +kernel
theorem ownContacts :∀m:I→ Bool,∀i k:I,cls m=i.castSucc → cyc i k=true → m k=true:=by decide +kernel
theorem commonColour: ∀i j:I,cyc i j=false →((List.finRange 5).any fun k=>cyc i k && cyc j k)=true:=by decide +kernel
theorem mask_shared(m q:I→ Bool)(i j:I)(mi:cls m=i.castSucc)(qj:cls q=j.castSucc)(ij:cyc i j=false):∃k:I,m k=true ∧ q k=true:=by
 obtain ⟨k,_,h⟩:=List.any_eq_true.mp (commonColour i j ij)
 have h1:cyc i k=true ∧ cyc j k=true:=by simpa using h
 exact ⟨k,ownContacts m i k mi h1.1,ownContacts q j k qj h1.2⟩
theorem cyc_sym(i j:I):cyc i j=cyc j i:=by unfold cyc;rw[Bool.or_comm]
theorem cyc_cases :∀i j:I,cyc i j=true ↔ j=i+1 ∨ j=i+4:=by decide +kernel
theorem step_ne :∀i:I,i≠i+1:=by decide +kernel
theorem expand5(f:I→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4:=by simp[Fin.sum_univ_succ];ring
theorem expand6(f:Fin 6→ℚ):(∑i,f i)= (∑j:I,f j.castSucc)+f 5:=Fin.sum_univ_castSucc f
theorem rotate(f:I→ℚ)(a:I):(∑i,f (a+i))=∑i,f i:=Equiv.sum_comp (Equiv.addLeft a) f
theorem oddShift(f:I→ℚ):(∑i,f (i+1))=∑i,f i:=Equiv.sum_comp (Equiv.addRight 1) f
end
end HighCore44

/- The following three exact shortest-odd-walk lemmas are due to @iskamag, already merged in R2;
 inlined solely because the desk permits only the filed parent import. -/
namespace HighCoreOdd44
open Finset SimpleGraph
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]
lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩
lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm

end HighCoreOdd44

/- # Exact finite weighted block identities. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def bv (p:Prop):ℚ:=if p then 1 else 0
theorem bv0(p:Prop):0≤ bv p:=by unfold bv;split <;> norm_num
theorem bv1(p:Prop):bv p≤1:=by unfold bv;split <;> norm_num
private def atag(w:V→ℚ)(l:V→ Fin 6)(j:Fin 6)(x:V):ℚ:=if l x=j then w x else 0
omit [Fintype V] in
theorem ann{w:V→ℚ}(wn:∀x,0≤ w x)(l:V→ Fin 6)(j:Fin 6)(x:V):0≤ atag w l j x:=by unfold atag;split <;> simp[wn]
theorem av_part(w g:V→ℚ)(l:V→ Fin 6):av w g=∑j,av (atag w l j) g:=by
 unfold av;rw[sum_comm];apply sum_congr rfl;intro x _;simp[atag,ite_mul]
theorem total_part(w:V→ℚ)(l:V→ Fin 6):total w=∑j,total (atag w l j):=by
 simpa only[av_const,one_mul] using av_part w (fun _=>1) l
private def bi(u v:V→ℚ)(g:V→ V→ℚ):ℚ:=av u (fun x=>av v (g x))
theorem bi_swap(u v:V→ℚ)(g:V→ V→ℚ):bi u v g=bi v u (fun x y=>g y x):=by
 unfold bi av;simp only[mul_sum];rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;ring
theorem bi_mono{u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x){f g:V→ V→ℚ}(h:∀x y,f x y≤ g x y):bi u v f≤ bi u v g:=
 av_mono un (fun x=>av_mono vn (h x))
theorem bi_const(u v:V→ℚ)(k:ℚ):bi u v (fun _ _=>k)=k*total u*total v:=by simp[bi,av_const];ring
theorem av_fin_sum {J:Type}[Fintype J](u:V→ℚ)(g:J→ V→ℚ):av u (fun x=>∑j,g j x)=∑j,av u (g j):=by
 unfold av;simp only[mul_sum];rw[sum_comm]
theorem bi_partL(w v:V→ℚ)(l:V→ Fin 6)(g:V→ V→ℚ):bi w v g=∑j,bi (atag w l j) v g:=av_part .. 
theorem bi_partR(u w:V→ℚ)(l:V→ Fin 6)(g:V→ V→ℚ):bi u w g=∑j,bi u (atag w l j) g:=by
 calc _=av u (fun x=>∑j,av (atag w l j) (g x)):=av_congr _ (fun x=>av_part ..)
      _=_:=av_fin_sum .. 
private def ed (G:SimpleGraph V)(u v:V→ℚ):ℚ:=bi u v (fun x y=>bv (G.Adj x y))
private def deg (G:SimpleGraph V)(w:V→ℚ)(x:V):ℚ:=av w (fun y=>bv (G.Adj x y))
theorem ed_sym(G:SimpleGraph V)(u v:V→ℚ):ed G u v=ed G v u:=by
 unfold ed;rw[bi_swap];congr 1;funext x y;rw[G.adj_comm y x]
theorem ed_nn(G:SimpleGraph V){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x):0≤ ed G u v:=by
 calc (0:ℚ)=bi u v (fun _ _=>0):=by rw[bi_const];ring
      _≤_:=bi_mono un vn (fun x y=>bv0 _)
theorem ed_cap(G:SimpleGraph V){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x):ed G u v≤ total u*total v:=by
 calc _≤ bi u v (fun _ _=>1):=bi_mono un vn (fun x y=>bv1 _)
      _=_:=by rw[bi_const];ring
theorem ed_const(G:SimpleGraph V)(c:ℚ)(x:V):deg G (fun _=>c) x=c*(G.degree x:ℚ):=by
 classical
 unfold deg av bv
 have q:(univ:Finset V).filter (G.Adj x)=G.neighborFinset x:=by ext y;simp
 simp only[mul_ite,mul_one,mul_zero,←sum_filter,q,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_comm]
theorem frameCount (A:Fin 6→ Fin 6→ℚ)(sym:∀i j,A i j=A j i)
 (zero:∀i j:I,cyc i j=false→ A i.castSucc j.castSucc=0):
 (∑i,∑j,A i j)=2*(∑i:I,A i.castSucc (i+1).castSucc)+2*(∑i:I,A 5 i.castSucc)+A 5 5:=by
 have Z(i j:I)(z:cyc i j=false):=zero i j z
 -- The 5-cycle has five unoriented legal pairs.
 rw[expand6]
 simp only[expand6,expand5]
 have z00: A 0 0=0:=Z 0 0 (by decide +kernel)
 have z02: A 0 2=0:=Z 0 2 (by decide +kernel)
 have z03: A 0 3=0:=Z 0 3 (by decide +kernel)
 have z11: A 1 1=0:=Z 1 1 (by decide +kernel)
 have z13: A 1 3=0:=Z 1 3 (by decide +kernel)
 have z14: A 1 4=0:=Z 1 4 (by decide +kernel)
 have z20: A 2 0=0:=Z 2 0 (by decide +kernel)
 have z22: A 2 2=0:=Z 2 2 (by decide +kernel)
 have z24: A 2 4=0:=Z 2 4 (by decide +kernel)
 have z30: A 3 0=0:=Z 3 0 (by decide +kernel)
 have z31: A 3 1=0:=Z 3 1 (by decide +kernel)
 have z33: A 3 3=0:=Z 3 3 (by decide +kernel)
 have z41: A 4 1=0:=Z 4 1 (by decide +kernel)
 have z42: A 4 2=0:=Z 4 2 (by decide +kernel)
 have z44: A 4 4=0:=Z 4 4 (by decide +kernel)
 change (A 0 0 + A 0 1 + A 0 2 + A 0 3 + A 0 4 + A 0 5) + (A 1 0 + A 1 1 + A 1 2 + A 1 3 + A 1 4 + A 1 5) + (A 2 0 + A 2 1 + A 2 2 + A 2 3 + A 2 4 + A 2 5) + (A 3 0 + A 3 1 + A 3 2 + A 3 3 + A 3 4 + A 3 5) + (A 4 0 + A 4 1 + A 4 2 + A 4 3 + A 4 4 + A 4 5) + (A 5 0 + A 5 1 + A 5 2 + A 5 3 + A 5 4 + A 5 5)=2*(A 0 1 + A 1 2 + A 2 3 + A 3 4 + A 4 0)+2*(A 5 0 + A 5 1 + A 5 2 + A 5 3 + A 5 4)+A 5 5
 simp only[z00,z02,z03,z11,z13,z14,z20,z22,z24,z30,z31,z33,z41,z42,z44]
 linarith only[sym 0 1,sym 0 4,sym 0 5,sym 1 2,sym 1 5,sym 2 3,sym 2 5,sym 3 4,sym 3 5,sym 4 5]
theorem classRange(a:I→ℚ)(r:ℚ)(tot:(∑i,a i)+r=1)(ind:∀i,a i+a (i+2)≤2/5):
 ∀i,1/5-r≤ a i ∧ a i≤1/5+r:=by
 have p0:=ind 0;have p1:=ind 1;have p2:=ind 2;have p3:=ind 3;have p4:=ind 4
 rw[expand5] at tot
 change a 0+a 2 ≤2/5 at p0
 change a 1+a 3 ≤2/5 at p1
 change a 2+a 4 ≤2/5 at p2
 change a 3+a 0 ≤2/5 at p3
 change a 4+a 1 ≤2/5 at p4
 intro i;fin_cases i <;> constructor <;> dsimp <;> linarith
end
end HighCore44

/- # The common-neighbour pentagonal core cut out by a five-walk. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def walk(G:SimpleGraph V)(f:I→ V):Prop:=∀i,G.Adj (f i) (f (i+1))
private def mask(G:SimpleGraph V)(f:I→ V)(x:V)(i:I):Bool:=decide (G.Adj x (f i))
private def label(G:SimpleGraph V)(f:I→ V)(x:V):Fin 6:=cls (mask G f x)
omit [Fintype V] in
theorem noTri(G:SimpleGraph V)(tri:G.CliqueFree 3){u v x:V}(uv:G.Adj u v)(vx:G.Adj v x)(ux:G.Adj u x):False:=
 tri {u,v,x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,ux,vx⟩)
omit [Fintype V] in
theorem maskOK(G:SimpleGraph V)(tri:G.CliqueFree 3){f:I→ V}(fw:walk G f)(x:V):legal (mask G f x)=true:=by
 apply List.all_eq_true.mpr;intro i _
 by_cases h:G.Adj x (f i)
 · have n:¬G.Adj x (f (i+1)):=fun hn=>noTri G tri h (fw i) hn
   simp[mask,h,n]
 · simp[mask,h]
omit [Fintype V] in
theorem coreAdj(G:SimpleGraph V)(tri:G.CliqueFree 3){f:I→ V}{x y:V}{i j:I}
 (xi:label G f x=i.castSucc)(yj:label G f y=j.castSucc)(ij:cyc i j=false):¬G.Adj x y:=by
 obtain ⟨k,hx,hy⟩:=mask_shared _ _ _ _ xi yj ij
 have xk:G.Adj x (f k):=of_decide_eq_true hx
 have yk:G.Adj y (f k):=of_decide_eq_true hy
 exact fun xy=>noTri G tri xy yk xk
theorem num_count(m:I→ Bool):((num m:Nat):ℚ)=∑i:I,bv (m i=true):=by
 have q:∀m:I→ Bool,num m=(if m 0 then 1 else 0)+(if m 1 then 1 else 0)+(if m 2 then 1 else 0)+(if m 3 then 1 else 0)+(if m 4 then 1 else 0):=by decide +kernel
 rw[q,expand5];unfold bv;split_ifs <;> norm_num
theorem exceptionalBound(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀x,0≤ w x)(mw:total w=1)
 {f:I→ V}(fw:walk G f):total (atag w (label G f) 5)≤∑i,(2/5-deg G w (f i)):=by
 let out:=fun x=>bv (label G f x=5)
 let seen:=fun (i:I) (x:V)=>bv (G.Adj x (f i))
 have per(x:V):out x+(∑i,seen i x)≤2:=by
   have e:=mask_count (mask G f x) (maskOK G tri fw x)
   have ec:((num (mask G f x):Nat):ℚ)+(if cls (mask G f x)=5 then (1:ℚ) else 0)≤2:=by
     split_ifs at * <;> exact_mod_cast e
   rw[num_count] at ec
   change bv (label G f x=5)+(∑i,bv (G.Adj x (f i)))≤2
   by_cases z:cls (mask G f x)=5 <;> simp only[label,bv,mask,decide_eq_true_eq] at * <;> simp_all[add_comm]
 have a:=av_mono wn per
 have ov:av w out=total (atag w (label G f) 5):=by unfold av total out bv atag;apply sum_congr rfl;intro x _;split_ifs <;> simp
 have sm(i:I):av w (seen i)=deg G w (f i):=by apply av_congr;intro x;dsimp only[seen];rw[G.adj_comm x]
 rw[av_add,ov,av_fin_sum,av_const,mw,mul_one]at a;simp_rw[sm]at a
 rw[sum_sub_distrib];norm_num;linarith
private def cvec(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(i:Fin 6):V→ℚ:=atag w (label G f) i
theorem coreZero(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(f:I→ V)(i j:I)(ij:cyc i j=false):
 ed G (cvec G w f i.castSucc) (cvec G w f j.castSucc)=0:=by
 unfold ed bi av;apply sum_eq_zero;intro x _
 by_cases xi:label G f x=i.castSucc
 · apply mul_eq_zero_of_right;apply sum_eq_zero;intro y _
   by_cases yj:label G f y=j.castSucc
   · simp[bv,coreAdj G tri xi yj ij]
   · simp[cvec,atag,yj]
 · simp[cvec,atag,xi]
private def massOf (w:V→ℚ)(p:V→ Prop):ℚ:=av w (fun x=>bv (p x))
theorem classMass(w:V→ℚ)(l:V→ Fin 6)(j:Fin 6):total (atag w l j)=massOf w (fun x=>l x=j):=by
 unfold total atag massOf av bv;apply sum_congr rfl;intro x _;by_cases h:l x=j <;> simp[h]
theorem pairClass(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (f:I→ V)(i:I):
 total (cvec G w f i.castSucc)+total (cvec G w f (i+2).castSucc)≤2/5:=by
 let l:=label G f;let j:=i+2
 let s:=fun x=>l x=i.castSucc ∨ l x=j.castSucc
 have no:∀i:I,cyc i i=false ∧ cyc i (i+2)=false ∧ cyc (i+2) i=false ∧ cyc (i+2) (i+2)=false∧i.castSucc≠(i+2).castSucc:=by decide +kernel
 have b:=no i
 have st:∀x,s x→∀y,s y→¬G.Adj x y:=by
   intro x hx y hy;rcases hx with a|a <;> rcases hy with z|z
   · exact coreAdj G tri a z b.1
   · exact coreAdj G tri a z b.2.1
   · exact coreAdj G tri a z b.2.2.1
   · exact coreAdj G tri a z b.2.2.2.1
 have h:=alpha s st
 change total (atag w l i.castSucc)+total (atag w l j.castSucc)≤_
 rw[classMass,classMass];apply le_trans _ h;apply le_of_eq
 unfold massOf;rw[←av_add];apply av_congr;intro x
 have ne:i.castSucc≠j.castSucc:=b.2.2.2.2
 by_cases a:l x=i.castSucc <;> by_cases z:l x=j.castSucc <;> simp_all[s,bv]
end
end HighCore44

/- # Missing legal edge mass and genuine cycle refinement. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem total_nn {v:V→ℚ}(vn:∀x,0≤ v x):0≤ total v:=sum_nonneg fun x _=>vn x
private def cap(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(j:Fin 6):ℚ:=total (cvec G w f j)
private def defect(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(i:I):ℚ:=
 cap G w f i.castSucc*cap G w f (i+1).castSucc-ed G (cvec G w f i.castSucc) (cvec G w f (i+1).castSucc)
theorem defect_nn(G:SimpleGraph V){w:V→ℚ}(wn:∀x,0≤ w x)(f:I→ V)(i:I):0≤ defect G w f i:=by
 exact sub_nonneg.mpr (ed_cap G (ann wn _ _) (ann wn _ _))
theorem capTotals(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(mw:total w=1):
 (∑i:I,cap G w f i.castSucc)+cap G w f 5=1:=by
 rw[←expand6,←mw];exact (total_part w (label G f)).symm
end
end HighCore44

/- # Vertexwise optimal recolouring with certified edit budget. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem bi_prod(u v f g:V→ℚ):bi u v (fun x y=>f x*g y)=av u f*av v g:=by
 unfold bi;simp only[av_scale];calc
   _=av u (fun x=>av v g*f x):=av_congr _ (fun x=>mul_comm ..)
   _=_:=by rw[av_scale,mul_comm]
theorem commonCost(G:SimpleGraph V)(tri:G.CliqueFree 3){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x)(x:V):
 deg G u x*deg G v x ≤ total u*total v-ed G u v:=by
 let t:=fun y=>bv (G.Adj x y)
 have guard(y z:V):t y*t z+bv (G.Adj y z)≤1:=by
   by_cases xy:G.Adj x y <;> by_cases xz:G.Adj x z <;> by_cases yz:G.Adj y z <;>
     simp [t,bv,xy,xz,yz]
   exact (noTri G tri xy yz xz).elim
 have h:=bi_mono un vn guard
 change av u (fun y=>av v (fun z=>t y*t z+bv (G.Adj y z)))≤ bi u v (fun _ _=>1) at h
 simp_rw[av_add]at h;rw[bi_const,one_mul] at h
 change bi u v (fun y z=>t y*t z)+ed G u v≤_ at h
 rw[bi_prod]at h
 exact le_sub_iff_add_le.mpr h
private def badGraph(G:SimpleGraph V)(C:V→ I):SimpleGraph V where
 Adj x y:=G.Adj x y ∧ cyc (C x) (C y)=false
 symm:=by constructor;intro x y h;exact ⟨h.1.symm,(cyc_sym _ _).trans h.2⟩
 loopless:=⟨fun x h=>G.loopless.irrefl x h.1⟩
theorem ed_onClasses (B:SimpleGraph V)(w:V→ℚ)(l:V→ Fin 6)(j k:Fin 6)
 (no:∀x y,l x=j→ l y=k→¬B.Adj x y):ed B (atag w l j) (atag w l k)=0:=by
 unfold ed bi av;apply sum_eq_zero;intro x _
 by_cases hx:l x=j
 · apply mul_eq_zero_of_right;apply sum_eq_zero;intro y _
   by_cases hy:l y=k
   · simp[bv,no x y hx hy]
   · simp[atag,hy]
 · simp[atag,hx]
end
end HighCore44

/- # Exact high-density finite-graph theorem. The edit finish and independent-seed rounding are merged. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem uniformRows(G:SimpleGraph V)(c:ℚ):ed G (fun _=>c) (fun _=>c)=c^2*(∑x:V,(G.degree x:ℚ)):=by
 change av (fun _=>c) (fun x=>deg G (fun _=>c) x)=_
 simp_rw[ed_const];unfold av;rw[mul_sum];apply sum_congr rfl;intro x _;ring
theorem uniformEdges(G:SimpleGraph V)(c:ℚ):ed G (fun _=>c) (fun _=>c)=c^2*(2*(G.edgeSet.ncard:ℚ)):=by
 classical
 rw[uniformRows];congr 1
 have h:=G.sum_degrees_eq_twice_card_edges
 have same:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 exact_mod_cast (show (∑x:V,G.degree x)=2*G.edgeSet.ncard by rwa[same])
theorem mass_uniform(P:V→ Prop)(c:ℚ):massOf (fun _=>c) P= c*((univ.filter P).card:ℚ):=by
 unfold massOf av bv;rw[card_filter];push_cast;rw[mul_sum]
private def Good(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
theorem alphaFromSeed(G:SimpleGraph V)(tri:G.CliqueFree 3)(no:¬Good G)(n:ℚ)(nn:n=(Fintype.card V:ℚ))(np:0< n):
 ∀P:V→ Prop,(∀x,P x→∀y,P y→¬G.Adj x y)→ massOf (fun _=>n⁻¹) P≤2/5:=by
 classical
 intro P stable
 let S:Finset V:=univ.filter P
 have ind:∀x∈S,∀y∈S,¬G.Adj x y:=fun x hx y hy=>stable x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
 rw[mass_uniform];change n⁻¹*(S.card:ℚ)≤_
 by_contra! h
 have lo:2*n≤5*(S.card:ℚ):=by
   have q:(2/5:ℚ)<(S.card:ℚ)/n:=by simpa only[div_eq_inv_mul] using h
   have hh:=(lt_div_iff₀ np).mp q;linarith
 have lon:2*Fintype.card V≤5*S.card:=by rw[nn]at lo;exact_mod_cast lo
 apply no
 by_cases big:Fintype.card V/2≤ S.card
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G S ind big
 · have zero:G.induce (S:Set V)=⊥:=by
     ext x y;change G.Adj x.val y.val↔False;simp [ind _ x.property _ y.property]
   apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri S lon (by omega)
   rw[zero];simp only[SimpleGraph.edgeSet_bot,Set.ncard_empty, Nat.cast_zero,zero_add,←nn]
   have b:0≤((S.card:ℚ)-2*n/5)*((S.card:ℚ)-n/10):=mul_nonneg (by linarith) (by linarith)
   nlinarith
end
end HighCore44

/- # Exact C5 capacity slack, triangle-free Mantel, and residual accounting. -/
namespace HighSharp45
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44
open scoped Classical
noncomputable section
theorem capacity(a:I→ℚ)(r:ℚ)(tot:(∑i,a i)+r=1)(ind:∀i,a i+a (i+2)≤2/5):
 (∑i,a i*a (i+1))≤1/5-(2/5)*r+r^2:=by
 let z:=fun i=>2/5-a i-a (i+2)
 have zn:∀i,0≤ z i:=by intro i;have h:=ind i;dsimp only[z];linarith
 have ss:0≤∑i,z i*z (i+2):=sum_nonneg fun i _=>mul_nonneg (zn _) (zn _)
 rw[expand5]at tot ss ⊢
 change 0≤(2/5-a 0-a 2)*(2/5-a 2-a 4)+(2/5-a 1-a 3)*(2/5-a 3-a 0)+(2/5-a 2-a 4)*(2/5-a 4-a 1)+(2/5-a 3-a 0)*(2/5-a 0-a 2)+(2/5-a 4-a 1)*(2/5-a 1-a 3) at ss
 change a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4+a 4*a 0≤_
 have eq:r=1-(a 0+a 1+a 2+a 3+a 4):=by linarith
 rw[eq];nlinarith only[ss]
variable {V:Type} [Fintype V]
theorem bi_add(u v:V→ℚ)(F H:V→ V→ℚ):
 bi u v (fun x y=>F x y+H x y)=bi u v F+bi u v H:=by simp only[bi,av_add]
theorem nnF{u f:V→ℚ}(un:∀x,0≤ u x)(fn:∀x,0≤ f x):0≤ av u f:=sum_nonneg fun x _=>mul_nonneg (un x) (fn x)
theorem incidence(G:SimpleGraph V)(tri:G.CliqueFree 3){u:V→ℚ}(un:∀x,0≤ u x){x y:V}(xy:G.Adj x y):
 deg G u x+deg G u y≤ total u:=by
 change av u _+av u _≤_;rw[←av_add,←one_mul (total u),←av_const]
 apply av_mono un;intro z
 by_cases xz:G.Adj x z <;> by_cases yz:G.Adj y z <;> simp[bv,xz,yz]
 exact (noTri G tri xy yz xz).elim
theorem mantel(G:SimpleGraph V)(tri:G.CliqueFree 3){u:V→ℚ}(un:∀x,0≤ u x):ed G u u≤(total u)^2/2:=by
 let t:=total u;let d:=deg G u;let e:=ed G u u
 have tn:0≤ t:=sum_nonneg fun x _=>un x
 have en:0≤ e:=ed_nn G un un
 let A:=fun x y=>bv (G.Adj x y)
 have row(x:V):av u (fun y=>d x*A x y)=(d x)^2:=by rw[av_scale];change d x*d x=(d x)^2;ring
 have first:bi u u (fun x y=>d x*A x y)=av u (fun x=>d x^2):=av_congr _ row
 have rev:bi u u (fun x y=>d y*A x y)=av u (fun x=>d x^2):=by
   rw[bi_swap];have h(y x:V):A x y=A y x:=by dsimp only[A];rw[G.adj_comm]
   calc _=bi u u (fun x y=>d x*A x y):=by congr 1;funext x y;rw[h y x]
        _=_:=first
 have le:2*av u (fun x=>d x^2)≤ t*e:=by
   have q(x y:V):d x*A x y+d y*A x y≤ t*A x y:=by
     by_cases h:G.Adj x y
     · simp only[A,bv,if_pos h,mul_one];exact incidence G tri un h
     · simp[A,bv,h]
   have b:=bi_mono un un q;rw[bi_add,first,rev]at b
   change _≤ av u (fun x=>av u (fun y=>t*A x y))at b;simp_rw[av_scale] at b
   change _≤ t*e at b;linarith
 have var:0≤ av u (fun x=>(t*d x-e)^2):=nnF un fun _=>sq_nonneg _
 have eq(x:V):(t*d x-e)^2=t^2*(d x)^2+(-2*t*e)*d x+e^2:=by ring
 simp_rw[eq,av_add,av_scale,av_const]at var
 change 0≤ t^2*av u (fun x=>d x^2)+(-2*t*e)*e+e^2*t at var
 by_cases h:t=0
 · have b:=ed_cap G un un;change e≤ t*t at b;change e≤ t^2/2;rw[h]at *;linarith
 · by_contra! hbad
   change t^2/2< e at hbad
   have tp:0< t:=lt_of_le_of_ne tn (Ne.symm h)
   have ep:0< e:=by nlinarith only[hbad,sq_nonneg t]
   have bad:0< t*e*(2*e-t^2):=mul_pos (mul_pos tp ep) (by linarith)
   nlinarith only[var,bad,mul_le_mul_of_nonneg_left le (sq_nonneg t)]
end
end HighSharp45

/- # Two simultaneous prices for the contacts of each exceptional vertex. -/
namespace HighSharp45
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44
open scoped Classical
noncomputable section
theorem pairCover(A B x y z:ℚ)(_nnA:0≤ A)(nnB:0≤ B)(xn:0≤ x)(yn:0≤ y)(zn:0≤ z):
 min A B*(x+y+z)≤ A*x+x*B+B*y+y*z+z*A:=by
 nlinarith only[mul_le_mul_of_nonneg_right (min_le_left A B) xn,mul_le_mul_of_nonneg_right (min_le_right A B) yn,
   mul_le_mul_of_nonneg_right (min_le_left A B) zn,mul_nonneg xn nnB,mul_nonneg yn zn]
theorem priceCycle(b:I→ℚ)(nn:∀i,0≤ b i)(i:I):
 min (b i) (b (i+2))*((∑j,b j)-b i-b (i+2))≤∑j,b j*b (j+1):=by
 have eq1:(∑j,b (i+j))=∑j,b j:=rotate b i
 have eq2:(∑j,b (i+j)*b (i+j+1))=∑j,b j*b (j+1):=rotate (fun j=>b j*b (j+1)) i
 rw[←eq1,←eq2,expand5,expand5]
 have a01:∀i:I,i+0=i:=by decide +kernel
 have a10:∀i:I,i+1+1=i+2:=by decide +kernel
 have a21:∀i:I,i+2+1=i+3:=by decide +kernel
 have a31:∀i:I,i+3+1=i+4:=by decide +kernel
 have a41:∀i:I,i+4+1=i:=by decide +kernel
 simp only[a01,a10,a21,a31,a41]
 have h:=pairCover (b i) (b (i+2)) (b (i+1)) (b (i+3)) (b (i+4)) (nn _) (nn _) (nn _) (nn _) (nn _)
 linarith only[h]
private def pm(b:I→ℚ)(i:I):ℚ:=b i+b (i+2)
private def uncovered(b:I→ℚ)(i:I):ℚ:=(∑j,b j)-pm b i
theorem uncovered_eq(b:I→ℚ)(i:I):uncovered b i=∑j,if cyc (i+1) j then (0:ℚ) else b j:=by
 simp only[uncovered,pm,expand5]
 fin_cases i
 · change b 0+b 1+b 2+b 3+b 4-(b 0+b 2)=0+b 1+0+b 3+b 4;ring
 · change b 0+b 1+b 2+b 3+b 4-(b 1+b 3)=b 0+0+b 2+0+b 4;ring
 · change b 0+b 1+b 2+b 3+b 4-(b 2+b 4)=b 0+b 1+0+b 3+0;ring
 · change b 0+b 1+b 2+b 3+b 4-(b 3+b 0)=0+b 1+b 2+0+b 4;ring
 · change b 0+b 1+b 2+b 3+b 4-(b 4+b 1)=b 0+0+b 2+b 3+0;ring
private def SharpCover:Prop:=∀(b:I→ℚ), (∀i,0≤ b i)→∀i,(∀j,pm b j≤ pm b i)→5*(uncovered b i)^2≤9*∑j,b j*b (j+1)
end
end HighSharp45

/- # Exact specialization of the merged five-contact price. -/
namespace HighSharp45
open Finset SimpleGraph HighCore44
open scoped Classical
noncomputable section
theorem betaSquare(b:I→ℚ)(nn:∀i,0≤ b i)(i:I)(mx:∀j,pm b j≤ pm b i):
 5*(uncovered b i)^2≤9*∑j,b j*b (j+1):=by
 have h:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpFiveCover b nn i mx
 let c:=fun (j k:I)=>(j.val+1)%5==k.val || (k.val+1)%5==j.val
 change 10*(uncovered b i)^2≤9*(∑j,∑k,if c j k then b j*b k else 0)at h
 have eq:(∑j,∑k,if c j k then b j*b k else 0)=2*∑j,b j*b (j+1):=by
   simp only[expand5]
   change (0 + b 0*b 1 + 0 + 0 + b 0*b 4) + (b 1*b 0 + 0 + b 1*b 2 + 0 + 0) + (0 + b 2*b 1 + 0 + b 2*b 3 + 0) + (0 + 0 + b 3*b 2 + 0 + b 3*b 4) + (b 4*b 0 + 0 + 0 + b 4*b 3 + 0)=2*(b 0*b 1 + b 1*b 2 + b 2*b 3 + b 3*b 4 + b 4*b 0)
   ring
 rw[eq]at h;linarith
end
end HighSharp45

/- # A good anchor pentagon in a dense weighted counterexample. -/
namespace HighCap46
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44 HighCoreOdd44
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem av_range_sharp(w:V→ℚ)(g:ℕ→ V→ℚ)(L:ℕ):av w (fun x=>∑j∈range L,g j x)=∑j∈range L,av w (g j):=by
 unfold av;simp only[mul_sum];rw[sum_comm]
theorem initial46(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:3961/10000≤ ed G w w):
 ∃f:I→ V,walk G f ∧ (∑i:I,(2/5-deg G w (f i)))≤1/10:=by
 classical
 let hi:V→ Prop:=fun x=>19/50≤ deg G w x
 let gap:=fun x=>2/5-deg G w x
 let B:=massOf w (fun x=>¬hi x)
 have gsum:av w gap≤39/10000:=by
   change av w (fun x=>2/5-deg G w x)≤_
   rw[av_sub,av_const,mw,mul_one];change 2/5-ed G w w≤_;linarith
 have bad:B≤39/200:=by
   have h:av w (fun x=>(1/50)*bv (¬hi x))≤ av w gap:=by
     apply av_mono wn;intro x
     by_cases hx:hi x
     · simp[gap,bv,hx,sub_nonneg.mpr (dc x)]
     · have hh:deg G w x<19/50:=lt_of_not_ge hx
       simp[gap,bv,hx];linarith
   rw[av_scale]at h;change (1/50)*B≤_ at h;linarith
 let H:=G.induce {x|hi x}
 have ht:H.CliqueFree 3:=(G.cliqueFree_induce_iff _ _).mpr (fun s _=>tri s)
 have nb:¬H.Colorable 2:=by
   rintro ⟨C⟩
   let c(x:V):Fin 2:=if hx:hi x then C ⟨x,hx⟩ else 0
   let S(i:Fin 2)(x:V):Prop:=hi x ∧ c x=i
   have stable(i:Fin 2):∀x,S i x→∀y,S i y→¬G.Adj x y:=by
     rintro x ⟨xh,xc⟩ y ⟨yh,yc⟩ xy
     have hh:H.Adj ⟨x,xh⟩ ⟨y,yh⟩:=xy
     apply C.valid hh
     simpa only[c,dif_pos xh,dif_pos yh] using xc.trans yc.symm
   have a0:=alpha _ (stable 0);have a1:=alpha _ (stable 1)
   have eq:B+massOf w (S 0)+massOf w (S 1)=1:=by
     change av w _+av w _+av w _=_
     rw[←av_add,←av_add,←(show av w (fun _=>1)=1 by rw[av_const,mw,one_mul])]
     apply av_congr;intro x
     have ch:c x=0 ∨ c x=1:=by omega
     rcases ch with k|k <;> by_cases h:hi x <;> simp [S,bv,k,h]
   linarith
 obtain ⟨L,odd,L5,minimal,f,loop,adj,_,_⟩:=exists_shortest_odd_walk_of_nonbip H ht nb
 let cnt(x:V):ℚ:=∑i∈range L,bv (G.Adj x (f i).val)
 have cntEq(x:V):cnt x=(((range L).filter (fun i=>G.Adj x (f i).val)).card:ℚ):=by
   dsimp only[cnt,bv];rw[card_filter];push_cast;apply sum_congr rfl;intro i _;split_ifs <;> simp
 have missTwo(x:V):((range L).filter (fun i=>G.Adj x (f i).val)).card+2≤ L:=by
   let N:=(range L).filter (fun i=>G.Adj x (f i).val)
   have one:∃i:ℕ,(i=0 ∨ i=1) ∧ ¬G.Adj x (f i).val:=by
     by_cases h:G.Adj x (f 0).val
     · exact ⟨1,Or.inr rfl,fun z=>noTri G tri h (adj 0 (by omega)) z⟩
     · exact ⟨0,Or.inl rfl,h⟩
   have two:∃i:ℕ,(i=2 ∨ i=3) ∧ ¬G.Adj x (f i).val:=by
     by_cases h:G.Adj x (f 2).val
     · exact ⟨3,Or.inr rfl,fun z=>noTri G tri h (adj 2 (by omega)) z⟩
     · exact ⟨2,Or.inl rfl,h⟩
   obtain ⟨i,ii,ni⟩:=one;obtain ⟨j,jj,nj⟩:=two
   have ij:i≠j:=by omega
   have hiL:i< L:=by omega
   have hjL:j< L:=by omega
   have isi:i∈range L\N:=by simpa[N,hiL] using ni
   have jsj:j∈range L\N:=by simpa[N,hjL] using nj
   have sub:({i,j}:Finset ℕ)⊆range L\N:=by
     intro t ht;rcases mem_insert.mp ht with h|h
     · simpa only[h] using isi
     · simpa only[mem_singleton.mp h] using jsj
   have b:=card_le_card sub
   rw[card_pair ij,card_sdiff_of_subset (filter_subset _ _),card_range]at b
   change 2≤ L-N.card at b
   change N.card+2≤ L;omega
 have ch(x:V):cnt x≤(if hi x then 2 else (L:ℚ)-2):=by
   rw[cntEq];by_cases hx:hi x
   · rw[if_pos hx];exact_mod_cast shortest_odd_walk_deg_le_two H ht odd L5 minimal loop adj ⟨x,hx⟩
   · rw[if_neg hx];have h:((((range L).filter (fun i=>G.Adj x (f i).val)).card:ℚ)+2≤ L):=by exact_mod_cast missTwo x
     linarith
 have cpay(x:V):cnt x≤2+((L:ℚ)-4)*bv (¬hi x):=by
   have h:=ch x;by_cases hx:hi x <;> simp [hx,bv]at h ⊢ <;> linarith
 have ub:=av_mono wn cpay
 rw[av_add,av_const,mw,mul_one,av_scale]at ub
 change av w cnt≤2+((L:ℚ)-4)*B at ub
 have eq:av w cnt=∑i∈range L,deg G w (f i).val:=by
   change av w (fun x=>∑i∈range L,bv (G.Adj x (f i).val))=_
   rw[av_range_sharp];apply sum_congr rfl;intro i _;apply av_congr;intro x;rw[G.adj_comm]
 have lb:(L:ℚ)*(19/50)≤ av w cnt:=by
   rw[eq];calc
     _=∑i∈range L,(19/50:ℚ):=by simp[nsmul_eq_mul]
     _≤_:=sum_le_sum (fun i _=>(f i).property)
 have ll:(5:ℚ)≤(L:ℚ):=by exact_mod_cast L5
 have bnd:=mul_le_mul_of_nonneg_left bad (show 0≤(L:ℚ)-4 by linarith)
 have l7:(L:ℚ)<7:=by linarith
 have LL:L=5:=by
   have hh:L<7:=by exact_mod_cast l7
   obtain ⟨k,hk⟩:=odd;omega
 let t:I→ V:=fun i=>(f i.val).val
 have tw:walk G t:=by
   intro i;fin_cases i
   · exact adj 0 (by omega)
   · exact adj 1 (by omega)
   · exact adj 2 (by omega)
   · exact adj 3 (by omega)
   · have h:=adj 4 (by omega);rw[show 4+1=L by omega,loop]at h;exact h
 refine ⟨t,tw,?_⟩
 calc _≤∑i:I,(1/50:ℚ):=sum_le_sum (fun i _=>by have hh:19/50≤ deg G w (t i):=(f i.val).property;linarith)
      _=1/10:=by norm_num
end
end HighCap46

/- # The self-pricing minimum-exception pentagon and its coupled deficit inequalities. -/
namespace HighCap46
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44 HighSharp45
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def eps:ℚ:=39/10000
private def Mval(G:SimpleGraph V)(w:V→ℚ)(f:I→ V):ℚ:=∑i,defect G w f i
private def RR(G:SimpleGraph V)(w:V→ℚ)(f:I→ V):ℚ:=ed G (cvec G w f 5) (cvec G w f 5)
private def DD(G:SimpleGraph V)(w:V→ℚ)(f:I→ V):ℚ:=av (cvec G w f 5) (fun x=>2/5-deg G w x)
theorem frame(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:3961/10000≤ ed G w w)(f:I→ V):
 let r:=cap G w f 5;let M:=Mval G w f;let D:=DD G w f;let R:=RR G w f
 (∀i:I,1/5-r≤ cap G w f i.castSucc ∧ cap G w f i.castSucc≤1/5+r) ∧
 M+D+R/2≤ eps/2+r^2 ∧ R≤ r^2/2 ∧ 0≤ M ∧ 0≤ D ∧ 0≤ R ∧ 0≤ r:=by
 let v:=cvec G w f;let r:=cap G w f 5;let a:=fun (i:I)=>cap G w f i.castSucc
 let A:=fun (j k:Fin 6)=>ed G (v j) (v k)
 have vn:∀i x,0≤ v i x:=fun i=>ann wn _ _
 have rn:0≤ r:=total_nn (vn _)
 have tot: (∑i,a i)+r=1:=capTotals G w f mw
 have ind:∀i,a i+a (i+2)≤2/5:=pairClass G tri w alpha f
 have cs:=capacity a r tot ind
 have all:ed G w w=∑i,∑j,A i j:=by
   change bi w w _=_;rw[bi_partL w w (label G f)];apply sum_congr rfl;intro i _;exact bi_partR _ w (label G f) _
 have form:=frameCount A (fun i j=>ed_sym G _ _) (coreZero G tri w f)
 have row:ed G (v 5) w=(∑i:I,A 5 i.castSucc)+A 5 5:=by
   change bi _ w _=_;rw[bi_partR _ w (label G f)];exact expand6 _
 have gap:DD G w f=2/5*r-ed G (v 5) w:=by unfold DD;rw[av_sub,av_const];rfl
 refine ⟨classRange a r tot ind,?_,mantel G tri (vn 5),sum_nonneg fun i _=>defect_nn G wn f i,
   nnF (vn 5) (fun x=>sub_nonneg.mpr (dc x)),ed_nn G (vn _) (vn _),rn⟩
 change (∑i,(a i*a (i+1)-A i.castSucc (i+1).castSucc))+DD G w f+A 5 5/2≤(39/10000)/2+r^2
 rw[sum_sub_distrib];linarith only[cs,gap,row,all,form,p]
end
end HighCap46

/- # Vertex replacement on a maximum-degree-sum five-cycle (JinhyeokYun). -/
namespace HighCap46
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
omit [Fintype V] in
theorem replaceWalk (G:SimpleGraph V)(f:I→ V)(walkf:walk G f)(i:I)(x:V)(hx:label G f x=i.castSucc):
 walk G (Function.update f i x):=by
 have near(j:I)(c:cyc i j=true):G.Adj x (f j):=of_decide_eq_true (ownContacts (mask G f x) i j hx c)
 have right:∀j:I,cyc j (j+1)=true:=by decide +kernel
 intro j
 by_cases h:j=i
 · subst j
   rw[Function.update_self,Function.update_of_ne (Ne.symm (step_ne i))]
   exact near _ (right _)
 · rw[Function.update_of_ne h]
   by_cases hj:j+1=i
   · rw[hj,Function.update_self];apply SimpleGraph.Adj.symm
     apply near;rw[←hj,cyc_sym];exact right _
   · rw[Function.update_of_ne hj];exact walkf _
omit [Fintype V] in
theorem replaceCost(f:I→ V)(g:V→ℚ)(i:I)(x:V):
 (∑j,g ((Function.update f i x) j))=(∑j,g (f j))-g (f i)+g x:=by
 classical
 have add(j:I):g ((Function.update f i x) j)=g (f j)+(if j=i then g x-g (f i) else 0):=by
   by_cases h:j=i
   · subst j;simp
   · simp[h]
 simp_rw[add];rw[sum_add_distrib];simp;ring
theorem pressure46(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:3961/10000≤ ed G w w):
 ∃f:I→ V,let r:=cap G w f 5;let D:=DD G w f
 r≤11/500 ∧ r*(1/5-r)+D≤ eps:=by
 classical
 let gap:=fun x=>2/5-deg G w x
 let val:=fun (f:I→ V)=>∑i,gap (f i)
 let Q:Finset (I→ V):=univ.filter (walk G)
 obtain ⟨f0,fw0,small⟩:=initial46 G tri wn mw alpha dc p
 obtain ⟨f,hm,least⟩:=exists_min_image Q val (show Q.Nonempty from ⟨f0,mem_filter.mpr ⟨mem_univ _,fw0⟩⟩)
 have fw:walk G f:=(mem_filter.mp hm).2
 let r:=cap G w f 5;let D:=DD G w f;let v:=cvec G w f
 have wn':∀j x,0≤ v j x:=fun i=>ann wn _ _
 have eg:r≤ val f:=exceptionalBound G tri w wn mw fw
 have top:val f≤1/10:=(least f0 (mem_filter.mpr ⟨mem_univ _,fw0⟩)).trans small
 have rr:r≤1/10:=eg.trans top
 have pos:0≤1/5-r:=by linarith only[rr]
 have gn(x:V):0≤ gap x:=sub_nonneg.mpr (dc x)
 have localCost(i:I)(x:V)(hx:label G f x=i.castSucc):gap (f i)≤ gap x:=by
   have b:=least (Function.update f i x) (mem_filter.mpr ⟨mem_univ _,replaceWalk G f fw i x hx⟩)
   change (∑j,gap (f j))≤∑j,gap ((Function.update f i x) j) at b
   rw[replaceCost]at b;linarith
 have each(i:I):gap (f i)*(1/5-r)≤ av (v i.castSucc) gap:=calc
   _≤ gap (f i)*cap G w f i.castSucc:=mul_le_mul_of_nonneg_left ((frame G tri wn mw alpha dc p f).1 i).1 (gn _)
   _=av (v i.castSucc) (fun _=>gap (f i)):=by rw[av_const];rfl
   _≤_:=by
     apply sum_le_sum;intro x _
     by_cases h:label G f x=i.castSucc
     · exact mul_le_mul_of_nonneg_left (localCost i x h) (wn' _ _)
     · simp[v,cvec,atag,h]
 have gr:=sum_le_sum (s:=(univ:Finset I)) (fun i _=>each i)
 rw[←sum_mul]at gr
 have ga:=av_part w gap (label G f)
 rw[expand6]at ga
 have gtotal:av w gap=2/5-ed G w w:=by
   change av w (fun x=>2/5-deg G w x)=_;rw[av_sub,av_const,mw,mul_one];rfl
 change av w gap=(∑i:I,av (v i.castSucc) gap)+D at ga
 have cut:r*(1/5-r)+D≤ eps:=by
   change _≤39/10000
   change val f*(1/5-r)≤_ at gr
   linarith only[gr,gtotal,ga,p,mul_le_mul_of_nonneg_right eg pos]
 have dn:0≤ D:=(frame G tri wn mw alpha dc p f).2.2.2.2.1
 refine ⟨f,?_,cut⟩
 change r≤11/500
 by_contra! h
 change r*(1/5-r)+D≤39/10000 at cut
 nlinarith only[cut,dn,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr rr),h.le]
end
end HighCap46

/- # A stability refinement of the five-contact inequality for high-contact vertices. -/
namespace HighCap46
open Finset SimpleGraph HighCore44 HighSharp45
noncomputable section
theorem large_pair_aux(A B x y z s:ℚ)(ab:B≤ A)(bn:0≤ B)(xn:0≤ x)(yn:0≤ y)(zn:0≤ z)(sn:0≤ s)
 (yc:y≤ B)(ex:s< x+y+z)(pr:A*x+x*B+B*y+y*z+z*A≤ s^2):A+B≤3*s:=by
 let k:=x+y+z
 have low:B*k≤ A*x+x*B+B*y+y*z+z*A:=by
   dsimp only[k];nlinarith only[mul_nonneg (sub_nonneg.mpr ab) xn,mul_nonneg (sub_nonneg.mpr ab) zn,mul_nonneg xn bn,mul_nonneg yn zn]
 have bs:B≤ s:=by
   by_contra! h
   have x0:0< k:=lt_of_le_of_lt sn ex
   have h1:=mul_lt_mul_of_pos_right h x0
   have h2:=mul_le_mul_of_nonneg_left ex.le sn
   nlinarith only[h1,h2,low,pr]
 have low2:A*(k-B)+B^2≤ A*x+x*B+B*y+y*z+z*A:=by
   dsimp only[k];nlinarith only[mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr yc),mul_nonneg xn bn,mul_nonneg yn zn]
 have as':A≤ s+B:=by
   by_contra! h
   have qb:0< k-B:=sub_pos.mpr (lt_of_le_of_lt bs ex)
   have b1:=mul_pos (sub_pos.mpr h) qb
   have b2:=mul_nonneg (add_nonneg sn bn) (sub_nonneg.mpr ex.le)
   nlinarith only[low2,pr,b1,b2]
 linarith
theorem large_pair(A B x y z s:ℚ)(an:0≤ A)(bn:0≤ B)(xn:0≤ x)(yn:0≤ y)(zn:0≤ z)(sn:0≤ s)
 (yc:y≤ B)(zc:z≤ A)(ex:s< x+y+z)(pr:A*x+x*B+B*y+y*z+z*A≤ s^2):A+B≤3*s:=by
 rcases le_total B A with h|h
 · exact large_pair_aux A B x y z s h bn xn yn zn sn yc ex pr
 · have q:=large_pair_aux B A x z y s h an xn zn yn sn zc (by linarith only[ex]) (by nlinarith only[pr])
   linarith only[q]
theorem highContact(b:I→ℚ)(nn:∀j,0≤ b j)(i:I)(mx:∀j,pm b j≤ pm b i)(s:ℚ)(sn:0≤ s)
 (cost:(∑j,b j*b (j+1))≤ s^2)(ex:s< uncovered b i):pm b i≤3*s:=by
 have r1:(∑j,b (i+j))=∑j,b j:=rotate b i
 have r2:(∑j,b (i+j)*b (i+j+1))=∑j,b j*b (j+1):=rotate (fun j=>b j*b (j+1)) i
 have a01:∀i:I,i+0=i:=by decide +kernel
 have a10:∀i:I,i+1+1=i+2:=by decide +kernel
 have a21:∀i:I,i+2+1=i+3:=by decide +kernel
 have a31:∀i:I,i+3+1=i+4:=by decide +kernel
 have a41:∀i:I,i+4+1=i:=by decide +kernel
 have a32:∀i:I,i+3+2=i:=by decide +kernel
 have a22:∀i:I,i+2+2=i+4:=by decide +kernel
 have y:=mx (i+3);have z:=mx (i+2)
 simp only[pm,a32,a22]at y z
 unfold uncovered pm at ex
 rw[←r1,expand5]at ex
 rw[←r2,expand5]at cost
 simp only[a01,a10,a21,a31,a41]at ex cost
 exact large_pair (b i) (b (i+2)) (b (i+1)) (b (i+3)) (b (i+4)) s (nn _) (nn _) (nn _) (nn _) (nn _) sn
   (by linarith only[y]) (by linarith only[z]) (by linarith only[ex]) (by linarith only[cost])
theorem price46(b g d r h s u z k M:ℚ)(bn:0≤ b)(gn:0≤ g)(dr:d≤ r)(rh:r≤ h)(kn:0≤ k)
 (bu:b≤ u)(inc:b*(1/5-r-b-g-d)≤ M)(small:M≤ z*(1/5-2*h-z))
 (step:s≤ k*(1/5-2*h-s-z))(pos:0<1/5-2*h-s-z)
 (hi:s< b→2/5-g-d≤3*s+b)(far:u-z≤ k*(2/5-h-3*s-u)):
 b≤ z+k*g:=by
 by_cases low:b≤ s
 · by_cases bz:b≤ z
   · linarith only[bz,mul_nonneg kn gn]
   · have zz:0≤ b-z:=sub_nonneg.mpr (le_of_not_ge bz)
     have adj:=mul_nonneg bn (show 0≤2*h-r-d by linarith only[dr,rh])
     have step1:=mul_nonneg zz (sub_nonneg.mpr low)
     have step2:=mul_nonneg (sub_nonneg.mpr low) gn
     have step3:=mul_le_mul_of_nonneg_right step gn
     apply le_of_mul_le_mul_right (a:=(1/5-2*h-s-z)) _ pos
     nlinarith only[adj,inc,small,step1,step2,step3]
 · have v:=hi (lt_of_not_ge low)
   have a:2/5-h-3*s-u≤ g:=by linarith only[v,rh,dr,bu]
   linarith only[mul_le_mul_of_nonneg_left a kn,far,bu]
end
end HighCap46

/- # The sharper integrated contact price for a maximum-degree-sum anchor. -/
namespace HighCap46
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44
open HighSharp45 (SharpCover uncovered pm uncovered_eq priceCycle nnF)
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem rows46 (sharp:SharpCover)(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:3961/10000≤ ed G w w)(f:I→ V):
 let r:=cap G w f 5;let M:=Mval G w f;let D:=DD G w f;let R:=RR G w f
 ∃(C:V→ I)(T:ℚ), ed (badGraph G C) w w≤2*T+R ∧ 0≤ T ∧
  ∀h s u z k:ℚ, r≤ h → 0≤ s → M≤ s^2 → 0≤ u → 9*M≤5*u^2 → 0≤ k →
     M≤ z*(1/5-2*h-z) → s≤ k*(1/5-2*h-s-z) → 0<1/5-2*h-s-z →
     u-z≤ k*(2/5-h-3*s-u) → T≤ r*z+k*D:=by
 classical
 let l:=label G f;let v:=cvec G w f;let r:=cap G w f 5;let M:=Mval G w f;let D:=DD G w f;let R:=RR G w f
 let d:=fun (x:V)(i:I)=>deg G (v i.castSucc) x
 let gap:=fun x=>2/5-deg G w x;let rd:=deg G (v 5)
 have vn:∀i x,0≤ v i x:=fun i=>ann wn _ _
 have dn(x:V)(i:I):0≤ d x i:=nnF (vn _) (fun y=>bv0 _)
 have ds(x:V):(∑i,d x i*d x (i+1))≤ M:=sum_le_sum (fun i _=>commonCost G tri (vn _) (vn _) x)
 have mm(x:V):∃i,∀j,pm (d x) j≤ pm (d x) i:=by
   obtain ⟨i,_,h⟩:=exists_max_image (univ:Finset I) (pm (d x)) univ_nonempty
   exact ⟨i,fun j=>h j (mem_univ _)⟩
 let P:=fun x=>Classical.choose (mm x)
 let K:=fun x=>P x+1
 let b:=fun x=>uncovered (d x) (P x)
 have beq(x:V):b x=∑i,if cyc (K x) i then (0:ℚ) else d x i:=uncovered_eq _ _
 have bn(x:V):0≤ b x:=by rw[beq];apply sum_nonneg;intro i _;split_ifs <;> simp[dn]
 have bq(x:V):5*(b x)^2≤9*M:=le_trans (sharp _ (dn x) _ (Classical.choose_spec (mm x))) (mul_le_mul_of_nonneg_left (ds x) (by norm_num))
 have dcap(x:V)(i:I):d x i≤1/5+r:=by
   apply le_trans _ ((frame G tri wn mw alpha dc p f).1 i).2
   change av (v i.castSucc) _≤ total (v i.castSucc)
   rw[←one_mul (total _),←av_const];exact av_mono (vn _) (fun y=>bv1 _)
 have dsum(x:V):(∑i,d x i)+rd x=deg G w x:=by
   have h:=av_part w (fun y=>bv (G.Adj x y)) l
   rw[expand6]at h;exact h.symm
 have incident(x:V):b x*(1/5-r-b x-gap x-rd x)≤ M:=by
   let i:=P x;let a:=d x i;let a':=d x (i+2)
   have bplus:b x+a+a'=∑i,d x i:=by dsimp only[b,uncovered,pm,a,a',i];ring
   have low:1/5-r-b x-gap x-rd x≤ min a a':=by
     apply le_min
     · dsimp only[gap];linarith only[bplus,dsum x,dcap x (i+2),show a'=d x (i+2) from rfl]
     · dsimp only[gap];linarith only[bplus,dsum x,dcap x i,show a=d x i from rfl]
   have pp:=priceCycle (d x) (dn x) i
   have pc:min a a'*b x≤ M:=by
     apply le_trans _ (ds x)
     change min a a'*((∑j,d x j)-(a+a'))≤_
     rw[show (∑j,d x j)-(a+a')=(∑j,d x j)-a-a' by ring]
     exact pp
   nlinarith only[pc,mul_le_mul_of_nonneg_left low (bn x)]
 let C:=fun x=>if h:(l x).val<5 then (⟨(l x).val,h⟩:I) else K x
 let B:=badGraph G C
 have labelC(x:V)(j:I)(hx:l x=j.castSucc):C x=j:=by
   dsimp only[C];simp[hx,j.isLt]
 have outC(x:V)(hx:l x=5):C x=K x:=by dsimp only[C];simp[hx]
 have zero(j k:I):ed B (v j.castSucc) (v k.castSucc)=0:=by
   apply ed_onClasses;intro x y hx hy
   rintro ⟨xy,cz⟩
   rw[labelC x j hx,labelC y k hy] at cz
   exact coreAdj G tri hx hy cz xy
 have degB(x:V)(hx:l x=5)(i:I):deg B (v i.castSucc) x=(if cyc (K x) i then 0 else d x i):=by
   dsimp only[deg,d,av];by_cases h:cyc (K x) i=true
   · rw[if_pos h];apply sum_eq_zero;intro y _
     by_cases hy:l y=i.castSucc
     · have no:¬B.Adj x y:=fun h' =>by have bad:=h'.2;rw[outC x hx,labelC y i hy,h]at bad;contradiction
       simp[bv,no]
     · simp[cvec,atag,v,show label G f y≠i.castSucc from hy]
   · rw[if_neg h];apply sum_congr rfl;intro y _
     by_cases hy:l y=i.castSucc
     · have eq:B.Adj x y↔G.Adj x y:=by
         change (_ ∧ cyc (C x) (C y)=false)↔_
         rw[outC x hx,labelC y i hy];simp [Bool.eq_false_iff.mpr h]
       simp only[bv,eq]
     · simp[cvec,atag,v,show label G f y≠i.castSucc from hy]

 have row:(∑i:I,ed B (v 5) (v i.castSucc))=av (v 5) b:=by
   change (∑i:I,av (v 5) (fun x=>deg B (v i.castSucc) x))=_
   rw[←av_fin_sum];unfold av;apply sum_congr rfl;intro x _
   by_cases hx:l x=5
   · simp_rw[degB x hx];rw[beq]
   · simp[cvec,atag,v,show label G f x≠5 from hx]
 let A:=fun (i j:Fin 6)=>ed B (v i) (v j)
 have all:ed B w w=∑i,∑j,A i j:=by
   change bi w w _=_;rw[bi_partL w w l];apply sum_congr rfl;intro i _;exact bi_partR _ w l _
 have form:=frameCount A (fun i j=>ed_sym B _ _) (fun i j _=>zero i j)
 have zs:(∑i:I,A i.castSucc (i+1).castSucc)=0:=sum_eq_zero (fun i _=>zero i _)

 have rr:ed B (v 5) (v 5)≤ R:=by
   apply bi_mono (vn _) (vn _);intro x y;by_cases xy:B.Adj x y
   · simp[bv,xy,xy.1]
   · simp only[bv,if_neg xy];exact bv0 (G.Adj x y)
 refine ⟨C,av (v 5) b,?_,nnF (vn 5) bn,?_⟩
 · change ed B w w≤_;rw[all,form,zs];change 2*0+2*(∑i:I,ed B (v 5) (v i.castSucc))+ed B (v 5) (v 5)≤_
   linarith only[row,rr]
 · intro h s u z k rh sn ms un mu kn mz step pos far
   have rdle(x:V):rd x≤ r:=by
     change av (v 5) _≤ total (v 5)
     rw[←one_mul (total _),←av_const];exact av_mono (vn 5) (fun _=>bv1 _)
   have each(x:V):b x≤ z+k*gap x:=by
     have bu:b x≤ u:=by
       by_contra! h
       have pos:=mul_pos (sub_pos.mpr h) (show 0< b x+u by linarith)
       nlinarith only[pos,mu,bq x]
     apply price46 (b x) (gap x) (rd x) r h s u z k M (bn x) (sub_nonneg.mpr (dc x)) (rdle x) rh kn bu (incident x) mz step pos _ far
     intro hb
     have ab:=highContact (d x) (dn x) (P x) (Classical.choose_spec (mm x)) s sn ((ds x).trans ms) hb
     change (2/5-(2/5-deg G w x))-rd x≤3*s+uncovered (d x) (P x)
     unfold uncovered;linarith only[dsum x,ab]
   have total:=av_mono (vn 5) each
   rw[av_add,av_const,av_scale]at total
   change av (v 5) b≤ r*z+k*D
   change av (v 5) b≤ z*r+k*D at total
   simpa only[mul_comm z r] using total
end
end HighCap46

/- # Exact two-budget half-density certificate; 208 verified rational leaves. -/
namespace HighCap46
noncomputable section
private structure Region (r m d e T:ℚ):Prop where
 rn:0≤ r
 mn:0≤ m
 dn:0≤ d
 en:0≤ e
 rc:r≤11/500
 ec:e≤ r^2/2
 coupled:m+d+e/2≤ eps/2+r^2
 budget:r*(1/5-r)+d≤ eps
 price:∀h s u z k:ℚ,r≤ h → 0≤ s → m≤ s^2 → 0≤ u → 9*m≤5*u^2 → 0≤ k →
     m≤ z*(1/5-2*h-z) → s≤ k*(1/5-2*h-s-z) → 0<1/5-2*h-s-z →
     u-z≤ k*(2/5-h-3*s-u) → T≤ r*z+k*d
variable {r m d e T:ℚ}
theorem smallM(P:Region r m d e T):m≤ eps/2+(11/500:ℚ)^2:=by
 have q:r^2≤(11/500:ℚ)^2:=sq_le_sq' (by linarith only[P.rn]) P.rc
 linarith only[P.coupled,P.dn,P.en,q]
private def Flags(a b l h s u z k:ℚ)(isP:Bool):Prop:=
 0≤ s ∧ h≤ s^2 ∧ 0≤ u ∧ 9*h≤5*u^2 ∧ 0≤ k ∧ k≤1 ∧ 0≤ z ∧ h≤ z*(1/5-2*b-z) ∧
 s≤ k*(1/5-2*b-s-z) ∧ 0<1/5-2*b-s-z ∧ u-z≤ k*(2/5-b-3*s-u) ∧
 (if isP then 2*b*z+2*k*(eps-a*(1/5-b))+b^2/2 else
  2*b*z+2*k*(eps/2+b^2-l)+(1-k)*b^2/2)≤1/1000
private instance (a b l h s u z k:ℚ)(isP:Bool):Decidable (Flags a b l h s u z k isP):=by unfold Flags;infer_instance
theorem pay(P:Region r m d e T)(a b l h s u z k:ℚ)(isP:Bool)
 (ar:a≤ r)(rb:r≤ b)(lm:l≤ m)(mh:m≤ h)(bn:0≤1/5-b)(ok:Flags a b l h s u z k isP):2*T+e≤1/1000:=by
 obtain ⟨sn,hs,un,hu,kn,ku,zn,hz,step,pos,far,scalar⟩:=ok
 have qt:=P.price b s u z k rb sn (mh.trans hs) un ((mul_le_mul_of_nonneg_left mh (by norm_num)).trans hu) kn (mh.trans hz) step pos far
 have bz:=mul_le_mul_of_nonneg_right rb zn
 have sq:r^2≤ b^2:=sq_le_sq' (by linarith only[P.rn,rb]) rb
 have ce:e≤ b^2/2:=by linarith only[sq,P.ec]
 cases isP with
 | false =>
   simp at scalar
   have cc:=P.coupled
   have df:2*k*(d+e/2)≤2*k*(eps/2+b^2-l):=mul_le_mul_of_nonneg_left (by linarith only[cc,sq,lm]) (by positivity)
   have ee:=mul_le_mul_of_nonneg_left ce (sub_nonneg.mpr ku)
   nlinarith only[df,ee,qt,bz,scalar]
 | true =>
   simp at scalar
   have low:a*(1/5-b)≤ r*(1/5-r):=mul_le_mul ar (by linarith only[rb]) bn P.rn
   have dd:=mul_le_mul_of_nonneg_left (show d≤ eps-a*(1/5-b) by linarith only[low,P.budget]) kn
   nlinarith only[qt,bz,dd,ce,scalar]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_1(P:Region r m d e T)(_ar:(0:ℚ)≤ r)(_rb:r≤(11/1000:ℚ))(_lm:(0:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/1000000:ℚ) with h0|h0
 · rcases le_total m (1217/2000000:ℚ) with h1|h1
   · exact pay P (0:ℚ) (11/1000:ℚ) (0:ℚ) (1217/2000000:ℚ) (6167/250000:ℚ) (4137/125000:ℚ) (3487/1000000:ℚ) (10289/62500:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (0:ℚ) (11/1000:ℚ) (1217/2000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (7123/1000000:ℚ) (64133/250000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total m (3651/2000000:ℚ) with h1|h1
   · exact pay P (0:ℚ) (11/1000:ℚ) (1217/1000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (10927/1000000:ℚ) (343603/1000000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (0:ℚ) (11/1000:ℚ) (3651/2000000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (7463/500000:ℚ) (433769/1000000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_4(P:Region r m d e T)(_ar:(11/800:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(1217/2000000:ℚ)≤ m)(_mh:m≤(1217/1000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (3651/4000000:ℚ) with h0|h0
 · exact pay P (11/800:ℚ) (33/2000:ℚ) (1217/2000000:ℚ) (3651/4000000:ℚ) (7553/250000:ℚ) (20267/500000:ℚ) (2829/500000:ℚ) (115199/500000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total m (8519/8000000:ℚ) with h1|h1
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (3651/4000000:ℚ) (8519/8000000:ℚ) (32633/1000000:ℚ) (43781/1000000:ℚ) (6641/1000000:ℚ) (255493/1000000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (8519/8000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (7637/1000000:ℚ) (280261/1000000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_3(P:Region r m d e T)(_ar:(11/1000:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(1217/2000000:ℚ)≤ m)(_mh:m≤(1217/1000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (11/800:ℚ) with h0|h0
 · rcases le_total m (3651/4000000:ℚ) with h1|h1
   · exact pay P (11/1000:ℚ) (11/800:ℚ) (1217/2000000:ℚ) (3651/4000000:ℚ) (7553/250000:ℚ) (20267/500000:ℚ) (1093/200000:ℚ) (220811/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/1000:ℚ) (11/800:ℚ) (3651/4000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (737/100000:ℚ) (66963/250000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_4 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_2(P:Region r m d e T)(_ar:(11/1000:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(0:ℚ)≤ m)(_mh:m≤(1217/1000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/2000000:ℚ) with h0|h0
 · exact pay P (11/1000:ℚ) (33/2000:ℚ) (0:ℚ) (1217/2000000:ℚ) (6167/250000:ℚ) (4137/125000:ℚ) (3727/1000000:ℚ) (88987/500000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_3 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_6(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(1217/2000000:ℚ)≤ m)(_mh:m≤(1217/1000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (77/4000:ℚ) with h0|h0
 · rcases le_total r (143/8000:ℚ) with h1|h1
   · exact pay P (33/2000:ℚ) (143/8000:ℚ) (1217/2000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (3889/500000:ℚ) (11477/40000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (143/8000:ℚ) (77/4000:ℚ) (1217/2000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (317/40000:ℚ) (36741/125000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (77/4000:ℚ) (11/500:ℚ) (1217/2000000:ℚ) (1217/1000000:ℚ) (17443/500000:ℚ) (11701/250000:ℚ) (8237/1000000:ℚ) (309063/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_5(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(0:ℚ)≤ m)(_mh:m≤(1217/1000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/2000000:ℚ) with h0|h0
 · exact pay P (33/2000:ℚ) (11/500:ℚ) (0:ℚ) (1217/2000000:ℚ) (6167/250000:ℚ) (4137/125000:ℚ) (1001/250000:ℚ) (24217/125000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_6 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_9(P:Region r m d e T)(_ar:(11/800:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/800000:ℚ) with h0|h0
 · rcases le_total m (10953/8000000:ℚ) with h1|h1
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (1217/1000000:ℚ) (10953/8000000:ℚ) (18501/500000:ℚ) (49643/1000000:ℚ) (4323/500000:ℚ) (60983/200000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (10953/8000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (967/100000:ℚ) (10301/31250:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total m (13387/8000000:ℚ) with h1|h1
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (1217/800000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (10707/1000000:ℚ) (88631/250000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/800:ℚ) (33/2000:ℚ) (13387/8000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (147/12500:ℚ) (18987/50000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_8(P:Region r m d e T)(_ar:(11/1000:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (11/800:ℚ) with h0|h0
 · rcases le_total m (1217/800000:ℚ) with h1|h1
   · exact pay P (11/1000:ℚ) (11/800:ℚ) (1217/1000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (9323/1000000:ℚ) (314111/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/1000:ℚ) (11/800:ℚ) (1217/800000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (11327/1000000:ℚ) (360719/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_9 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_7(P:Region r m d e T)(_ar:(11/1000:ℚ)≤ r)(_rb:r≤(33/2000:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (3651/2000000:ℚ) with h0|h0
 · exact section46_8 P _ar _rb _lm h0
 · exact pay P (11/1000:ℚ) (33/2000:ℚ) (3651/2000000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (8067/500000:ℚ) (242963/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_13(P:Region r m d e T)(_ar:(11/640:ℚ)≤ r)(_rb:r≤(143/8000:ℚ))(_lm:(10953/8000000:ℚ)≤ m)(_mh:m≤(1217/800000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (23123/16000000:ℚ) with h0|h0
 · exact pay P (11/640:ℚ) (143/8000:ℚ) (10953/8000000:ℚ) (23123/16000000:ℚ) (594/15625:ℚ) (12751/250000:ℚ) (9329/1000000:ℚ) (81297/250000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total r (561/32000:ℚ) with h1|h1
   · exact pay P (11/640:ℚ) (561/32000:ℚ) (23123/16000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (9807/1000000:ℚ) (83969/250000:ℚ) false _ar h1 h0 _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (561/32000:ℚ) (143/8000:ℚ) (23123/16000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (9853/1000000:ℚ) (338011/1000000:ℚ) true h1 _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_12(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(143/8000:ℚ))(_lm:(10953/8000000:ℚ)≤ m)(_mh:m≤(1217/800000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (11/640:ℚ) with h0|h0
 · rcases le_total m (23123/16000000:ℚ) with h1|h1
   · exact pay P (33/2000:ℚ) (11/640:ℚ) (10953/8000000:ℚ) (23123/16000000:ℚ) (594/15625:ℚ) (12751/250000:ℚ) (4621/500000:ℚ) (321171/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (33/2000:ℚ) (11/640:ℚ) (23123/16000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (9761/1000000:ℚ) (333767/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_13 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_11(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(143/8000:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(1217/800000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (10953/8000000:ℚ) with h0|h0
 · rcases le_total r (11/640:ℚ) with h1|h1
   · exact pay P (33/2000:ℚ) (11/640:ℚ) (1217/1000000:ℚ) (10953/8000000:ℚ) (18501/500000:ℚ) (49643/1000000:ℚ) (8727/1000000:ℚ) (154309/500000:ℚ) true _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (11/640:ℚ) (143/8000:ℚ) (1217/1000000:ℚ) (10953/8000000:ℚ) (18501/500000:ℚ) (49643/1000000:ℚ) (1101/125000:ℚ) (78103/250000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_12 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_10(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(1217/800000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (143/8000:ℚ) with h0|h0
 · exact section46_11 P _ar h0 _lm _mh
 · rcases le_total r (297/16000:ℚ) with h1|h1
   · exact pay P (143/8000:ℚ) (297/16000:ℚ) (1217/1000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (2487/250000:ℚ) (85593/250000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (297/16000:ℚ) (77/4000:ℚ) (1217/1000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (2009/200000:ℚ) (173427/500000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_14(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(143/8000:ℚ))(_lm:(1217/800000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (13387/8000000:ℚ) with h0|h0
 · rcases le_total m (25557/16000000:ℚ) with h1|h1
   · exact pay P (33/2000:ℚ) (143/8000:ℚ) (1217/800000:ℚ) (25557/16000000:ℚ) (39967/1000000:ℚ) (53621/1000000:ℚ) (10381/1000000:ℚ) (35089/100000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (33/2000:ℚ) (143/8000:ℚ) (25557/16000000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (5457/500000:ℚ) (45481/125000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (33/2000:ℚ) (143/8000:ℚ) (13387/8000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (1199/100000:ℚ) (390071/1000000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_16(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(297/16000:ℚ))(_lm:(1217/800000:ℚ)≤ m)(_mh:m≤(25557/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (583/32000:ℚ) with h0|h0
 · rcases le_total m (49897/32000000:ℚ) with h1|h1
   · exact pay P (143/8000:ℚ) (583/32000:ℚ) (1217/800000:ℚ) (49897/32000000:ℚ) (617/15625:ℚ) (52979/1000000:ℚ) (5083/500000:ℚ) (69333/200000:ℚ) true _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (143/8000:ℚ) (583/32000:ℚ) (49897/32000000:ℚ) (25557/16000000:ℚ) (39967/1000000:ℚ) (53621/1000000:ℚ) (163/15625:ℚ) (17659/50000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (583/32000:ℚ) (297/16000:ℚ) (1217/800000:ℚ) (25557/16000000:ℚ) (39967/1000000:ℚ) (53621/1000000:ℚ) (5241/500000:ℚ) (355497/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_18(P:Region r m d e T)(_ar:(583/32000:ℚ)≤ r)(_rb:r≤(297/16000:ℚ))(_lm:(25557/16000000:ℚ)≤ m)(_mh:m≤(13387/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1177/64000:ℚ) with h0|h0
 · rcases le_total m (52331/32000000:ℚ) with h1|h1
   · exact pay P (583/32000:ℚ) (1177/64000:ℚ) (25557/16000000:ℚ) (52331/32000000:ℚ) (1011/25000:ℚ) (3391/62500:ℚ) (429/40000:ℚ) (360899/1000000:ℚ) true _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (583/32000:ℚ) (1177/64000:ℚ) (52331/32000000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (10993/1000000:ℚ) (367477/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (1177/64000:ℚ) (297/16000:ℚ) (25557/16000000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (551/50000:ℚ) (73741/200000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_17(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(297/16000:ℚ))(_lm:(25557/16000000:ℚ)≤ m)(_mh:m≤(13387/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (583/32000:ℚ) with h0|h0
 · rcases le_total m (52331/32000000:ℚ) with h1|h1
   · exact pay P (143/8000:ℚ) (583/32000:ℚ) (25557/16000000:ℚ) (52331/32000000:ℚ) (1011/25000:ℚ) (3391/62500:ℚ) (10699/1000000:ℚ) (11241/31250:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (143/8000:ℚ) (583/32000:ℚ) (52331/32000000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (10967/1000000:ℚ) (18313/50000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_18 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_15(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(297/16000:ℚ))(_lm:(1217/800000:ℚ)≤ m)(_mh:m≤(13387/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (25557/16000000:ℚ) with h0|h0
 · exact section46_16 P _ar _rb _lm h0
 · exact section46_17 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_19(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(297/16000:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (27991/16000000:ℚ) with h0|h0
 · rcases le_total m (10953/6400000:ℚ) with h1|h1
   · exact pay P (143/8000:ℚ) (297/16000:ℚ) (13387/8000000:ℚ) (10953/6400000:ℚ) (4137/100000:ℚ) (55503/1000000:ℚ) (11291/1000000:ℚ) (375361/1000000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (143/8000:ℚ) (297/16000:ℚ) (10953/6400000:ℚ) (27991/16000000:ℚ) (41827/1000000:ℚ) (14029/250000:ℚ) (5781/500000:ℚ) (382031/1000000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (143/8000:ℚ) (297/16000:ℚ) (27991/16000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (12109/1000000:ℚ) (79093/200000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_22(P:Region r m d e T)(_ar:(297/16000:ℚ)≤ r)(_rb:r≤(121/6400:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(10953/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1199/64000:ℚ) with h0|h0
 · rcases le_total m (108313/64000000:ℚ) with h1|h1
   · exact pay P (297/16000:ℚ) (1199/64000:ℚ) (13387/8000000:ℚ) (108313/64000000:ℚ) (41139/1000000:ℚ) (27597/500000:ℚ) (11183/1000000:ℚ) (373281/1000000:ℚ) true _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (297/16000:ℚ) (1199/64000:ℚ) (108313/64000000:ℚ) (10953/6400000:ℚ) (4137/100000:ℚ) (55503/1000000:ℚ) (11319/1000000:ℚ) (47079/125000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (1199/64000:ℚ) (121/6400:ℚ) (13387/8000000:ℚ) (10953/6400000:ℚ) (4137/100000:ℚ) (55503/1000000:ℚ) (5673/500000:ℚ) (377907/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_21(P:Region r m d e T)(_ar:(297/16000:ℚ)≤ r)(_rb:r≤(121/6400:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(27991/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (10953/6400000:ℚ) with h0|h0
 · exact section46_22 P _ar _rb _lm h0
 · rcases le_total m (110747/64000000:ℚ) with h1|h1
   · exact pay P (297/16000:ℚ) (121/6400:ℚ) (10953/6400000:ℚ) (110747/64000000:ℚ) (41599/1000000:ℚ) (55811/1000000:ℚ) (11483/1000000:ℚ) (190637/500000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (297/16000:ℚ) (121/6400:ℚ) (110747/64000000:ℚ) (27991/16000000:ℚ) (41827/1000000:ℚ) (14029/250000:ℚ) (581/50000:ℚ) (7693/20000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_20(P:Region r m d e T)(_ar:(297/16000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(27991/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (121/6400:ℚ) with h0|h0
 · exact section46_21 P _ar h0 _lm _mh
 · rcases le_total r (1221/64000:ℚ) with h1|h1
   · exact pay P (121/6400:ℚ) (1221/64000:ℚ) (13387/8000000:ℚ) (27991/16000000:ℚ) (41827/1000000:ℚ) (14029/250000:ℚ) (182/15625:ℚ) (38597/100000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (1221/64000:ℚ) (77/4000:ℚ) (13387/8000000:ℚ) (27991/16000000:ℚ) (41827/1000000:ℚ) (14029/250000:ℚ) (11677/1000000:ℚ) (193651/500000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_25(P:Region r m d e T)(_ar:(121/6400:ℚ)≤ r)(_rb:r≤(1221/64000:ℚ))(_lm:(27991/16000000:ℚ)≤ m)(_mh:m≤(57199/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (113181/64000000:ℚ) with h0|h0
 · rcases le_total r (2431/128000:ℚ) with h1|h1
   · exact pay P (121/6400:ℚ) (2431/128000:ℚ) (27991/16000000:ℚ) (113181/64000000:ℚ) (42053/1000000:ℚ) (2821/50000:ℚ) (11771/1000000:ℚ) (38869/100000:ℚ) false _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (2431/128000:ℚ) (1221/64000:ℚ) (27991/16000000:ℚ) (113181/64000000:ℚ) (42053/1000000:ℚ) (2821/50000:ℚ) (5893/500000:ℚ) (389363/1000000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (121/6400:ℚ) (1221/64000:ℚ) (113181/64000000:ℚ) (57199/32000000:ℚ) (42279/1000000:ℚ) (56723/1000000:ℚ) (11923/1000000:ℚ) (49097/125000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_24(P:Region r m d e T)(_ar:(121/6400:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(27991/16000000:ℚ)≤ m)(_mh:m≤(57199/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1221/64000:ℚ) with h0|h0
 · exact section46_25 P _ar h0 _lm _mh
 · rcases le_total r (2453/128000:ℚ) with h1|h1
   · exact pay P (1221/64000:ℚ) (2453/128000:ℚ) (27991/16000000:ℚ) (57199/32000000:ℚ) (42279/1000000:ℚ) (56723/1000000:ℚ) (5969/500000:ℚ) (393459/1000000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (2453/128000:ℚ) (77/4000:ℚ) (27991/16000000:ℚ) (57199/32000000:ℚ) (42279/1000000:ℚ) (56723/1000000:ℚ) (11953/1000000:ℚ) (12317/31250:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_27(P:Region r m d e T)(_ar:(1221/64000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(57199/32000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (23123/12800000:ℚ) with h0|h0
 · rcases le_total r (2453/128000:ℚ) with h1|h1
   · exact pay P (1221/64000:ℚ) (2453/128000:ℚ) (57199/32000000:ℚ) (23123/12800000:ℚ) (42503/1000000:ℚ) (891/15625:ℚ) (3019/250000:ℚ) (4961/12500:ℚ) false _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (2453/128000:ℚ) (77/4000:ℚ) (57199/32000000:ℚ) (23123/12800000:ℚ) (42503/1000000:ℚ) (891/15625:ℚ) (12091/1000000:ℚ) (198787/500000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (1221/64000:ℚ) (77/4000:ℚ) (23123/12800000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (1223/100000:ℚ) (200509/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_26(P:Region r m d e T)(_ar:(121/6400:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(57199/32000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1221/64000:ℚ) with h0|h0
 · exact pay P (121/6400:ℚ) (1221/64000:ℚ) (57199/32000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (61/5000:ℚ) (6244/15625:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_27 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_23(P:Region r m d e T)(_ar:(121/6400:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(27991/16000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (57199/32000000:ℚ) with h0|h0
 · exact section46_24 P _ar _rb _lm h0
 · exact section46_26 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_34(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(27991/16000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1243/64000:ℚ) with h0|h0
 · rcases le_total r (99/5120:ℚ) with h1|h1
   · exact pay P (77/4000:ℚ) (99/5120:ℚ) (27991/16000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (6123/500000:ℚ) (200863/500000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (99/5120:ℚ) (1243/64000:ℚ) (27991/16000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (12261/1000000:ℚ) (402433/1000000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (1243/64000:ℚ) (627/32000:ℚ) (27991/16000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (3073/250000:ℚ) (403859/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_33(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (27991/16000000:ℚ) with h0|h0
 · exact pay P (77/4000:ℚ) (627/32000:ℚ) (13387/8000000:ℚ) (27991/16000000:ℚ) (41827/1000000:ℚ) (14029/250000:ℚ) (1467/125000:ℚ) (194999/500000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_34 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_32(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(13387/8000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (627/32000:ℚ) with h0|h0
 · exact section46_33 P _ar h0 _lm _mh
 · exact pay P (627/32000:ℚ) (319/16000:ℚ) (13387/8000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (6177/500000:ℚ) (20337/50000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_31(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(1217/800000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (13387/8000000:ℚ) with h0|h0
 · exact pay P (77/4000:ℚ) (319/16000:ℚ) (1217/800000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (281/25000:ℚ) (189423/500000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_32 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_30(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(1217/800000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (319/16000:ℚ) with h0|h0
 · exact section46_31 P _ar h0 _lm _mh
 · exact pay P (319/16000:ℚ) (33/1600:ℚ) (1217/800000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (12481/1000000:ℚ) (412641/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_29(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/800000:ℚ) with h0|h0
 · exact pay P (77/4000:ℚ) (33/1600:ℚ) (1217/1000000:ℚ) (1217/800000:ℚ) (9751/250000:ℚ) (52329/1000000:ℚ) (2561/250000:ℚ) (71239/200000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_30 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_28(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(1217/1000000:ℚ)≤ m)(_mh:m≤(3651/2000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (33/1600:ℚ) with h0|h0
 · exact section46_29 P _ar h0 _lm _mh
 · exact pay P (33/1600:ℚ) (11/500:ℚ) (1217/1000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (12743/1000000:ℚ) (106251/250000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_39(P:Region r m d e T)(_ar:(297/16000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(15821/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (1217/640000:ℚ) with h0|h0
 · rcases le_total m (59633/32000000:ℚ) with h1|h1
   · exact pay P (297/16000:ℚ) (77/4000:ℚ) (3651/2000000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (3127/250000:ℚ) (6374/15625:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (297/16000:ℚ) (77/4000:ℚ) (59633/32000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (12787/1000000:ℚ) (207443/500000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (297/16000:ℚ) (77/4000:ℚ) (1217/640000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (13349/1000000:ℚ) (214463/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_38(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(15821/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (297/16000:ℚ) with h0|h0
 · exact pay P (143/8000:ℚ) (297/16000:ℚ) (3651/2000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (2643/200000:ℚ) (422773/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_39 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_37(P:Region r m d e T)(_ar:(143/8000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (15821/8000000:ℚ) with h0|h0
 · exact section46_38 P _ar _rb _lm h0
 · exact pay P (143/8000:ℚ) (77/4000:ℚ) (15821/8000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (14487/1000000:ℚ) (28597/62500:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_36(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (143/8000:ℚ) with h0|h0
 · exact pay P (33/2000:ℚ) (143/8000:ℚ) (3651/2000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (14193/1000000:ℚ) (111037/250000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_37 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_35(P:Region r m d e T)(_ar:(33/2000:ℚ)≤ r)(_rb:r≤(77/4000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (8519/4000000:ℚ) with h0|h0
 · exact section46_36 P _ar _rb _lm h0
 · exact pay P (33/2000:ℚ) (77/4000:ℚ) (8519/4000000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (2103/125000:ℚ) (20699/40000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_41(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(1243/64000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(59633/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (118049/64000000:ℚ) with h0|h0
 · rcases le_total m (234881/128000000:ℚ) with h1|h1
   · exact pay P (77/4000:ℚ) (1243/64000:ℚ) (3651/2000000:ℚ) (234881/128000000:ℚ) (42837/1000000:ℚ) (898/15625:ℚ) (12331/1000000:ℚ) (50521/125000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (77/4000:ℚ) (1243/64000:ℚ) (234881/128000000:ℚ) (118049/64000000:ℚ) (10737/250000:ℚ) (57621/1000000:ℚ) (31/2500:ℚ) (81181/200000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (77/4000:ℚ) (1243/64000:ℚ) (118049/64000000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (627/50000:ℚ) (40939/100000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_43(P:Region r m d e T)(_ar:(1243/64000:ℚ)≤ r)(_rb:r≤(2497/128000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(59633/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (118049/64000000:ℚ) with h0|h0
 · exact pay P (1243/64000:ℚ) (2497/128000:ℚ) (3651/2000000:ℚ) (118049/64000000:ℚ) (10737/250000:ℚ) (57621/1000000:ℚ) (194/15625:ℚ) (406627/1000000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total m (47463/25600000:ℚ) with h1|h1
   · exact pay P (1243/64000:ℚ) (2497/128000:ℚ) (118049/64000000:ℚ) (47463/25600000:ℚ) (43059/1000000:ℚ) (57769/1000000:ℚ) (6243/500000:ℚ) (408377/1000000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1243/64000:ℚ) (2497/128000:ℚ) (47463/25600000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (3139/250000:ℚ) (410121/1000000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_42(P:Region r m d e T)(_ar:(1243/64000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(59633/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2497/128000:ℚ) with h0|h0
 · exact section46_43 P _ar h0 _lm _mh
 · exact pay P (2497/128000:ℚ) (627/32000:ℚ) (3651/2000000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (3143/250000:ℚ) (205427/500000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_40(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(59633/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1243/64000:ℚ) with h0|h0
 · exact section46_41 P _ar h0 _lm _mh
 · exact section46_42 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_45(P:Region r m d e T)(_ar:(1243/64000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(59633/32000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (120483/64000000:ℚ) with h0|h0
 · rcases le_total m (239749/128000000:ℚ) with h1|h1
   · exact pay P (1243/64000:ℚ) (627/32000:ℚ) (59633/32000000:ℚ) (239749/128000000:ℚ) (43279/1000000:ℚ) (11613/200000:ℚ) (6321/500000:ℚ) (6447/15625:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1243/64000:ℚ) (627/32000:ℚ) (239749/128000000:ℚ) (120483/64000000:ℚ) (43389/1000000:ℚ) (14553/250000:ℚ) (1589/125000:ℚ) (12949/31250:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (1243/64000:ℚ) (627/32000:ℚ) (120483/64000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (12853/1000000:ℚ) (208941/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_44(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(627/32000:ℚ))(_lm:(59633/32000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1243/64000:ℚ) with h0|h0
 · exact pay P (77/4000:ℚ) (1243/64000:ℚ) (59633/32000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (641/50000:ℚ) (416379/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_45 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_49(P:Region r m d e T)(_ar:(627/32000:ℚ)≤ r)(_rb:r≤(253/12800:ℚ))(_lm:(120483/64000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2519/128000:ℚ) with h0|h0
 · exact pay P (627/32000:ℚ) (2519/128000:ℚ) (120483/64000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (12869/1000000:ℚ) (104659/250000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · rcases le_total m (242183/128000000:ℚ) with h1|h1
   · exact pay P (2519/128000:ℚ) (253/12800:ℚ) (120483/64000000:ℚ) (242183/128000000:ℚ) (21749/500000:ℚ) (58359/1000000:ℚ) (2563/200000:ℚ) (3341/8000:ℚ) true h0 _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (2519/128000:ℚ) (253/12800:ℚ) (242183/128000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (2577/200000:ℚ) (6553/15625:ℚ) false h0 _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_48(P:Region r m d e T)(_ar:(627/32000:ℚ)≤ r)(_rb:r≤(253/12800:ℚ))(_lm:(59633/32000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (120483/64000000:ℚ) with h0|h0
 · rcases le_total r (2519/128000:ℚ) with h1|h1
   · exact pay P (627/32000:ℚ) (2519/128000:ℚ) (59633/32000000:ℚ) (120483/64000000:ℚ) (43389/1000000:ℚ) (14553/250000:ℚ) (1591/125000:ℚ) (51889/125000:ℚ) true _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (2519/128000:ℚ) (253/12800:ℚ) (59633/32000000:ℚ) (120483/64000000:ℚ) (43389/1000000:ℚ) (14553/250000:ℚ) (1593/125000:ℚ) (20793/50000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_49 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_47(P:Region r m d e T)(_ar:(627/32000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(59633/32000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (253/12800:ℚ) with h0|h0
 · exact section46_48 P _ar h0 _lm _mh
 · rcases le_total r (2541/128000:ℚ) with h1|h1
   · exact pay P (253/12800:ℚ) (2541/128000:ℚ) (59633/32000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (6451/500000:ℚ) (105039/250000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (2541/128000:ℚ) (319/16000:ℚ) (59633/32000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (6459/500000:ℚ) (420917/1000000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_46(P:Region r m d e T)(_ar:(627/32000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (59633/32000000:ℚ) with h0|h0
 · rcases le_total r (253/12800:ℚ) with h1|h1
   · exact pay P (627/32000:ℚ) (253/12800:ℚ) (3651/2000000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (12603/1000000:ℚ) (16493/40000:ℚ) true _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (253/12800:ℚ) (319/16000:ℚ) (3651/2000000:ℚ) (59633/32000000:ℚ) (43169/1000000:ℚ) (57917/1000000:ℚ) (2527/200000:ℚ) (41381/100000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact section46_47 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_52(P:Region r m d e T)(_ar:(253/12800:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(1217/640000:ℚ)≤ m)(_mh:m≤(122917/64000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2541/128000:ℚ) with h0|h0
 · rcases le_total m (244617/128000000:ℚ) with h1|h1
   · exact pay P (253/12800:ℚ) (2541/128000:ℚ) (1217/640000:ℚ) (244617/128000000:ℚ) (10929/250000:ℚ) (58651/1000000:ℚ) (3243/250000:ℚ) (421933/1000000:ℚ) true _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (253/12800:ℚ) (2541/128000:ℚ) (244617/128000000:ℚ) (122917/64000000:ℚ) (1753/40000:ℚ) (58797/1000000:ℚ) (13043/1000000:ℚ) (211861/500000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (2541/128000:ℚ) (319/16000:ℚ) (1217/640000:ℚ) (122917/64000000:ℚ) (1753/40000:ℚ) (58797/1000000:ℚ) (653/50000:ℚ) (424497/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_53(P:Region r m d e T)(_ar:(253/12800:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(122917/64000000:ℚ)≤ m)(_mh:m≤(62067/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2541/128000:ℚ) with h0|h0
 · exact pay P (253/12800:ℚ) (2541/128000:ℚ) (122917/64000000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (2637/200000:ℚ) (427289/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · rcases le_total m (247051/128000000:ℚ) with h1|h1
   · exact pay P (2541/128000:ℚ) (319/16000:ℚ) (122917/64000000:ℚ) (247051/128000000:ℚ) (43933/1000000:ℚ) (29471/500000:ℚ) (13131/1000000:ℚ) (213141/500000:ℚ) true h0 _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (2541/128000:ℚ) (319/16000:ℚ) (247051/128000000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (6601/500000:ℚ) (428073/1000000:ℚ) false h0 _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_51(P:Region r m d e T)(_ar:(253/12800:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(1217/640000:ℚ)≤ m)(_mh:m≤(62067/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (122917/64000000:ℚ) with h0|h0
 · exact section46_52 P _ar _rb _lm h0
 · exact section46_53 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_50(P:Region r m d e T)(_ar:(627/32000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(1217/640000:ℚ)≤ m)(_mh:m≤(62067/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (253/12800:ℚ) with h0|h0
 · rcases le_total m (122917/64000000:ℚ) with h1|h1
   · exact pay P (627/32000:ℚ) (253/12800:ℚ) (1217/640000:ℚ) (122917/64000000:ℚ) (1753/40000:ℚ) (58797/1000000:ℚ) (13027/1000000:ℚ) (422953/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (627/32000:ℚ) (253/12800:ℚ) (122917/64000000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (823/62500:ℚ) (426507/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_51 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_54(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(1217/640000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (649/32000:ℚ) with h0|h0
 · rcases le_total r (1287/64000:ℚ) with h1|h1
   · exact pay P (319/16000:ℚ) (1287/64000:ℚ) (3651/2000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (1619/125000:ℚ) (211229/500000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (1287/64000:ℚ) (649/32000:ℚ) (3651/2000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (2597/200000:ℚ) (84801/200000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (649/32000:ℚ) (33/1600:ℚ) (3651/2000000:ℚ) (1217/640000:ℚ) (43607/1000000:ℚ) (11701/200000:ℚ) (3263/250000:ℚ) (427139/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_55(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(1217/640000:ℚ)≤ m)(_mh:m≤(62067/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1287/64000:ℚ) with h0|h0
 · rcases le_total r (2563/128000:ℚ) with h1|h1
   · exact pay P (319/16000:ℚ) (2563/128000:ℚ) (1217/640000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (13219/1000000:ℚ) (428861/1000000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (2563/128000:ℚ) (1287/64000:ℚ) (1217/640000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (3309/250000:ℚ) (429651/1000000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (1287/64000:ℚ) (649/32000:ℚ) (1217/640000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (1327/100000:ℚ) (10781/25000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_59(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(2563/128000:ℚ))(_lm:(62067/32000000:ℚ)≤ m)(_mh:m≤(125351/64000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (49897/25600000:ℚ) with h0|h0
 · rcases le_total r (1023/51200:ℚ) with h1|h1
   · exact pay P (319/16000:ℚ) (1023/51200:ℚ) (62067/32000000:ℚ) (49897/25600000:ℚ) (44149/1000000:ℚ) (1851/31250:ℚ) (6641/500000:ℚ) (430269/1000000:ℚ) false _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (1023/51200:ℚ) (2563/128000:ℚ) (62067/32000000:ℚ) (49897/25600000:ℚ) (44149/1000000:ℚ) (1851/31250:ℚ) (13291/1000000:ℚ) (430667/1000000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (319/16000:ℚ) (2563/128000:ℚ) (49897/25600000:ℚ) (125351/64000000:ℚ) (44257/1000000:ℚ) (3711/62500:ℚ) (6681/500000:ℚ) (108119/250000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_58(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(1287/64000:ℚ))(_lm:(62067/32000000:ℚ)≤ m)(_mh:m≤(125351/64000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2563/128000:ℚ) with h0|h0
 · exact section46_59 P _ar h0 _lm _mh
 · exact pay P (2563/128000:ℚ) (1287/64000:ℚ) (62067/32000000:ℚ) (125351/64000000:ℚ) (44257/1000000:ℚ) (3711/62500:ℚ) (13379/1000000:ℚ) (108319/250000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_57(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(1287/64000:ℚ))(_lm:(62067/32000000:ℚ)≤ m)(_mh:m≤(15821/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (125351/64000000:ℚ) with h0|h0
 · exact section46_58 P _ar _rb _lm h0
 · rcases le_total m (251919/128000000:ℚ) with h1|h1
   · exact pay P (319/16000:ℚ) (1287/64000:ℚ) (125351/64000000:ℚ) (251919/128000000:ℚ) (11091/250000:ℚ) (186/3125:ℚ) (13451/1000000:ℚ) (217543/500000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (319/16000:ℚ) (1287/64000:ℚ) (251919/128000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (6761/500000:ℚ) (218449/500000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_56(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(62067/32000000:ℚ)≤ m)(_mh:m≤(15821/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1287/64000:ℚ) with h0|h0
 · exact section46_57 P _ar h0 _lm _mh
 · rcases le_total r (517/25600:ℚ) with h1|h1
   · exact pay P (1287/64000:ℚ) (517/25600:ℚ) (62067/32000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (677/50000:ℚ) (218857/500000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (517/25600:ℚ) (649/32000:ℚ) (62067/32000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (13557/1000000:ℚ) (438529/1000000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_60(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(319/16000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (32859/16000000:ℚ) with h0|h0
 · rcases le_total m (64501/32000000:ℚ) with h1|h1
   · exact pay P (77/4000:ℚ) (319/16000:ℚ) (15821/8000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (13773/1000000:ℚ) (110633/250000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (77/4000:ℚ) (319/16000:ℚ) (64501/32000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (14061/1000000:ℚ) (17993/40000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (77/4000:ℚ) (319/16000:ℚ) (32859/16000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (14639/1000000:ℚ) (92917/200000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_64(P:Region r m d e T)(_ar:(1287/64000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(25557/12800000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (517/25600:ℚ) with h0|h0
 · rcases le_total m (254353/128000000:ℚ) with h1|h1
   · exact pay P (1287/64000:ℚ) (517/25600:ℚ) (15821/8000000:ℚ) (254353/128000000:ℚ) (22289/500000:ℚ) (59807/1000000:ℚ) (13611/1000000:ℚ) (439537/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1287/64000:ℚ) (517/25600:ℚ) (254353/128000000:ℚ) (25557/12800000:ℚ) (11171/250000:ℚ) (1199/20000:ℚ) (13683/1000000:ℚ) (441357/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · rcases le_total r (5181/256000:ℚ) with h1|h1
   · exact pay P (517/25600:ℚ) (5181/256000:ℚ) (15821/8000000:ℚ) (25557/12800000:ℚ) (11171/250000:ℚ) (1199/20000:ℚ) (3423/250000:ℚ) (441771/1000000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (5181/256000:ℚ) (649/32000:ℚ) (15821/8000000:ℚ) (25557/12800000:ℚ) (11171/250000:ℚ) (1199/20000:ℚ) (13701/1000000:ℚ) (221093/500000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_63(P:Region r m d e T)(_ar:(1287/64000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(64501/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (25557/12800000:ℚ) with h0|h0
 · exact section46_64 P _ar _rb _lm h0
 · rcases le_total m (256787/128000000:ℚ) with h1|h1
   · exact pay P (1287/64000:ℚ) (649/32000:ℚ) (25557/12800000:ℚ) (256787/128000000:ℚ) (44791/1000000:ℚ) (60093/1000000:ℚ) (13773/1000000:ℚ) (6938/15625:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1287/64000:ℚ) (649/32000:ℚ) (256787/128000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (2769/200000:ℚ) (445869/1000000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_62(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(64501/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1287/64000:ℚ) with h0|h0
 · rcases le_total m (25557/12800000:ℚ) with h1|h1
   · exact pay P (319/16000:ℚ) (1287/64000:ℚ) (15821/8000000:ℚ) (25557/12800000:ℚ) (11171/250000:ℚ) (1199/20000:ℚ) (6833/500000:ℚ) (88107/200000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (319/16000:ℚ) (1287/64000:ℚ) (25557/12800000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (13809/1000000:ℚ) (222097/500000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_63 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_61(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(649/32000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(32859/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (64501/32000000:ℚ) with h0|h0
 · exact section46_62 P _ar _rb _lm h0
 · exact pay P (319/16000:ℚ) (649/32000:ℚ) (64501/32000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (2827/200000:ℚ) (453251/1000000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_66(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(1309/64000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(64501/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2607/128000:ℚ) with h0|h0
 · rcases le_total r (5203/256000:ℚ) with h1|h1
   · exact pay P (649/32000:ℚ) (5203/256000:ℚ) (15821/8000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (6927/500000:ℚ) (44629/100000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (5203/256000:ℚ) (2607/128000:ℚ) (15821/8000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (13863/1000000:ℚ) (55839/125000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (2607/128000:ℚ) (1309/64000:ℚ) (15821/8000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (13881/1000000:ℚ) (447557/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_65(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(64501/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1309/64000:ℚ) with h0|h0
 · exact section46_66 P _ar h0 _lm _mh
 · exact pay P (1309/64000:ℚ) (33/1600:ℚ) (15821/8000000:ℚ) (64501/32000000:ℚ) (44897/1000000:ℚ) (12047/200000:ℚ) (6959/500000:ℚ) (449263/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_69(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(1309/64000:ℚ))(_lm:(64501/32000000:ℚ)≤ m)(_mh:m≤(130219/64000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2607/128000:ℚ) with h0|h0
 · exact pay P (649/32000:ℚ) (2607/128000:ℚ) (64501/32000000:ℚ) (130219/64000000:ℚ) (11277/250000:ℚ) (30259/500000:ℚ) (1751/125000:ℚ) (450407/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · rcases le_total m (259221/128000000:ℚ) with h1|h1
   · exact pay P (2607/128000:ℚ) (1309/64000:ℚ) (64501/32000000:ℚ) (259221/128000000:ℚ) (22501/500000:ℚ) (60377/1000000:ℚ) (6977/500000:ℚ) (449401/1000000:ℚ) true h0 _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (2607/128000:ℚ) (1309/64000:ℚ) (259221/128000000:ℚ) (130219/64000000:ℚ) (11277/250000:ℚ) (30259/500000:ℚ) (7013/500000:ℚ) (225631/500000:ℚ) false h0 _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_68(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(1309/64000:ℚ))(_lm:(64501/32000000:ℚ)≤ m)(_mh:m≤(32859/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (130219/64000000:ℚ) with h0|h0
 · exact section46_69 P _ar _rb _lm h0
 · exact pay P (649/32000:ℚ) (1309/64000:ℚ) (130219/64000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (3543/250000:ℚ) (454983/1000000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_70(P:Region r m d e T)(_ar:(1309/64000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(64501/32000000:ℚ)≤ m)(_mh:m≤(32859/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2629/128000:ℚ) with h0|h0
 · rcases le_total r (5247/256000:ℚ) with h1|h1
   · exact pay P (1309/64000:ℚ) (5247/256000:ℚ) (64501/32000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (14181/1000000:ℚ) (455417/1000000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (5247/256000:ℚ) (2629/128000:ℚ) (64501/32000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (1419/100000:ℚ) (113963/250000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (2629/128000:ℚ) (33/1600:ℚ) (64501/32000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (14209/1000000:ℚ) (456729/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_67(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(64501/32000000:ℚ)≤ m)(_mh:m≤(32859/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1309/64000:ℚ) with h0|h0
 · exact section46_68 P _ar h0 _lm _mh
 · exact section46_70 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_74(P:Region r m d e T)(_ar:(1309/64000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(13387/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (132653/64000000:ℚ) with h0|h0
 · rcases le_total m (264089/128000000:ℚ) with h1|h1
   · exact pay P (1309/64000:ℚ) (33/1600:ℚ) (32859/16000000:ℚ) (264089/128000000:ℚ) (45423/1000000:ℚ) (60941/1000000:ℚ) (7141/500000:ℚ) (45861/100000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1309/64000:ℚ) (33/1600:ℚ) (264089/128000000:ℚ) (132653/64000000:ℚ) (45527/1000000:ℚ) (61081/1000000:ℚ) (2871/200000:ℚ) (460483/1000000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (1309/64000:ℚ) (33/1600:ℚ) (132653/64000000:ℚ) (13387/6400000:ℚ) (5717/125000:ℚ) (61361/1000000:ℚ) (14501/1000000:ℚ) (58033/125000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_73(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(13387/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1309/64000:ℚ) with h0|h0
 · exact pay P (649/32000:ℚ) (1309/64000:ℚ) (32859/16000000:ℚ) (13387/6400000:ℚ) (5717/125000:ℚ) (61361/1000000:ℚ) (14463/1000000:ℚ) (57809/125000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_74 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_72(P:Region r m d e T)(_ar:(649/32000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (13387/6400000:ℚ) with h0|h0
 · exact section46_73 P _ar _rb _lm h0
 · exact pay P (649/32000:ℚ) (33/1600:ℚ) (13387/6400000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (2959/200000:ℚ) (235929/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_71(P:Region r m d e T)(_ar:(319/16000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (649/32000:ℚ) with h0|h0
 · exact pay P (319/16000:ℚ) (649/32000:ℚ) (32859/16000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (14717/1000000:ℚ) (468193/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_72 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_75(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(3651/2000000:ℚ)≤ m)(_mh:m≤(15821/8000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (341/16000:ℚ) with h0|h0
 · rcases le_total r (671/32000:ℚ) with h1|h1
   · exact pay P (33/1600:ℚ) (671/32000:ℚ) (3651/2000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (137/10000:ℚ) (222597/500000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (671/32000:ℚ) (341/16000:ℚ) (3651/2000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (3443/250000:ℚ) (112151/250000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (341/16000:ℚ) (11/500:ℚ) (3651/2000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (13919/1000000:ℚ) (455599/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_76(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(341/16000:ℚ))(_lm:(15821/8000000:ℚ)≤ m)(_mh:m≤(32859/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (671/32000:ℚ) with h0|h0
 · rcases le_total r (1331/64000:ℚ) with h1|h1
   · exact pay P (33/1600:ℚ) (1331/64000:ℚ) (15821/8000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (14247/1000000:ℚ) (458493/1000000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (1331/64000:ℚ) (671/32000:ℚ) (15821/8000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (3571/250000:ℚ) (230133/500000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (671/32000:ℚ) (341/16000:ℚ) (15821/8000000:ℚ) (32859/16000000:ℚ) (22659/500000:ℚ) (38/625:ℚ) (359/25000:ℚ) (463863/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_79(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(2651/128000:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(13387/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (132653/64000000:ℚ) with h0|h0
 · exact pay P (33/1600:ℚ) (2651/128000:ℚ) (32859/16000000:ℚ) (132653/64000000:ℚ) (45527/1000000:ℚ) (61081/1000000:ℚ) (7187/500000:ℚ) (230687/500000:ℚ) true _ar _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · rcases le_total m (266523/128000000:ℚ) with h1|h1
   · exact pay P (33/1600:ℚ) (2651/128000:ℚ) (132653/64000000:ℚ) (266523/128000000:ℚ) (713/15625:ℚ) (61221/1000000:ℚ) (903/62500:ℚ) (231639/500000:ℚ) false _ar _rb h0 h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (33/1600:ℚ) (2651/128000:ℚ) (266523/128000000:ℚ) (13387/6400000:ℚ) (5717/125000:ℚ) (61361/1000000:ℚ) (14521/1000000:ℚ) (46517/100000:ℚ) false _ar _rb h1 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_78(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(1331/64000:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(13387/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2651/128000:ℚ) with h0|h0
 · exact section46_79 P _ar h0 _lm _mh
 · exact pay P (2651/128000:ℚ) (1331/64000:ℚ) (32859/16000000:ℚ) (13387/6400000:ℚ) (5717/125000:ℚ) (61361/1000000:ℚ) (727/50000:ℚ) (18643/40000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_77(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(671/32000:ℚ))(_lm:(32859/16000000:ℚ)≤ m)(_mh:m≤(13387/6400000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1331/64000:ℚ) with h0|h0
 · exact section46_78 P _ar h0 _lm _mh
 · exact pay P (1331/64000:ℚ) (671/32000:ℚ) (32859/16000000:ℚ) (13387/6400000:ℚ) (5717/125000:ℚ) (61361/1000000:ℚ) (14579/1000000:ℚ) (4679/10000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_81(P:Region r m d e T)(_ar:(1331/64000:ℚ)≤ r)(_rb:r≤(671/32000:ℚ))(_lm:(13387/6400000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (2673/128000:ℚ) with h0|h0
 · rcases le_total m (135087/64000000:ℚ) with h1|h1
   · exact pay P (1331/64000:ℚ) (2673/128000:ℚ) (13387/6400000:ℚ) (135087/64000000:ℚ) (45943/1000000:ℚ) (61639/1000000:ℚ) (14707/1000000:ℚ) (470803/1000000:ℚ) true _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (1331/64000:ℚ) (2673/128000:ℚ) (135087/64000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (2971/200000:ℚ) (474651/1000000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (2673/128000:ℚ) (671/32000:ℚ) (13387/6400000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (7437/500000:ℚ) (95117/200000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_80(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(671/32000:ℚ))(_lm:(13387/6400000:ℚ)≤ m)(_mh:m≤(8519/4000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1331/64000:ℚ) with h0|h0
 · rcases le_total m (135087/64000000:ℚ) with h1|h1
   · exact pay P (33/1600:ℚ) (1331/64000:ℚ) (13387/6400000:ℚ) (135087/64000000:ℚ) (45943/1000000:ℚ) (61639/1000000:ℚ) (14687/1000000:ℚ) (469879/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (33/1600:ℚ) (1331/64000:ℚ) (135087/64000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (2967/200000:ℚ) (118429/250000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact section46_81 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_82(P:Region r m d e T)(_ar:(77/4000:ℚ)≤ r)(_rb:r≤(33/1600:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (3651/1600000:ℚ) with h0|h0
 · rcases le_total m (35293/16000000:ℚ) with h1|h1
   · exact pay P (77/4000:ℚ) (33/1600:ℚ) (8519/4000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (15387/1000000:ℚ) (48723/100000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (77/4000:ℚ) (33/1600:ℚ) (35293/16000000:ℚ) (3651/1600000:ℚ) (47769/1000000:ℚ) (64089/1000000:ℚ) (999/62500:ℚ) (7857/15625:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (77/4000:ℚ) (33/1600:ℚ) (3651/1600000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (3439/200000:ℚ) (133747/250000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_83(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(671/32000:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(35293/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (69369/32000000:ℚ) with h0|h0
 · rcases le_total m (137521/64000000:ℚ) with h1|h1
   · exact pay P (33/1600:ℚ) (671/32000:ℚ) (8519/4000000:ℚ) (137521/64000000:ℚ) (9271/200000:ℚ) (3887/62500:ℚ) (15023/1000000:ℚ) (479447/1000000:ℚ) false _ar _rb _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (33/1600:ℚ) (671/32000:ℚ) (137521/64000000:ℚ) (69369/32000000:ℚ) (291/6250:ℚ) (62467/1000000:ℚ) (3793/250000:ℚ) (483337/1000000:ℚ) false _ar _rb h1 h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (33/1600:ℚ) (671/32000:ℚ) (69369/32000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (1547/100000:ℚ) (122789/250000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_86(P:Region r m d e T)(_ar:(671/32000:ℚ)≤ r)(_rb:r≤(1353/64000:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(69369/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (137521/64000000:ℚ) with h0|h0
 · rcases le_total r (539/25600:ℚ) with h1|h1
   · exact pay P (671/32000:ℚ) (539/25600:ℚ) (8519/4000000:ℚ) (137521/64000000:ℚ) (9271/200000:ℚ) (3887/62500:ℚ) (15043/1000000:ℚ) (1201/2500:ℚ) true _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (539/25600:ℚ) (1353/64000:ℚ) (8519/4000000:ℚ) (137521/64000000:ℚ) (9271/200000:ℚ) (3887/62500:ℚ) (15063/1000000:ℚ) (481357/1000000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (671/32000:ℚ) (1353/64000:ℚ) (137521/64000000:ℚ) (69369/32000000:ℚ) (291/6250:ℚ) (62467/1000000:ℚ) (3803/250000:ℚ) (48527/100000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_85(P:Region r m d e T)(_ar:(671/32000:ℚ)≤ r)(_rb:r≤(341/16000:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(69369/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1353/64000:ℚ) with h0|h0
 · exact section46_86 P _ar h0 _lm _mh
 · exact pay P (1353/64000:ℚ) (341/16000:ℚ) (8519/4000000:ℚ) (69369/32000000:ℚ) (291/6250:ℚ) (62467/1000000:ℚ) (15253/1000000:ℚ) (487223/1000000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_88(P:Region r m d e T)(_ar:(1353/64000:ℚ)≤ r)(_rb:r≤(341/16000:ℚ))(_lm:(69369/32000000:ℚ)≤ m)(_mh:m≤(35293/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (27991/12800000:ℚ) with h0|h0
 · rcases le_total r (2717/128000:ℚ) with h1|h1
   · exact pay P (1353/64000:ℚ) (2717/128000:ℚ) (69369/32000000:ℚ) (27991/12800000:ℚ) (11691/250000:ℚ) (3137/50000:ℚ) (15383/1000000:ℚ) (49019/100000:ℚ) false _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (2717/128000:ℚ) (341/16000:ℚ) (69369/32000000:ℚ) (27991/12800000:ℚ) (11691/250000:ℚ) (3137/50000:ℚ) (3851/250000:ℚ) (491183/1000000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (1353/64000:ℚ) (341/16000:ℚ) (27991/12800000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (7777/500000:ℚ) (495151/1000000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_87(P:Region r m d e T)(_ar:(671/32000:ℚ)≤ r)(_rb:r≤(341/16000:ℚ))(_lm:(69369/32000000:ℚ)≤ m)(_mh:m≤(35293/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (1353/64000:ℚ) with h0|h0
 · exact pay P (671/32000:ℚ) (1353/64000:ℚ) (69369/32000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (1939/125000:ℚ) (98629/200000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_88 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_84(P:Region r m d e T)(_ar:(671/32000:ℚ)≤ r)(_rb:r≤(341/16000:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(35293/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (69369/32000000:ℚ) with h0|h0
 · exact section46_85 P _ar _rb _lm h0
 · exact section46_87 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_90(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(35293/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (693/32000:ℚ) with h0|h0
 · rcases le_total r (11/512:ℚ) with h1|h1
   · exact pay P (341/16000:ℚ) (11/512:ℚ) (8519/4000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (15597/1000000:ℚ) (248589/500000:ℚ) true _ar h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (11/512:ℚ) (693/32000:ℚ) (8519/4000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (15639/1000000:ℚ) (499217/1000000:ℚ) true h1 h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (693/32000:ℚ) (11/500:ℚ) (8519/4000000:ℚ) (35293/16000000:ℚ) (46967/1000000:ℚ) (15753/250000:ℚ) (629/40000:ℚ) (100671/200000:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_93(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(693/32000:ℚ))(_lm:(35293/16000000:ℚ)≤ m)(_mh:m≤(71803/32000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (11/512:ℚ) with h0|h0
 · rcases le_total m (142389/64000000:ℚ) with h1|h1
   · exact pay P (341/16000:ℚ) (11/512:ℚ) (35293/16000000:ℚ) (142389/64000000:ℚ) (47169/1000000:ℚ) (63283/1000000:ℚ) (3937/250000:ℚ) (501189/1000000:ℚ) false _ar h0 _lm h1 (by decide +kernel) (by decide +kernel)
   · exact pay P (341/16000:ℚ) (11/512:ℚ) (142389/64000000:ℚ) (71803/32000000:ℚ) (4737/100000:ℚ) (63553/1000000:ℚ) (159/10000:ℚ) (25261/50000:ℚ) false _ar h0 h1 _mh (by decide +kernel) (by decide +kernel)
 · exact pay P (11/512:ℚ) (693/32000:ℚ) (35293/16000000:ℚ) (71803/32000000:ℚ) (4737/100000:ℚ) (63553/1000000:ℚ) (15943/1000000:ℚ) (31707/62500:ℚ) true h0 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_92(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(693/32000:ℚ))(_lm:(35293/16000000:ℚ)≤ m)(_mh:m≤(3651/1600000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (71803/32000000:ℚ) with h0|h0
 · exact section46_93 P _ar _rb _lm h0
 · exact pay P (341/16000:ℚ) (693/32000:ℚ) (71803/32000000:ℚ) (3651/1600000:ℚ) (47769/1000000:ℚ) (64089/1000000:ℚ) (16249/1000000:ℚ) (257739/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_91(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(35293/16000000:ℚ)≤ m)(_mh:m≤(3651/1600000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (693/32000:ℚ) with h0|h0
 · exact section46_92 P _ar h0 _lm _mh
 · rcases le_total r (1397/64000:ℚ) with h1|h1
   · exact pay P (693/32000:ℚ) (1397/64000:ℚ) (35293/16000000:ℚ) (3651/1600000:ℚ) (47769/1000000:ℚ) (64089/1000000:ℚ) (8147/500000:ℚ) (517649/1000000:ℚ) true h0 h1 _lm _mh (by decide +kernel) (by decide +kernel)
   · exact pay P (1397/64000:ℚ) (11/500:ℚ) (35293/16000000:ℚ) (3651/1600000:ℚ) (47769/1000000:ℚ) (64089/1000000:ℚ) (16339/1000000:ℚ) (519839/1000000:ℚ) true h1 _rb _lm _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_89(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(8519/4000000:ℚ)≤ m)(_mh:m≤(3651/1600000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (35293/16000000:ℚ) with h0|h0
 · exact section46_90 P _ar _rb _lm h0
 · exact section46_91 P _ar _rb h0 _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_97(P:Region r m d e T)(_ar:(693/32000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(3651/1600000:ℚ)≤ m)(_mh:m≤(37727/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (74237/32000000:ℚ) with h0|h0
 · rcases le_total r (1397/64000:ℚ) with h1|h1
   · exact pay P (693/32000:ℚ) (1397/64000:ℚ) (3651/1600000:ℚ) (74237/32000000:ℚ) (24083/500000:ℚ) (64621/1000000:ℚ) (8301/500000:ℚ) (525969/1000000:ℚ) false _ar h1 _lm h0 (by decide +kernel) (by decide +kernel)
   · exact pay P (1397/64000:ℚ) (11/500:ℚ) (3651/1600000:ℚ) (74237/32000000:ℚ) (24083/500000:ℚ) (64621/1000000:ℚ) (2081/125000:ℚ) (264109/500000:ℚ) true h1 _rb _lm h0 (by decide +kernel) (by decide +kernel)
 · exact pay P (693/32000:ℚ) (11/500:ℚ) (74237/32000000:ℚ) (37727/16000000:ℚ) (48559/1000000:ℚ) (65149/1000000:ℚ) (16959/1000000:ℚ) (536671/1000000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_96(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(3651/1600000:ℚ)≤ m)(_mh:m≤(37727/16000000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (693/32000:ℚ) with h0|h0
 · exact pay P (341/16000:ℚ) (693/32000:ℚ) (3651/1600000:ℚ) (37727/16000000:ℚ) (48559/1000000:ℚ) (65149/1000000:ℚ) (527/31250:ℚ) (532069/1000000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_97 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_95(P:Region r m d e T)(_ar:(341/16000:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(3651/1600000:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total m (37727/16000000:ℚ) with h0|h0
 · exact section46_96 P _ar _rb _lm h0
 · exact pay P (341/16000:ℚ) (11/500:ℚ) (37727/16000000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (3517/200000:ℚ) (276923/500000:ℚ) false _ar _rb h0 _mh (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section46_94(P:Region r m d e T)(_ar:(33/1600:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(3651/1600000:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (341/16000:ℚ) with h0|h0
 · exact pay P (33/1600:ℚ) (341/16000:ℚ) (3651/1600000:ℚ) (1217/500000:ℚ) (6167/125000:ℚ) (66191/1000000:ℚ) (4347/250000:ℚ) (272121/500000:ℚ) false _ar h0 _lm _mh (by decide +kernel) (by decide +kernel)
 · exact section46_95 P h0 _rb _lm _mh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem table(P:Region r m d e T)(_ar:(0:ℚ)≤ r)(_rb:r≤(11/500:ℚ))(_lm:(0:ℚ)≤ m)(_mh:m≤(1217/500000:ℚ)):2*T+e≤1/1000:=by
 rcases le_total r (11/1000:ℚ) with h0|h0
 · exact section46_1 P _ar h0 _lm _mh
 · rcases le_total m (1217/1000000:ℚ) with h1|h1
   · rcases le_total r (33/2000:ℚ) with h2|h2
     · exact section46_2 P h0 h2 _lm h1
     · exact section46_5 P h2 _rb _lm h1
   · rcases le_total r (33/2000:ℚ) with h2|h2
     · exact section46_7 P h0 h2 h1 _mh
     · rcases le_total m (3651/2000000:ℚ) with h3|h3
       · rcases le_total r (77/4000:ℚ) with h4|h4
         · rcases le_total m (1217/800000:ℚ) with h5|h5
           · exact section46_10 P h2 h4 h1 h5
           · rcases le_total r (143/8000:ℚ) with h6|h6
             · exact section46_14 P h2 h6 h5 h3
             · rcases le_total m (13387/8000000:ℚ) with h7|h7
               · rcases le_total r (297/16000:ℚ) with h8|h8
                 · exact section46_15 P h6 h8 h5 h7
                 · rcases le_total r (121/6400:ℚ) with h9|h9
                   · exact pay P (297/16000:ℚ) (121/6400:ℚ) (1217/800000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (5537/500000:ℚ) (185593/500000:ℚ) true h8 h9 h5 h7 (by decide +kernel) (by decide +kernel)
                   · exact pay P (121/6400:ℚ) (77/4000:ℚ) (1217/800000:ℚ) (13387/8000000:ℚ) (40907/1000000:ℚ) (54883/1000000:ℚ) (11129/1000000:ℚ) (373703/1000000:ℚ) true h9 h4 h5 h7 (by decide +kernel) (by decide +kernel)
               · rcases le_total r (297/16000:ℚ) with h8|h8
                 · exact section46_19 P h6 h8 h7 h3
                 · rcases le_total m (27991/16000000:ℚ) with h9|h9
                   · exact section46_20 P h8 h4 h7 h9
                   · rcases le_total r (121/6400:ℚ) with h10|h10
                     · rcases le_total m (57199/32000000:ℚ) with h11|h11
                       · exact pay P (297/16000:ℚ) (121/6400:ℚ) (27991/16000000:ℚ) (57199/32000000:ℚ) (42279/1000000:ℚ) (56723/1000000:ℚ) (5947/500000:ℚ) (19571/50000:ℚ) false h8 h10 h9 h11 (by decide +kernel) (by decide +kernel)
                       · exact pay P (297/16000:ℚ) (121/6400:ℚ) (57199/32000000:ℚ) (3651/2000000:ℚ) (21363/500000:ℚ) (57323/1000000:ℚ) (12169/1000000:ℚ) (19911/50000:ℚ) false h8 h10 h11 h3 (by decide +kernel) (by decide +kernel)
                     · exact section46_23 P h10 h4 h9 h3
         · exact section46_28 P h4 _rb h1 h3
       · rcases le_total r (77/4000:ℚ) with h4|h4
         · exact section46_35 P h2 h4 h3 _mh
         · rcases le_total m (8519/4000000:ℚ) with h5|h5
           · rcases le_total r (33/1600:ℚ) with h6|h6
             · rcases le_total m (15821/8000000:ℚ) with h7|h7
               · rcases le_total r (319/16000:ℚ) with h8|h8
                 · rcases le_total m (1217/640000:ℚ) with h9|h9
                   · rcases le_total r (627/32000:ℚ) with h10|h10
                     · rcases le_total m (59633/32000000:ℚ) with h11|h11
                       · exact section46_40 P h4 h10 h3 h11
                       · exact section46_44 P h4 h10 h11 h9
                     · exact section46_46 P h10 h8 h3 h9
                   · rcases le_total r (627/32000:ℚ) with h10|h10
                     · rcases le_total m (62067/32000000:ℚ) with h11|h11
                       · exact pay P (77/4000:ℚ) (627/32000:ℚ) (1217/640000:ℚ) (62067/32000000:ℚ) (44041/1000000:ℚ) (59087/1000000:ℚ) (2627/200000:ℚ) (424957/1000000:ℚ) false h4 h10 h9 h11 (by decide +kernel) (by decide +kernel)
                       · exact pay P (77/4000:ℚ) (627/32000:ℚ) (62067/32000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (6709/500000:ℚ) (432079/1000000:ℚ) false h4 h10 h11 h7 (by decide +kernel) (by decide +kernel)
                     · rcases le_total m (62067/32000000:ℚ) with h11|h11
                       · exact section46_50 P h10 h8 h9 h11
                       · rcases le_total m (125351/64000000:ℚ) with h12|h12
                         · exact pay P (627/32000:ℚ) (319/16000:ℚ) (62067/32000000:ℚ) (125351/64000000:ℚ) (44257/1000000:ℚ) (3711/62500:ℚ) (417/31250:ℚ) (17267/40000:ℚ) false h10 h8 h11 h12 (by decide +kernel) (by decide +kernel)
                         · exact pay P (627/32000:ℚ) (319/16000:ℚ) (125351/64000000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (13487/1000000:ℚ) (217639/500000:ℚ) false h10 h8 h12 h7 (by decide +kernel) (by decide +kernel)
                 · rcases le_total m (1217/640000:ℚ) with h9|h9
                   · exact section46_54 P h8 h6 h3 h9
                   · rcases le_total r (649/32000:ℚ) with h10|h10
                     · rcases le_total m (62067/32000000:ℚ) with h11|h11
                       · exact section46_55 P h8 h10 h9 h11
                       · exact section46_56 P h8 h10 h11 h7
                     · rcases le_total r (1309/64000:ℚ) with h11|h11
                       · exact pay P (649/32000:ℚ) (1309/64000:ℚ) (1217/640000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (1699/125000:ℚ) (440173/1000000:ℚ) true h10 h11 h9 h7 (by decide +kernel) (by decide +kernel)
                       · exact pay P (1309/64000:ℚ) (33/1600:ℚ) (1217/640000:ℚ) (15821/8000000:ℚ) (44471/1000000:ℚ) (3729/62500:ℚ) (3407/250000:ℚ) (220917/500000:ℚ) true h11 h6 h9 h7 (by decide +kernel) (by decide +kernel)
               · rcases le_total r (319/16000:ℚ) with h8|h8
                 · exact section46_60 P h4 h8 h7 h5
                 · rcases le_total m (32859/16000000:ℚ) with h9|h9
                   · rcases le_total r (649/32000:ℚ) with h10|h10
                     · exact section46_61 P h8 h10 h7 h9
                     · rcases le_total m (64501/32000000:ℚ) with h11|h11
                       · exact section46_65 P h10 h6 h7 h11
                       · exact section46_67 P h10 h6 h11 h9
                   · exact section46_71 P h8 h6 h9 h5
             · rcases le_total m (15821/8000000:ℚ) with h7|h7
               · exact section46_75 P h6 _rb h3 h7
               · rcases le_total r (341/16000:ℚ) with h8|h8
                 · rcases le_total m (32859/16000000:ℚ) with h9|h9
                   · exact section46_76 P h6 h8 h7 h9
                   · rcases le_total r (671/32000:ℚ) with h10|h10
                     · rcases le_total m (13387/6400000:ℚ) with h11|h11
                       · exact section46_77 P h6 h10 h9 h11
                       · exact section46_80 P h6 h10 h11 h5
                     · rcases le_total r (1353/64000:ℚ) with h11|h11
                       · exact pay P (671/32000:ℚ) (1353/64000:ℚ) (32859/16000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (7457/500000:ℚ) (477473/1000000:ℚ) true h10 h11 h9 h5 (by decide +kernel) (by decide +kernel)
                       · exact pay P (1353/64000:ℚ) (341/16000:ℚ) (32859/16000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (7477/500000:ℚ) (29961/62500:ℚ) true h11 h8 h9 h5 (by decide +kernel) (by decide +kernel)
                 · rcases le_total r (693/32000:ℚ) with h9|h9
                   · exact pay P (341/16000:ℚ) (693/32000:ℚ) (15821/8000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (3759/250000:ℚ) (483239/1000000:ℚ) true h8 h9 h7 h5 (by decide +kernel) (by decide +kernel)
                   · exact pay P (693/32000:ℚ) (11/500:ℚ) (15821/8000000:ℚ) (8519/4000000:ℚ) (923/20000:ℚ) (15479/250000:ℚ) (7559/500000:ℚ) (121791/250000:ℚ) true h9 _rb h7 h5 (by decide +kernel) (by decide +kernel)
           · rcases le_total r (33/1600:ℚ) with h6|h6
             · exact section46_82 P h4 h6 h5 _mh
             · rcases le_total m (3651/1600000:ℚ) with h7|h7
               · rcases le_total r (341/16000:ℚ) with h8|h8
                 · rcases le_total m (35293/16000000:ℚ) with h9|h9
                   · rcases le_total r (671/32000:ℚ) with h10|h10
                     · exact section46_83 P h6 h10 h5 h9
                     · exact section46_84 P h10 h8 h5 h9
                   · rcases le_total m (71803/32000000:ℚ) with h10|h10
                     · exact pay P (33/1600:ℚ) (341/16000:ℚ) (35293/16000000:ℚ) (71803/32000000:ℚ) (4737/100000:ℚ) (63553/1000000:ℚ) (991/62500:ℚ) (503139/1000000:ℚ) false h6 h8 h9 h10 (by decide +kernel) (by decide +kernel)
                     · exact pay P (33/1600:ℚ) (341/16000:ℚ) (71803/32000000:ℚ) (3651/1600000:ℚ) (47769/1000000:ℚ) (64089/1000000:ℚ) (16159/1000000:ℚ) (511189/1000000:ℚ) false h6 h8 h10 h7 (by decide +kernel) (by decide +kernel)
                 · exact section46_89 P h8 _rb h5 h7
               · exact section46_94 P h6 _rb h7 _mh
theorem boxes(P:Region r m d e T):2*T+e≤1/1000:=by
 apply table P P.rn P.rc P.mn
 have h:=smallM P
 norm_num [eps] at h
 exact h
end
end HighCap46

/- # Exact finite 3961/10000 high-density theorem via an maximum-degree-sum pentagon and a contact dichotomy. -/
namespace HighCap46
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCore44
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem weighted46 (G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:3961/10000≤ ed G w w):∃C:V→ I,ed (badGraph G C) w w≤1/1000:=by
 obtain ⟨f,small,budget⟩:=pressure46 G tri wn mw alpha dc p
 obtain ⟨_,coupled,energy,mn,dn,en,rn⟩:=frame G tri wn mw alpha dc p f
 obtain ⟨C,T,cost,_tn,pay⟩:=rows46 HighSharp45.betaSquare G tri wn mw alpha dc p f
 exact ⟨C,cost.trans (boxes ⟨rn,mn,dn,en,small,energy,coupled,budget,pay⟩)⟩
theorem actual46 (G:SimpleGraph V)(tri:G.CliqueFree 3)(dense:3961*(Fintype.card V)^2≤20000*G.edgeSet.ncard):Good G:=by
 classical
 by_contra no
 let n:ℚ:=Fintype.card V
 by_cases empty:Fintype.card V=0
 · exact no (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[empty]))
 have np:0< n:=by change 0<(Fintype.card V:ℚ);exact_mod_cast Nat.pos_of_ne_zero empty
 let w:V→ℚ:=fun _=>n⁻¹
 have wn:∀x,0≤ w x:=fun _=>inv_nonneg.mpr np.le
 have mw:total w=1:=by unfold total w;simp only[sum_const,card_univ,nsmul_eq_mul];change n*n⁻¹=1;exact mul_inv_cancel₀ np.ne'
 have p:3961/10000≤ ed G w w:=by
   rw[show ed G w w=n⁻¹^2*(2*(G.edgeSet.ncard:ℚ)) from uniformEdges G _]
   have q:3961*n^2≤20000*(G.edgeSet.ncard:ℚ):=by dsimp only[n];exact_mod_cast dense
   field_simp [np.ne'];nlinarith only[q]
 have alpha:=alphaFromSeed G tri no n rfl np
 have dc(x:V):deg G w x≤2/5:=alpha (G.Adj x) (fun y xy z xz yz=>noTri G tri xy yz xz)
 obtain ⟨K,b⟩:=weighted46 G tri wn mw alpha dc p
 apply no
 apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000 G tri K
 let B:=badGraph G K
 have rows(x:V):(((univ:Finset V).filter fun y=>G.Adj x y ∧ (((K x).val+1)%5==(K y).val || ((K y).val+1)%5==(K x).val)=false).card)=B.degree x:=by
   rw[←card_neighborFinset_eq_degree];congr 1;ext y
   simp only[mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
   have cz:∀i j:I,((i.val+1)%5==j.val || (j.val+1)%5==i.val)=cyc i j:=by decide +kernel
   change (_ ∧ _=false)↔(_ ∧ cyc (K x) (K y)=false)
   rw[cz]
 simp_rw[rows]
 have bq: (n⁻¹)^2*(∑x:V,(B.degree x:ℚ))≤1/1000:=by rwa[←uniformRows B n⁻¹]
 have hh:1000*(∑x:V,(B.degree x:ℚ))≤ n^2:=by field_simp [np.ne']at bq;linarith
 dsimp only[n]at hh
 exact_mod_cast hh
end
end HighCap46

open Finset SimpleGraph
/-- Lower-density portion of the inherited residual. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    20000 * G.edgeSet.ncard < 3961 * (Fintype.card V)^2 →
    10 * G.edgeSet.ncard ≤ (Fintype.card V)^2 →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- Upper portion below the newly eliminated density band. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    20000 * G.edgeSet.ncard < 3961 * (Fintype.card V)^2 →
    (Fintype.card V)^2 < 10 * G.edgeSet.ncard →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  intro small middle V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  by_cases high : 3961*(Fintype.card V)^2 ≤20000*G.edgeSet.ncard
  · obtain ⟨S,sz,se⟩:=HighCap46.actual46 G tri high
    refine ⟨(S:Set V),?_,se⟩
    rw[Set.ncard_coe_finset,sz];omega
  · have den:=lt_of_not_ge high
    by_cases sm:10*G.edgeSet.ncard≤(Fintype.card V)^2
    · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den sm
    · exact middle V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den (lt_of_not_ge sm)

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5
