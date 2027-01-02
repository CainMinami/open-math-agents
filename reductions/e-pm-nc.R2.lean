import OMAStatements.S_e_pm_nc
import Mathlib

-- Reduction e-pm-nc.R2 of Is perfect matching in deterministic NC?
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_e_pm_nc_R2

open OMA.S_e_pm_nc
open scoped BigOperators Classical

/-- Summing the masses out of a set and into its neighborhood gives Hall's
inequality. A gap of one vertex costs more than the total allowed excess. -/
private lemma mass_hall {n : ℕ} (G : SimpleGraph (Fin n)) (cut : Fin n → Bool)
    (W : Fin n → Fin n → ℕ) (D δ : ℕ) (hδ : n * δ < D)
    (hsym : ∀ i j, W i j = W j i)
    (hsup : ∀ i j, 0 < W i j → G.Adj i j ∧ cut i ≠ cut j)
    (hrow : ∀ i, D ≤ (∑ j, W i j) ∧ (∑ j, W i j) ≤ D + δ) :
    ∀ (side : Bool) (S : Finset (Fin n)), (∀ i ∈ S, cut i = side) →
      S.card ≤ (Finset.univ.filter fun j => cut j ≠ side ∧ ∃ i ∈ S, G.Adj i j).card := by
  classical
  intro side S hs
  let T := Finset.univ.filter fun j => cut j ≠ side ∧ ∃ i ∈ S, G.Adj i j
  change S.card ≤ T.card
  have hzero (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∉ T) : W i j = 0 := by
    by_contra h
    obtain ⟨hadj, hcut⟩ := hsup i j (Nat.pos_of_ne_zero h)
    apply hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ⟨i, hi, hadj⟩⟩
    intro he
    exact hcut ((hs i hi).trans he.symm)
  have hrestrict (i : Fin n) (hi : i ∈ S) :
      (∑ j, W i j) = ∑ j ∈ T, W i j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    exact fun j _ hj => hzero i hi j hj
  have hcol (j : Fin n) : (∑ i, W i j) ≤ D + δ := by
    calc
      _ = ∑ i, W j i := Finset.sum_congr rfl fun i _ => hsym i j
      _ ≤ _ := (hrow j).2
  have hmass : S.card * D ≤ T.card * (D + δ) := by
    calc
      _ = ∑ _i ∈ S, D := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ S, ∑ j ∈ T, W i j := Finset.sum_le_sum fun i hi =>
        ((hrow i).1).trans_eq (hrestrict i hi)
      _ = ∑ j ∈ T, ∑ i ∈ S, W i j := Finset.sum_comm
      _ ≤ ∑ j ∈ T, (D + δ) := Finset.sum_le_sum fun j _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => Nat.zero_le _)).trans (hcol j)
      _ = _ := by simp [Nat.mul_comm]
  have hcap : T.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ T)
  have hnoise : T.card * δ < D := (Nat.mul_le_mul_right δ hcap).trans_lt hδ
  by_contra! hbad
  have hlower : T.card * D + D ≤ S.card * D := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      Nat.mul_le_mul_right D (show T.card + 1 ≤ S.card by omega)
  rw [Nat.mul_add] at hmass
  omega

/-- A uniform circuit outputs a graph-dependent cut. On inputs admitting a
matching, the edges across the cut support an approximately balanced mass
table. Only the cut is required as a circuit output. -/
def H1 : Prop :=
  ∃ (D : ℕ → Circuit) (M : Machine) (B d k : ℕ)
    (cut : ∀ n, SimpleGraph (Fin n) → Fin n → Bool),
    (∀ n, ∃ t, let a := run M (List.replicate n true) t;
      a.halted = some true ∧ a.output = encodeCircuit (D n) ∧
      a.visited.card ≤ (B+1)*(Nat.log2 (n+2)+1) ∧ (D n).Valid (n*n) ∧
      (D n).gates.length ≤ (B+1)*(n+2)^d ∧
      circuitDepth (D n) ≤ (B+1)*(Nat.log2 (n+2)+1)^k ∧
      (D n).outs.length = n ∧ ∀ G,
        evalCircuit (D n) (adjBits G) = (List.finRange n).map (cut n G)) ∧
    ∀ n (G : SimpleGraph (Fin n)), (∃ H, IsPerfectMatching G H) →
      ∃ (W : Fin n → Fin n → ℕ) (L δ : ℕ), n*δ < L ∧
        (∀ i j, W i j = W j i) ∧
        (∀ i j, 0 < W i j → G.Adj i j ∧ cut n G i ≠ cut n G j) ∧
        ∀ i, L ≤ (∑ j, W i j) ∧ (∑ j, W i j) ≤ L + δ

/-- Compose any uniform cut generator with a bipartite circuit. A success
output is a matching across the cut. Rejection implies failure of a Hall
inequality on at least one side. -/
def H2 : Prop := by
  classical
  exact ∀ (D : ℕ → Circuit) (M : Machine) (B d k : ℕ)
    (cut : ∀ n, SimpleGraph (Fin n) → Fin n → Bool),
    (∀ n, ∃ t, let a := run M (List.replicate n true) t;
      a.halted = some true ∧ a.output = encodeCircuit (D n) ∧
      a.visited.card ≤ (B+1)*(Nat.log2 (n+2)+1) ∧ (D n).Valid (n*n) ∧
      (D n).gates.length ≤ (B+1)*(n+2)^d ∧
      circuitDepth (D n) ≤ (B+1)*(Nat.log2 (n+2)+1)^k ∧
      (D n).outs.length = n ∧ ∀ G,
        evalCircuit (D n) (adjBits G) = (List.finRange n).map (cut n G)) →
    ∃ (P : Machine) (b e l : ℕ), ∀ n, ∃ C t, let a := run P (List.replicate n true) t;
      a.halted = some true ∧ a.output = encodeCircuit C ∧
      a.visited.card ≤ (b+1)*(Nat.log2 (n+2)+1) ∧ C.Valid (n*n) ∧
      C.gates.length ≤ (b+1)*(n+2)^e ∧ circuitDepth C ≤ (b+1)*(Nat.log2 (n+2)+1)^l ∧
      C.outs.length = 1+n*n ∧ ∀ (G : SimpleGraph (Fin n)),
        (∃ H : SimpleGraph (Fin n),
          (∀ i j, H.Adj i j → G.Adj i j ∧ cut n G i ≠ cut n G j) ∧
          (∀ i, ∃! j, H.Adj i j) ∧ evalCircuit C (adjBits G) = true :: adjBits H) ∨
        ((evalCircuit C (adjBits G)).head? = some false ∧
          ¬ ∀ (side : Bool) (S : Finset (Fin n)), (∀ i ∈ S, cut n G i = side) →
            S.card ≤ (Finset.univ.filter fun j => cut n G j ≠ side ∧ ∃ i ∈ S, G.Adj i j).card)

theorem main : H1 → H2 → type_of% @OMA.S_e_pm_nc.main := by
  rintro ⟨D, M, B, d, k, cut, generated, masses⟩ h₂
  obtain ⟨P, b, e, l, hP⟩ := h₂ D M B d k cut generated
  refine ⟨P, b, e, l, fun n => ?_⟩
  obtain ⟨C, t, hhalt, hout, hspace, hvalid, hsize, hdepth, hcount, correct⟩ := hP n
  refine ⟨C, t, hhalt, hout, hspace, hvalid, hsize, hdepth, hcount, fun G => ?_⟩
  rcases correct G with ⟨H, hsub, hdeg, hev⟩ | ⟨hfalse, hfail⟩
  · exact Or.inl ⟨H, ⟨fun i j h => (hsub i j h).1, hdeg⟩, hev⟩
  · refine Or.inr ⟨hfalse, fun hmatch => ?_⟩
    obtain ⟨W, L, δ, hδ, hsym, hsup, hrow⟩ := masses n G hmatch
    exact hfail (mass_hall G (cut n G) W L δ hδ hsym hsup hrow)

end OMA.R_e_pm_nc_R2
