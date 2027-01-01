import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
Close 7 of 11 direct children of the 607 state via `W281Red.of_check`, reducing cleanly to its 4 largest child states (8191, 19423, 15493, 11743).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private W281Red.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
open W281Red (of_check)

private abbrev Covers := W281Red.Covers
private abbrev S := ℕ × ℕ × List ℕ × ℕ × ℕ

private theorem nilCov : ∀ z ∈ ([] : List S), Covers z := by simp

private theorem consCov {x : S} {xs : List S} (h : Covers x)
    (hs : ∀ z ∈ xs, Covers z) : ∀ z ∈ x :: xs, Covers z := by
  intro z hz
  rcases List.mem_cons.mp hz with e | e
  · exact e.symm ▸ h
  · exact hs z e

private theorem c0 : Covers (3257463368004567224955653062656,2033628617412161159548068361307,[193327,131071,8807,607,127,61],193327,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c1 : Covers (16849413266596495204810752,10519113302395222392878741,[131071,8807,607,281,127,61,43],131071,6) := by
  refine of_check (consCov c0 nilCov) ?_
  decide +kernel

private theorem c2 : Covers (128550821430942498816,80255077800544913771,[8807,607,281,127,61,43],8807,6) := by
  refine of_check (consCov c1 nilCov) ?_
  decide +kernel

private theorem c3 : Covers (1910748623773922923744264716288,1192875450834239823644051229683,[499711,19423,13487,367,127,43],499711,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c4 : Covers (3823699698574224600858624,2387130663191804510295053,[19423,13487,367,127,61,43],19423,6) := by
  refine of_check (consCov c3 nilCov) ?_
  decide +kernel

private theorem c5 : Covers (6148156352237962455416832,3838360590132484511199341,[31231,13487,607,367,127,43],31231,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c6 : Covers (196854391401061810176,122902263460423441811,[13487,607,367,127,61,43],13487,6) := by
  refine of_check (consCov c5 (consCov c4 nilCov)) ?_
  decide +kernel

private theorem c7 : Covers (584784276315150788049846140928,365081134637323876484267077013,[131071,19423,15737,367,281,127],131071,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c8 : Covers (229692646194388402176,143405718104595811061,[15737,607,367,281,127],15737,6) := by
  refine of_check (consCov c7 nilCov) ?_
  decide +kernel

private theorem c9 : Covers (306256861592517869568,191210661688297255099,[20983,607,367,281,127],20983,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c10 : Covers (455824166091189387264,284597063107621006243,[31231,607,367,281,127,43],31231,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c11 : Covers (481978011686585499648,300926925650890733219,[33023,607,367,281,127,61],33023,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c12 : Covers (653466675607291035648,408000522126013105969,[44773,607,281,127,43],44773,5) := by
  refine of_check nilCov ?_
  decide +kernel

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 119560437007525085184 74641687551295945123 [8191, 607, 367, 281, 127, 61, 43] 8191 5 → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 226131519896800985088 141182232356516674129 [15493, 607, 367, 281, 43] 15493 5 → False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 283489004935811432448 176994933135004412419 [19423, 367, 281, 127, 61, 43] 19423 5 → False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 171401095241256665088 107009807949562725379 [11743, 607, 281, 127, 61, 43] 11743 5 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  have h1' : Covers (119560437007525085184,74641687551295945123,[8191,607,367,281,127,61,43],8191,5) := h1
  have h2' : Covers (226131519896800985088,141182232356516674129,[15493,607,367,281,43],15493,5) := h2
  have h3' : Covers (283489004935811432448,176994933135004412419,[19423,367,281,127,61,43],19423,5) := h3
  have h4' : Covers (171401095241256665088,107009807949562725379,[11743,607,281,127,61,43],11743,5) := h4
  change Covers (14594779908145152,9112646508521053,[607,367,281,127,61,43],607,5)
  refine of_check (consCov h1' (consCov c2 (consCov h4' (consCov c6 (consCov h2' (consCov c8 (consCov h3' (consCov c9 (consCov c10 (consCov c11 (consCov c12 nilCov))))))))))) ?_
  decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
