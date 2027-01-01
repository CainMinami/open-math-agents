import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1_H2_R1

-- Step OeisA234809.conjecture.R1.H2.R2.H3.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction OeisA234809.conjecture.R1.H2.R2.H3.R1.H4.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 16400 < n → n ≤ 17400 → Odd n → ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

namespace OMA.A234809Interval

-- n = 16401 + 2i の証人を下位から1バイトずつ並べる。
private def packed : ℕ := 0x608020602023602061e0212300e141208061e0208060e02120806120208061402060e020608021e0212c60e12120806720206060202a8621e362c4a3014125a0e1ea808061e0212300e14120806360208062c02301412120e0e1e080606020212020e1208060602020614025a0e1412080630020806c8028a14121e0e801e080612020e128c08061402060e02120806120208064a02061402720e3036080630021e301412300e121e08061e0206120206120208060802060202060e025a08067202121e0e12720806120206300206060202300e2c1e08061e021412800e124a08061402060e020608021e0206360212120e0e1e0806060202121408060e02060802360208062c0230802c3614121e0e2c1e080612020e120806060202064402ae4a08064402304414122c0e8a4408062c02722c1412140e720e080608025a02123608063002063602303008061e021e36441412140e360e080608021e020606020212800e36e608061402360e080608021e0206060202120e0e5a08060602028a44080614025a0e0806080236021e30e61e3014128a0e121e08061e0206120206120208068c02064a0212440e301408060e023008061e02441e441412620e128c08061402060e020608021e021e301412120e0e1e080606020212020e124a08061402060e02060802a8020636021e302c2c3614

private def witness (i : ℕ) : ℕ := (packed >>> (8 * i)) % 256

-- 132²未満の合成数なら、132!と1より大きい公約数をもつ。
private theorem prime_of_check {x : ℕ} (lo : 2 ≤ x) (hi : x < 132 * 132)
    (g : Nat.gcd x (Nat.factorial 132) = 1) : x.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm hu hd
  have hlt : x.sqrt < 132 := Nat.sqrt_lt.mpr hi
  have hf : m ∣ Nat.factorial 132 := Nat.dvd_factorial (by omega) (by omega)
  have hr := Nat.dvd_gcd hd hf
  rw [g] at hr
  have := Nat.eq_one_of_dvd_one hr
  omega

private def checkRow (n d : ℕ) : Bool :=
  decide (2 * d < n ∧ 2 ≤ n - d ∧ n - d < 132 * 132 ∧
    Nat.gcd (n - d) (Nat.factorial 132) = 1 ∧ (2 * d + 1).Prime ∧
    (d = 2 ∨ d = 8 ∨ d = 128 ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem allRows : ∀ a : Fin 10, ∀ b : Fin 50,
    checkRow (16401 + 2 * (50 * a.val + b.val)) (witness (50 * a.val + b.val)) = true := by
  decide +kernel

end OMA.A234809Interval

open OMA.A234809Interval

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi hn
  obtain ⟨r, hr⟩ := hn
  let a : Fin 10 := ⟨(r - 8200) / 50, by omega⟩
  let b : Fin 50 := ⟨(r - 8200) % 50, by omega⟩
  have e : 16401 + 2 * (50 * a.val + b.val) = n := by
    dsimp [a, b]
    omega
  have h := allRows a b
  rw [e] at h
  simp only [checkRow, decide_eq_true_eq] at h
  obtain ⟨hl, hp, hq, hg, ht, hd⟩ := h
  refine ⟨_, hl, prime_of_check hp hq hg, ht, ?_⟩
  rcases hd with hd | hd | hd | hd
  · exact Or.inl ⟨1, hd⟩
  · exact Or.inl ⟨3, hd⟩
  · exact Or.inl ⟨7, hd⟩
  · exact Or.inr hd
