-- corrects: mo-360988-c2
import Mathlib

/-!
# Integrality certification of A B^(-1) with counted-operation complexity and Double-plus-One

Source: https://mathoverflow.net/questions/360988

The previous edition `mo-360988-c2` formalized Dixon lifting, Hensel-Newton lifting, Cramer's
criterion, the unimodularity dichotomy for `B^(-1)`, and the nonnegative-digit trap, but omitted
complexity bounds, Pauderis-Storjohann Double-plus-One lifting, and refutation of `a_0 * b_m`.

This edition reuses the algebraic definitions (`overRat`, `balMod`, `MatModEq`, `dixonState`,
`dixonRem`, `dixonPartial`, `dixonDigit`, `posDixonState`, `henselInv`, `quadCert`) of
`mo-360988-c2` and adds:
1. A straight-line matrix machine (`MatInstr`, `execProg`) whose matrix-multiplication count
   (`progMatMuls`), scalar operation count (`progScalarOps`), and per-instruction intermediate
   entry/parameter bound (`TraceBounded`) are derived directly from the executed instruction list;
2. Explicit horizons `dixonHorizon`, `dpoSteps` and counted programs `dixonProg`, `quadCertProg`;
3. Generalized Double-plus-One lifting (`dpoRemB`, `dpoRemA`, ghost invariants `dpoGhostU`,
   `dpoGhostW`), both directly (`dpoProg`) for large `x` and bootstrapped (`dpoBootProg`) for any
   `3 <= x`, with `O(log(n (log n + log M_B) + log M_A))` matrix multiplications and `TraceBounded`
   entries of logarithmic bit-length independent of iteration depth;
4. Witness `A = B = 2 • 1` at `x = 3` that both balanced and nonnegative leading digits `a_0`
   yield infinitely many nonzero termwise products `a_0 * b_m`.
-/

namespace OMA.S_mo_360988_c3

abbrev MatZ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev RegBank (n : ℕ) := ℕ → MatZ n
abbrev bitLen (k : ℕ) : ℕ := Nat.log 2 k + 1

def balMod (x a : ℤ) : ℤ :=
  let r := a % x
  if 2 * r > x then r - x else r

def dixonHorizon (n M_A M_B : ℕ) : ℕ :=
  n * bitLen n + (n - 1) * bitLen M_B + bitLen M_A + 2

def dpoSteps (n M_A M_B : ℕ) : ℕ :=
  bitLen (dixonHorizon n M_A M_B + 1)

def baseLiftStepsAux (x : ℤ) (T : ℕ) : ℕ → ℕ → ℤ → ℕ
  | 0, r, _ => r
  | fuel + 1, r, m => if (T : ℤ) ≤ m then r else baseLiftStepsAux x T fuel (r + 1) (m * m)

/-- Least `r <= bitLen (bitLen T)` with `T <= x^(2^r)`. -/
def baseLiftSteps (x : ℤ) (T : ℕ) : ℕ :=
  baseLiftStepsAux x T (bitLen (bitLen T)) 0 x

section MatrixDefs
variable {n : ℕ}

abbrev overRat (A : MatZ n) : Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix A
abbrev IsIntegral (A B : MatZ n) : Prop := ∃ Y : MatZ n, overRat Y = overRat A * (overRat B)⁻¹
abbrev MatBound (M : ℕ) (A : MatZ n) : Prop := ∀ i j, |A i j| ≤ (M : ℤ)
def MatModEq (m : ℤ) (P Q : MatZ n) : Prop := ∀ i j, m ∣ (P i j - Q i j)

def dixonState (x : ℤ) (B B₀ A : MatZ n) : ℕ → MatZ n × MatZ n
  | 0 => (A, 0)
  | k + 1 =>
    let st := dixonState x B B₀ A k
    let C := (st.1 * B₀).map (balMod x)
    ((st.1 - C * B).map (fun z => z / x), st.2 + (x ^ k) • C)

def dixonRem (x : ℤ) (B B₀ A : MatZ n) (k : ℕ) : MatZ n := (dixonState x B B₀ A k).1
def dixonPartial (x : ℤ) (B B₀ A : MatZ n) (k : ℕ) : MatZ n := (dixonState x B B₀ A k).2
def dixonDigit (x : ℤ) (B B₀ A : MatZ n) (k : ℕ) : MatZ n :=
  (dixonRem x B B₀ A k * B₀).map (balMod x)

def posDixonState (x : ℤ) (B B₀ A : MatZ n) : ℕ → MatZ n × MatZ n
  | 0 => (A, 0)
  | k + 1 =>
    let st := posDixonState x B B₀ A k
    let C := (st.1 * B₀).map (fun z => z % x)
    ((st.1 - C * B).map (fun z => z / x), st.2 + (x ^ k) • C)

def henselInv (B : MatZ n) (x : ℤ) (B₀ : MatZ n) : ℕ → MatZ n
  | 0 => B₀.map (fun z => z % x)
  | d + 1 =>
    let Bd := henselInv B x B₀ d
    ((2 : ℤ) • Bd - Bd * B * Bd).map (fun z => z % (x ^ (2 ^ (d + 1))))

def quadCert (x : ℤ) (B B₀ A : MatZ n) (d : ℕ) : MatZ n :=
  (A * henselInv B x B₀ d).map (balMod (x ^ (2 ^ d)))

/-- Double-plus-One residuals `R_i`, `S_i` and ghost lifts `U_i`, `W_i` at exponent `2^i - 1`. -/
def dpoRemB (x : ℤ) (B B₀ : MatZ n) : ℕ → MatZ n
  | 0 => 1
  | i + 1 =>
    let R := dpoRemB x B B₀ i
    (R * R - ((R * R) * B₀).map (balMod x) * B).map (fun z => z / x)

def dpoRemA (x : ℤ) (B B₀ A : MatZ n) : ℕ → MatZ n
  | 0 => A
  | i + 1 =>
    let SR := dpoRemA x B B₀ A i * dpoRemB x B B₀ i
    (SR - (SR * B₀).map (balMod x) * B).map (fun z => z / x)

def dpoGhostU (x : ℤ) (B B₀ : MatZ n) : ℕ → MatZ n
  | 0 => 0
  | i + 1 =>
    let R := dpoRemB x B B₀ i
    let e := 2 ^ i - 1
    ((1 : MatZ n) + (x ^ e) • R) * dpoGhostU x B B₀ i +
      (x ^ (2 * e)) • ((R * R) * B₀).map (balMod x)

def dpoGhostW (x : ℤ) (B B₀ A : MatZ n) : ℕ → MatZ n
  | 0 => 0
  | i + 1 =>
    let R := dpoRemB x B B₀ i
    let S := dpoRemA x B B₀ A i
    let e := 2 ^ i - 1
    dpoGhostW x B B₀ A i + (x ^ e) • (S * dpoGhostU x B B₀ i) +
      (x ^ (2 * e)) • ((S * R) * B₀).map (balMod x)

end MatrixDefs

/-- Primitive instructions of a straight-line integer matrix machine. -/
inductive MatInstr where
  | mov (dst src : ℕ) | add (dst a b : ℕ) | sub (dst a b : ℕ)
  | smul (dst : ℕ) (c : ℤ) (a : ℕ) | mul (dst a b : ℕ)
  | mapBalMod (dst : ℕ) (m : ℤ) (a : ℕ)
  | mapEmod (dst : ℕ) (m : ℤ) (a : ℕ)
  | mapEdiv (dst : ℕ) (m : ℤ) (a : ℕ)

def instrDst : MatInstr → ℕ
  | .mov d _ | .add d _ _ | .sub d _ _ | .smul d _ _
  | .mul d _ _ | .mapBalMod d _ _ | .mapEmod d _ _ | .mapEdiv d _ _ => d

def instrParamAbs : MatInstr → ℤ
  | .smul _ c _ | .mapBalMod _ c _ | .mapEmod _ c _ | .mapEdiv _ c _ => |c|
  | _ => 0

def instrMatMuls : MatInstr → ℕ
  | .mul _ _ _ => 1 | _ => 0

def instrScalarOps (n : ℕ) : MatInstr → ℕ
  | .mov _ _ => 0
  | .add _ _ _ | .sub _ _ _ | .smul _ _ _ | .mapEmod _ _ _ | .mapEdiv _ _ _ => n ^ 2
  | .mapBalMod _ _ _ => 3 * n ^ 2
  | .mul _ _ _ => 2 * n ^ 3

/-- Matrix multiplications and scalar operations derived from the instruction list. -/
def progMatMuls : List MatInstr → ℕ
  | [] => 0 | ins :: rest => instrMatMuls ins + progMatMuls rest

def progScalarOps (n : ℕ) : List MatInstr → ℕ
  | [] => 0 | ins :: rest => instrScalarOps n ins + progScalarOps n rest

section MachineDefs
variable {n : ℕ}

def writeReg (env : RegBank n) (dst : ℕ) (val : MatZ n) : RegBank n :=
  fun r => if r = dst then val else env r

/-- Initial registers: `0 ↦ A`, `1 ↦ B`, `2 ↦ B₀`, `3 ↦ 1`, others `0`. -/
def initRegs (A B B₀ : MatZ n) : RegBank n
  | 0 => A | 1 => B | 2 => B₀ | 3 => 1 | _ => 0

def stepInstr (env : RegBank n) : MatInstr → RegBank n
  | .mov d s => writeReg env d (env s)
  | .add d a b => writeReg env d (env a + env b)
  | .sub d a b => writeReg env d (env a - env b)
  | .smul d c a => writeReg env d (c • env a)
  | .mul d a b => writeReg env d (env a * env b)
  | .mapBalMod d m a => writeReg env d ((env a).map (balMod m))
  | .mapEmod d m a => writeReg env d ((env a).map (fun z => z % m))
  | .mapEdiv d m a => writeReg env d ((env a).map (fun z => z / m))

def execProg (env : RegBank n) : List MatInstr → RegBank n
  | [] => env | ins :: rest => execProg (stepInstr env ins) rest

/-- Output in register `4` after executing `prog` from `initRegs A B B₀`. -/
def runProg (A B B₀ : MatZ n) (prog : List MatInstr) : MatZ n :=
  execProg (initRegs A B B₀) prog 4

/-- Every written entry and embedded scalar/modulus parameter along the trace has `|·| <= cap`. -/
def TraceBounded (cap : ℤ) (env : RegBank n) : List MatInstr → Prop
  | [] => True
  | ins :: rest =>
    let env' := stepInstr env ins
    instrParamAbs ins ≤ cap ∧ (∀ i j, |env' (instrDst ins) i j| ≤ cap) ∧ TraceBounded cap env' rest

end MachineDefs

def dixonStepProg (x : ℤ) : List MatInstr :=
  [.mul 5 4 2, .mapBalMod 5 x 5, .mul 6 5 1, .sub 6 4 6, .mapEdiv 4 x 6]

def dixonProg (x : ℤ) : ℕ → List MatInstr
  | 0 => [.mapEmod 2 x 2, .mov 4 0]
  | k + 1 => dixonProg x k ++ dixonStepProg x

def henselStepProg (m : ℤ) : List MatInstr :=
  [.mul 5 2 1, .mul 5 5 2, .smul 6 2 2, .sub 6 6 5, .mapEmod 2 m 6]

def henselProg (x : ℤ) : ℕ → List MatInstr
  | 0 => [.mapEmod 2 x 2]
  | d + 1 => henselProg x d ++ henselStepProg (x ^ (2 ^ (d + 1)))

def quadCertProg (x : ℤ) (d : ℕ) : List MatInstr :=
  henselProg x d ++ [.mul 5 0 2, .mapBalMod 5 (x ^ (2 ^ d)) 5, .mul 6 5 1, .sub 4 6 0]

def dpoStepProg (x : ℤ) : List MatInstr :=
  [.mul 6 5 5, .mul 7 6 2, .mapBalMod 7 x 7, .mul 7 7 1, .sub 6 6 7, .mapEdiv 6 x 6,
   .mul 7 4 5, .mov 5 6, .mul 6 7 2, .mapBalMod 6 x 6, .mul 6 6 1, .sub 6 7 6, .mapEdiv 4 x 6]

def dpoProg (x : ℤ) : ℕ → List MatInstr
  | 0 => [.mov 4 0, .mov 5 3]
  | i + 1 => dpoProg x i ++ dpoStepProg x

/-- Bootstrapped Double-plus-One program for arbitrary `x >= 3`. -/
def dpoBootProg (n M_A M_B : ℕ) (x : ℤ) : List MatInstr :=
  let r := baseLiftSteps x (max (6 * n ^ 2 * M_B) (2 * M_A))
  henselProg x r ++ dpoProg (x ^ (2 ^ r)) (dpoSteps n M_A M_B)

/-- Complete `x`-adic integrality certification theorem for `A * B^(-1)` (MathOverflow 360988). -/
theorem main :
  (∀ (n : ℕ) (B : MatZ n) (x : ℤ), IsCoprime B.det x →
    ∃ B₀ : MatZ n, MatModEq x (B * B₀) 1 ∧ (1 ≤ x → ∀ i j, 0 ≤ B₀ i j ∧ B₀ i j < x)) ∧
  (∀ (n : ℕ) (A B B₀ : MatZ n) (x : ℤ), 3 ≤ x → B.det ≠ 0 → MatModEq x (B * B₀) 1 →
    (∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A) ∧
    (∀ k : ℕ, dixonRem x B B₀ A k = 0 → dixonPartial x B B₀ A k * B = A ∧
      ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0) ∧
    (IsIntegral A B ↔ ∀ i j, B.det ∣ (A * B.adjugate) i j) ∧
    (IsIntegral A B ↔ ∃ k : ℕ, dixonRem x B B₀ A k = 0) ∧
    (∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1) ∧
    (∀ i : ℕ,
      dpoGhostU x B B₀ i * B + (x ^ (2 ^ i - 1)) • dpoRemB x B B₀ i = 1 ∧
      dpoGhostW x B B₀ A i * B + (x ^ (2 ^ i - 1)) • dpoRemA x B B₀ A i = A) ∧
    (∀ (M_A M_B : ℕ), 1 ≤ n → MatBound M_A A → MatBound M_B B →
      (∀ K : ℕ, 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 →
        (IsIntegral A B ↔ dixonRem x B B₀ A K = 0)) ∧
      (∀ d : ℕ, 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ (2 ^ d) - 1 →
        (IsIntegral A B ↔ quadCert x B B₀ A d * B = A)) ∧
      (let K := dixonHorizon n M_A M_B
       let d := dpoSteps n M_A M_B
       let pDix := dixonProg x K
       let pQuad := quadCertProg x d
       let T : ℕ := max (6 * n ^ 2 * M_B) (2 * M_A)
       let r : ℕ := baseLiftSteps x T
       let pBoot := dpoBootProg n M_A M_B x
       let XCap : ℕ := max x.toNat (T ^ 2)
       let bootCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2
       runProg A B B₀ pDix = dixonRem x B B₀ A K ∧
       (IsIntegral A B ↔ runProg A B B₀ pDix = 0) ∧
       progMatMuls pDix = 2 * K ∧
       progScalarOps n pDix = K * (4 * n ^ 3 + 5 * n ^ 2) + n ^ 2 ∧
       TraceBounded (((n * (M_A + n * M_B) + 1) * x.toNat : ℕ) : ℤ) (initRegs A B B₀) pDix ∧
       runProg A B B₀ pQuad = quadCert x B B₀ A d * B - A ∧
       (IsIntegral A B ↔ runProg A B B₀ pQuad = 0) ∧
       progMatMuls pQuad = 2 * d + 2 ∧
       progScalarOps n pQuad = d * (4 * n ^ 3 + 3 * n ^ 2) + 4 * n ^ 3 + 5 * n ^ 2 ∧
       (IsIntegral A B ↔ runProg A B B₀ pBoot = 0) ∧
       r ≤ bitLen (bitLen T) ∧
       progMatMuls pBoot = 2 * r + 6 * d ∧
       progScalarOps n pBoot =
         r * (4 * n ^ 3 + 3 * n ^ 2) + n ^ 2 + d * (12 * n ^ 3 + 10 * n ^ 2) ∧
       TraceBounded (bootCap : ℤ) (initRegs A B B₀) pBoot ∧
       bitLen bootCap ≤
         12 * bitLen n + 6 * bitLen M_B + 5 * bitLen M_A + 2 * bitLen x.toNat + 19 ∧
       ((∀ i j, |B₀ i j| ≤ x) → 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x → 2 * (M_A : ℤ) ≤ x →
         let pDpo := dpoProg x d
         let entryCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat
         runProg A B B₀ pDpo = dpoRemA x B B₀ A d ∧
         (IsIntegral A B ↔ runProg A B B₀ pDpo = 0) ∧
         progMatMuls pDpo = 6 * d ∧
         progScalarOps n pDpo = d * (12 * n ^ 3 + 10 * n ^ 2) ∧
         TraceBounded (entryCap : ℤ) (initRegs A B B₀) pDpo ∧
         bitLen entryCap ≤
           4 * bitLen n + 2 * bitLen M_B + bitLen M_A + bitLen x.toNat + 2)))) ∧
  (∀ (n : ℕ) (B B₀ : MatZ n) (x : ℤ), 1 ≤ n → 3 ≤ x → B.det ≠ 0 → MatModEq x (B * B₀) 1 →
    ((∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det) ∧
    (¬ IsUnit B.det → ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit x B B₀ 1 m ≠ 0) ∧
    (¬ IsUnit B.det → ∀ d : ℕ, dpoRemB x B B₀ d ≠ 0) ∧
    (∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B ∧
      ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) = (x - 1) • (1 : MatZ n))) ∧
  (∀ n : ℕ, 1 ≤ n →
    let B : MatZ n := (2 : ℤ) • (1 : MatZ n)
    let B₀ : MatZ n := (2 : ℤ) • (1 : MatZ n)
    let a₀_bal : MatZ n := B.map (balMod 3)
    let a₀_pos : MatZ n := B.map (fun z => z % 3)
    B.det ≠ 0 ∧ ¬ IsUnit B.det ∧ MatModEq 3 (B * B₀) 1 ∧
    dixonRem 3 B B₀ B 1 = 0 ∧ dixonPartial 3 B B₀ B 1 = 1 ∧
    dpoRemA 3 B B₀ B 1 = 0 ∧ (∀ d : ℕ, dpoRemB 3 B B₀ d ≠ 0) ∧
    ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit 3 B B₀ 1 m ≠ 0 ∧
      a₀_bal * dixonDigit 3 B B₀ 1 m ≠ 0 ∧ a₀_pos * dixonDigit 3 B B₀ 1 m ≠ 0) := by
  sorry

end OMA.S_mo_360988_c3
