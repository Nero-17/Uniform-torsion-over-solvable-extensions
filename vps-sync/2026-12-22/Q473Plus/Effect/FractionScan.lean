import Q473Plus.Effect.FractionDigitEmit
import Q473Plus.Effect.ScanPrincipal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z r : ℕ} (C : SeedAtlas a n)
  (test : Formula L (Fin r) → Bool) (B T : J → FractionPair L r)
  (X Xloc : Fin l → FractionPair L r) (G : J → Fin d → FractionPair L r)
  (U : Fin q → FractionPair L r) (i : J)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
  [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
  (hit : fractionDigitHit test G Xloc U i)
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 2200000

def fractionScan (k : ℕ) : Option RawRequest := do
  let (P,code) ← Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) k
  let ok := principalPresentations C y hy F hF P
    (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl
  let emit := fractionDigitEmit C test G Xloc U i eqs α field hf M
    (refineEquations (tensorEquations C.E F) P) ok.1
    (fun w => (localFormula y hy w).val.relabel (rightSlot C.m))
    (fun j : Fin (C.m+1) => .var (leftSlot m j)) (fun j => .var (leftSlot m j.succ)) hit
  fractionGate test B T X G solve eqs
    (refineEquations (baseEquations L C.E) (tensorFormula y P)) ok.2 emit code

theorem fractionScan_eq
    (v : Fin r → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra L S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (x : ∀ j, Fin d → A j) (span : Algebra.adjoin L (Set.range (x i)) = ⊤)
    (u : Fin q → A i)
    (hb : ∀ j, representsFraction v (B j) (h j : S))
    (ht : ∀ j, representsFraction v (T j) (t j : S))
    (hx : ∀ k, representsFraction v (X k) (H k).1)
    (hg : ∀ j k, representsFraction v (G j k) (x j k : S))
    (hl : ∀ k, representsFraction v (Xloc k) ((H k).2 i : S))
    (hu : ∀ k, representsFraction v (U k) (u k : S)) :
    fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit =
      scanPrincipal C A H i (x i) span eqs α field hf u M (targetFractionEnum v test)
        (fun j => chartEnum (K:=L) (x j)) h t solve y hy F hF := by
  funext k
  unfold fractionScan scanPrincipal
  cases hd : Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) k with
  | none => rfl
  | some a =>
    obtain ⟨P,code⟩ := a
    let ok := principalPresentations C y hy F hF P
      (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl
    let E := refineEquations (tensorEquations C.E F) P
    let D := refineEquations (baseEquations L C.E) (tensorFormula y P)
    let coeff := fun w => (localFormula y hy w).val.relabel (rightSlot C.m)
    let vars : Fin (C.m+1) → Formula K (Fin (C.m+m+1)) := fun j => .var (leftSlot m j)
    let edge : Fin C.m → Formula K (Fin (C.m+m+1)) := fun j => .var (leftSlot m j.succ)
    let emit := fractionDigitEmit C test G Xloc U i eqs α field hf M E ok.1 coeff vars edge hit
    let output := syntaxEmit C A H i (x i) span eqs α field hf u M E ok.1 coeff vars edge
    have same := fractionDigitEmit_eq C test G Xloc U i eqs α field hf M E ok.1 coeff vars
      edge v hz A H x span u (hg i) hl hu hit
    exact congrFun (fractionGate_eq test B T X G solve eqs D ok.2 emit v hz A h t H x
      hb ht hx hg output same) code
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
