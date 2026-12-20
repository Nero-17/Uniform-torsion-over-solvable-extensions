import Q473Plus.Effect.FractionScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 2200000

private theorem scanBind23 {A B : Type} (o : Option A) (f : A → Option B) :
    (o.bind f).isSome = true ↔ ∃ x, o = some x ∧ (f x).isSome = true := by
  cases o <;> simp

variable {K L J : Type} [Field K] [Field L] [NumberField L]
  [Algebra K L] [DecidableEq L] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z r : ℕ} (C : SeedAtlas a n)
  (test : Formula L (Fin r) → Bool) (B T : J → FractionPair L r)
  (X Xloc : Fin l → FractionPair L r) (G : J → Fin d → FractionPair L r)
  (U : Fin q → FractionPair L r) (i : J)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (M : Fin z → Matrix (Fin z) (Fin z) ℤ) (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
  [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
  (hit : fractionDigitHit test G Xloc U i)

theorem fractionScan_isSome23 (k : ℕ) :
    (fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit k).isSome = true ↔
      ∃ P : Formula K (Fin (C.m+m)), ∃ code : ℕ,
        Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) k = some (P,code) ∧
        (let ok := principalPresentations C y hy F hF P
           (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl
         let emit := fractionDigitEmit C test G Xloc U i eqs α field hf M
           (refineEquations (tensorEquations C.E F) P) ok.1
           (fun w => (localFormula y hy w).val.relabel (rightSlot C.m))
           (fun j : Fin (C.m+1) => .var (leftSlot m j)) (fun j => .var (leftSlot m j.succ)) hit
         (fractionGate test B T X G solve eqs
           (refineEquations (baseEquations L C.E) (tensorFormula y P)) ok.2 emit code).isSome = true) := by
  unfold fractionScan
  refine (scanBind23 _ _).trans ?_
  constructor
  · rintro ⟨⟨P,code⟩,h,g⟩
    exact ⟨P,code,h,g⟩
  · rintro ⟨P,code,h,g⟩
    exact ⟨(P,code),h,g⟩

#print axioms fractionScan_isSome23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
