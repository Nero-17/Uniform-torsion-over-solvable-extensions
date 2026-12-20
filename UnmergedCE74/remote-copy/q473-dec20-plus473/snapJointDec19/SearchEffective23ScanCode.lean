import SearchEffective23Join
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 3500000

section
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

def scanAcceptCode23 (k : ℕ) : Bool :=
      match Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) k with
      | none => false
      | some (P,code) =>
        let ok := principalPresentations C y hy F hF P
          (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl
        fractionAccept23 test B T X G solve eqs
          (refineEquations (baseEquations L C.E) (tensorFormula y P)) ok.2 code
theorem scanAcceptCode23_eq (k : ℕ) :
    (fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit k).isSome =
      scanAcceptCode23 C test B T X G eqs solve y hy F hF k := by
  apply Bool.eq_iff_iff.mpr
  unfold scanAcceptCode23
  rw [fractionScan_isSome23]
  simp only [fractionGate_isSome23]
  cases dec : Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) k with
  | none => simp
  | some pair => rcases pair with ⟨poly,code⟩; simp
end

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
