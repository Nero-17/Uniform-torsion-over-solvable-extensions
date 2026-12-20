import SearchEffective23Join
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 3500000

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

theorem fractionScan_erase23 {q' z' : ℕ}
    (X' : Fin l → FractionPair L r) (U' : Fin q' → FractionPair L r) (i' : J)
    (α' : L) (field' : Coeff) (hf' : Represents field' α')
    (M' : Fin z' → Matrix (Fin z') (Fin z') ℤ)
    (F' : List (Formula K (Fin m))) (hF' : relations y F')
    (hit' : fractionDigitHit test G X' U' i') (k : ℕ) :
    (fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit k).isSome =
    (fractionScan C test B T X X' G U' i' eqs α' field' hf' M' solve y hy F' hF' hit' k).isSome := by
  rw [fractionScan_accept23, fractionScan_accept23]

#print axioms fractionScan_erase23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
