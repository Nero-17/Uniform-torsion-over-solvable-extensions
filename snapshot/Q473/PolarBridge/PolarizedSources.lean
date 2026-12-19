import Q473.PolarBridge.ZarhinProduct
import Q473.PolarBridge.IntegralBetti
import Q473.PolarBridge.FixedRosati
import Q473.PolarBridge.RestrictBetti
import Q473.PolarBridge.TorsionEmbedding
import Q473.PolarBridge.MatrixComparison
import Q473.PolarBridge.ActualPresentation
import Q473.PolarBridge.ProductPairing

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}

/-- Choose the Zarhin product and a single integral Betti basis over
the original ground field, before choosing F or the level. -/
structure PolarizedSources (B : AbelianVariety K) where
  dual : AbelianVariety K
  X : AbelianVariety K
  product : ZarhinProduct B dual X
  [rosati : StarRing ↥(geometricEndRing X)]
  equivariant : ∀ (τ : Field.absoluteGaloisGroup K) r,
    conjEntry X τ (star r) = star (conjEntry X τ r)
  betti : BettiComparison ↥(geometricEndRing X) (2 * X.dim)

namespace PolarizedSources

variable (Z : PolarizedSources B) (F : IntermediateField K (AlgebraicClosure K))

@[instance_reducible] def starF : StarRing ↥(fixedEndRing Z.X F) := by
  letI := Z.rosati
  exact fixedRosati Z.X Z.equivariant F

theorem starF_apply :
    letI := Z.rosati
    letI := Z.starF F
    ∀ x, includeMap Z.X F (star x) = star (includeMap Z.X F x) := by
  letI := Z.rosati
  exact fixedRosati_apply Z.X Z.equivariant F

def bettiF :
    letI := Z.starF F
    BettiComparison ↥(fixedEndRing Z.X F) (2 * Z.X.dim) := by
  letI := Z.rosati
  letI := Z.starF F
  exact Z.betti.restrict (includeMap Z.X F)
    (fun _ _ h => Subtype.ext (congrArg (fun r : ↥(geometricEndRing Z.X) => r.val) h))
    (Z.starF_apply F)

end PolarizedSources

/-- The comparison at a single level of the original X. There is no
point map, level marking of the fourth power, or descent assumption. -/
structure LevelSources (Z : PolarizedSources B)
    (F : IntermediateField K (AlgebraicClosure K)) (u : ℕ) where
  L : Type
  [field : Field L]
  [algQ : Algebra ℚ L]
  [algF : Algebra ↥F L]
  [tower : IsScalarTower ℚ ↥F L]
  [finite : FiniteDimensional ↥F L]
  [galois : IsGalois ↥F L]
  coordinates : LevelCoordinates ↥F L (2 * Z.X.dim) u
  subgroup : TorsionEmbedding Z.X u coordinates.T
  comparison :
    letI := Z.rosati
    ∀ a x, subgroup.emb (LevelReduction.redOne (u := u) coordinates.basis
      (Z.betti.integralAction a x)) =
        a.val (subgroup.emb (LevelReduction.redOne (u := u) coordinates.basis x))
  ζ : L
  primitive : IsPrimitiveRoot ζ (3 ^ u)
  weil : coordinates.T →+ coordinates.T →+ ZMod (3 ^ u)
  adjoint :
    letI := Z.starF F
    letI := subgroup.fixedModule F
    ∀ (a : ↥(fixedEndRing Z.X F)) x y, weil (a • x) y = weil x (star a • y)
  jz : RightJZ ↥(fixedEndRing Z.X F)

variable {Z : PolarizedSources B} {F : IntermediateField K (AlgebraicClosure K)} {u : ℕ}
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}

def LevelSources.pairing (S : LevelSources Z F u) :
    letI := S.field
    letI := S.algF
    letI := Z.starF F
    letI := S.subgroup.fixedModule F
    letI := (S.subgroup.actual F).pairModule
    WeilForm ↥(fixedEndRing Z.X F) (S.coordinates.T × S.coordinates.T) (ZMod (3 ^ u)) := by
  letI := S.field
  letI := S.algF
  letI := Z.starF F
  letI := S.subgroup.fixedModule F
  exact productPairing (S := ↥(fixedEndRing Z.X F)) S.weil S.adjoint

/-- A fine-moduli input for the actual fourth power, with the same
primitive root and pairing as in the one-level comparison. -/
abbrev MarkedPoints (y : Y ⟶ ptSpec k) (S : LevelSources Z F u) :=
  letI := Z.rosati
  letI := Z.starF F
  letI := S.field
  letI := S.algQ
  letI := S.algF
  letI := S.subgroup.geometricModule
  letI := S.subgroup.fixedModule F
  letI := (S.subgroup.actual F).pairModule
  ∀ [IsCyclotomicExtension {3 ^ u} ℚ k] (a : Algebra k S.L), letI := a
    IsScalarTower ℚ k S.L → algebraMap k S.L (IsCyclotomicExtension.zeta (3 ^ u) ℚ k) = S.ζ →
    FineClassification (T := S.coordinates.T) (FieldPoints y S.L) (Z.bettiF F).realAction
      S.pairing.pair

end Q473.PolarBridge
end
