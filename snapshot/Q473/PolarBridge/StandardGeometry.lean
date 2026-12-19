import Q473.PolarBridge.PolarizedSources

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} {u n : ℕ}
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}} {y : Y ⟶ ptSpec k}

def LevelSources.markedComparison {Z : PolarizedSources B} (S : LevelSources Z F u)
    (P : MarkedPoints y S) [IsCyclotomicExtension {3 ^ u} ℚ k] :
    letI := Z.rosati
    letI := Z.starF F
    letI := S.field
    letI := S.algQ
    letI := S.algF
    letI := S.subgroup.fixedModule F
    ∀ (a : Algebra k S.L), letI := a
      IsScalarTower ℚ k S.L → algebraMap k S.L (IsCyclotomicExtension.zeta (3 ^ u) ℚ k) = S.ζ →
      MarkedComparison (FieldPoints y S.L) (Z.bettiF F) S.coordinates := by
  letI := Z.rosati
  letI := Z.starF F
  letI := S.field
  letI := S.algQ
  letI := S.algF
  letI := S.subgroup.fixedModule F
  letI := S.subgroup.geometricModule
  letI := (S.subgroup.actual F).pairModule
  refine fun a tower root => ?_
  letI := a
  let D := P a tower root
  let red := LevelReduction.redOne (u := u) S.coordinates.basis
  have hred (r : ↥(geometricEndRing Z.X)) (x : Fin (2 * Z.X.dim) → ℤ) :
      red (Z.betti.integralAction r x) = r • red x := by
    apply S.subgroup.injective
    exact (S.comparison r x).trans (S.subgroup.geomCompatible r (red x)).symm
  exact {
    torsion := S.subgroup.actual F
    pairing := S.pairing
    valid := D.validData (S.subgroup.actual F) S.subgroup.geomCompatible
      (fun τ => Z.equivariant (fixingElement F τ)) Z.betti.integralAction
      Z.betti.integralAction_injective red hred
    matrices := D.matrices (S.subgroup.actual F) S.subgroup.geomCompatible
      (fun τ => Z.equivariant (fixingElement F τ)) Z.betti.integralAction
      Z.betti.integralAction_injective red hred
  }

/-- Assemble the presentation over F from a product over K, the
one-level comparison over F, and the fine moduli property. -/
def ZarhinData.of_sources (Z : PolarizedSources B) (S : LevelSources Z F u)
    (P : MarkedPoints y S) (hn : 0 < n) (hdim : B.dim = n)
    (high : 12 * (4 * (8 * n)) < 3 ^ u) : ZarhinData y n u B F ↥F := by
  letI := Z.rosati
  letI := Z.starF F
  letI := S.field
  letI := S.algQ
  letI := S.algF
  letI := S.tower
  letI := S.finite
  letI := S.galois
  letI := S.subgroup.fixedModule F
  exact {
    positive := hn
    dimension := hdim
    high := high
    X := Z.X
    ambient := Z.product.ambient
    split := Z.product.actualSplit F
    compatible := Z.starF_apply F
    betti := Z.bettiF F
    jz := S.jz
    L := S.L
    coordinates := S.coordinates
    ζ := S.ζ
    primitive := S.primitive
    marking := by
      intro _
      exact S.markedComparison P
  }

end Q473.PolarBridge
end
