import Q473.PolarBridge.PolarizedSources
import Q473.Variety.CompatibleMatrix

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.Main Q473.ModelBridge
variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
  {Z : PolarizedSources B}

/-- A single choice of torus coordinates in the integral Betti basis.
The formula is on all geometric points, before the choice of level or field. -/
structure PolarizedTorus (Z : PolarizedSources B) where
  embedding : AlgebraicClosure K →+* ℂ
  torus : Z.X.ComplexPoints embedding ≃+ (Fin (2 * Z.X.dim) → Additive Circle)
  action :
    letI := Z.rosati
    ∀ (a : ↥(geometricEndRing Z.X)) (x : Z.X.Points) i,
      torus (Z.X.toComplex embedding (a.val x)) i =
        ∑ j, Z.betti.integralMatrices a i j • torus (Z.X.toComplex embedding x) j

abbrev LevelSpace (m u : ℕ) := Fin (2 * m) → ZMod (3 ^ u)

namespace PolarizedTorus

variable (P : PolarizedTorus Z) (u : ℕ)

def divisionEquiv : ↥(division Z.X.Points (3 ^ u)) ≃+ LevelSpace Z.X.dim u :=
  Z.X.divisionEquiv P.embedding P.torus (3 ^ u) (by positivity)

/-- The inverse to division coordinates lands on the actual geometric points. -/
def torsion : TorsionEmbedding Z.X u (LevelSpace Z.X.dim u) where
  emb := (division Z.X.Points (3 ^ u)).subtype.comp (P.divisionEquiv u).symm.toAddMonoidHom
  injective := Subtype.val_injective.comp (P.divisionEquiv u).symm.injective
  killed x := ((P.divisionEquiv u).symm x).property
  surj y hy := ⟨P.divisionEquiv u ⟨y, hy⟩, congrArg Subtype.val
    ((P.divisionEquiv u).symm_apply_apply ⟨y, hy⟩)⟩

theorem matrix_reduction :
    letI := Z.rosati
    ∀ (a : ↥(geometricEndRing Z.X)) (x : LevelSpace Z.X.dim u),
      (P.torsion u).emb
        ((Z.betti.integralMatrices a).map (Int.castRingHom (ZMod (3 ^ u))) |>.mulVec x) =
      a.val ((P.torsion u).emb x) := by
  let := Z.rosati
  intro a x
  let y : ↥(division Z.X.Points (3 ^ u)) :=
    ⟨a.val ((P.torsion u).emb x), by
      change (3 : ℕ) ^ u • a.val ((P.torsion u).emb x) = 0
      rw [← map_nsmul, (P.torsion u).killed, map_zero]⟩
  have hm : ((Z.betti.integralMatrices a).map (Int.castRingHom (ZMod (3 ^ u)))).mulVec
      (P.divisionEquiv u ((P.divisionEquiv u).symm x)) = P.divisionEquiv u y :=
    Z.X.divisionEquiv_matrix P.embedding P.torus (Z.betti.integralMatrices a)
      (3 ^ u) (by positivity) ((P.divisionEquiv u).symm x) y (P.action a _)
  rw [AddEquiv.apply_symm_apply] at hm
  rw [hm]
  exact congrArg Subtype.val ((P.divisionEquiv u).symm_apply_apply y)

def standardBasis (m u : ℕ) :
    Module.Basis (Fin (2 * m)) (ZMod (3 ^ u)) (LevelSpace m u) :=
  Pi.basisFun _ _

theorem standard_red (m u : ℕ) (x : Fin (2 * m) → ℤ) :
    LevelReduction.redOne (u := u) (standardBasis m u) x =
      fun i => (x i : ZMod (3 ^ u)) := by
  apply (standardBasis m u).equivFun.injective
  change (standardBasis m u).equivFun
      ((standardBasis m u).equivFun.symm (fun i => (x i : ZMod (3 ^ u)))) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [standardBasis]

theorem comparison :
    letI := Z.rosati
    ∀ a x, (P.torsion u).emb (LevelReduction.redOne (u := u)
      (standardBasis Z.X.dim u) (Z.betti.integralAction a x)) =
        a.val ((P.torsion u).emb (LevelReduction.redOne (u := u)
          (standardBasis Z.X.dim u) x)) := by
  let := Z.rosati
  intro a x
  rw [standard_red, standard_red, ← P.matrix_reduction]
  apply congrArg (P.torsion u).emb
  funext i
  change (((Z.betti.integralMatrices a).mulVec x i : ℤ) : ZMod (3 ^ u)) = _
  simp [Matrix.mulVec, dotProduct]

end PolarizedTorus
end Q473.PolarBridge
end
