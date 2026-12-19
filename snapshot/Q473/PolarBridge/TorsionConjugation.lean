import Q473.PolarBridge.GaloisMatrix
import Q473.PolarBridge.ActualTorsion
import Q473.PolarBridge.Geometry

/-! Galois conjugation of geometric matrices on four copies of level torsion. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

/-- Two nested two-column actions in the order of the level coordinates. -/
def torsionOperator {S T : Type} [Ring S] [AddCommGroup T] [Module S T]
    (B : FourMatrix S) (x : (T × T) × (T × T)) : (T × T) × (T × T) :=
  (ActualTorsion.pairMul (B 0 0) x.1 + ActualTorsion.pairMul (B 0 1) x.2,
   ActualTorsion.pairMul (B 1 0) x.1 + ActualTorsion.pairMul (B 1 1) x.2)

namespace ActualTorsion

variable {K : Type} [Field K] {X : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)}
    {T : Type} [AddCommGroup T] [Module ↥(fixedEndRing X F) T]
    [Module ↥(geometricEndRing X) T] (D : ActualTorsion X F T)
    (hc : ∀ (a : ↥(geometricEndRing X)) (x : T), D.emb (a • x) = a.val (D.emb x))

include hc in
theorem include_smul (a : ↥(fixedEndRing X F)) (x : T) :
    includeMap X F a • x = a • x := by
  apply D.injective
  exact (hc (includeMap X F a) x).trans (D.act_compat a x).symm

include hc in
/-- The geometric action restricted to the fixed subring realizes the
level action used in the polarization formula. -/
theorem torsion_fixed (B : FourMatrix ↥(fixedEndRing X F)) (x : (T × T) × (T × T)) :
    letI := D.pairModule
    torsionOperator (fieldMatrixMap X F B) x = levelOperator B x := by
  letI := D.pairModule
  change torsionOperator (fieldMatrixMap X F B) x = levelOperator B x
  have he (i j a b : Fin 2) :
      fieldMatrixMap X F B i j a b = includeMap X F (B i j a b) := rfl
  have hh : torsionOperator (fieldMatrixMap X F B) x = torsionOperator B x := by
    simp only [torsionOperator, pairMul, he, D.include_smul hc]
  rw [hh]
  simp only [levelOperator, Matrix.Module.smul_apply, Fin.sum_univ_two]
  rfl

include hc in
theorem conjugate_smul (τ : ↥F.fixingSubgroup) (a : ↥(geometricEndRing X)) (x : T) :
    conjEntry X (show Field.absoluteGaloisGroup K from τ.val) a • D.gal τ x =
      D.gal τ (a • x) := by
  apply D.injective
  rw [hc, D.gal_compat, D.gal_compat, hc]
  exact conjEntry_apply X (show Field.absoluteGaloisGroup K from τ.val) a (D.emb x)

include hc in
theorem conjugate_pair (τ : ↥F.fixingSubgroup) (B : FourMatrix ↥(geometricEndRing X))
    (i j : Fin 2) (x : T × T) :
    pairMul (conjFour X (show Field.absoluteGaloisGroup K from τ.val) B i j) (D.σ τ x) =
      D.σ τ (pairMul (B i j) x) := by
  have he (a b : Fin 2) :
      conjFour X (show Field.absoluteGaloisGroup K from τ.val) B i j a b =
        conjEntry X (show Field.absoluteGaloisGroup K from τ.val) (B i j a b) := rfl
  simp only [pairMul, σ_apply, he, D.conjugate_smul hc, map_add]

include hc in
theorem torsion_intertwine (τ : ↥F.fixingSubgroup) (B : FourMatrix ↥(geometricEndRing X))
    (x : (T × T) × (T × T)) :
    torsionOperator (conjFour X (show Field.absoluteGaloisGroup K from τ.val) B)
      (blockAction (D.σ τ) x) = blockAction (D.σ τ) (torsionOperator B x) := by
  simp only [torsionOperator, blockAction_apply, D.conjugate_pair hc, map_add]

include hc in
theorem torsion_conjugation (τ : ↥F.fixingSubgroup) (B : FourMatrix ↥(geometricEndRing X))
    (x : (T × T) × (T × T)) :
    torsionOperator (conjFour X (show Field.absoluteGaloisGroup K from τ.val) B) x =
      blockAction (D.σ τ) (torsionOperator B ((blockAction (D.σ τ)).symm x)) := by
  rw [← D.torsion_intertwine hc, AddEquiv.apply_symm_apply]

end ActualTorsion
end Q473.PolarBridge
