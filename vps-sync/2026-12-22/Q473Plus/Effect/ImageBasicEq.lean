import Q473Plus.Effect.ProjectiveSystem
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) [Nonempty V] (aff : IsAffineOpen V)

include aff in
theorem image_basic_eq (s : Γ(X,V)) [Nonempty (X.basicOpen s)] :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    imageRing π (X.basicOpen s) = Algebra.adjoin K
      (insert (imageEquiv π V s : X.functionField)⁻¹ (imageRing π V : Set X.functionField)) := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  refine le_antisymm (image_basic π V aff s) (Algebra.adjoin_le ?_)
  refine Set.insert_subset ?_ (image_mono π (X.basicOpen_le s))
  let i := homOfLE (X.basicOpen_le s)
  have u : IsUnit (X.presheaf.map i.op s) := X.toRingedSpace.isUnit_res_basicOpen s
  letI := (baseRing π (X.basicOpen s)).toAlgebra
  let v := chartEmbedding π (X.basicOpen s)
  have h : v (X.presheaf.map i.op s) = (imageEquiv π V s : X.functionField) := by
    exact ConcreteCategory.congr_hom (X.presheaf.germ_res i (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff (X.basicOpen s).isOpen).mpr
        (by simpa using (show Nonempty (X.basicOpen s) from inferInstance)))) s
  refine ⟨↑(u.unit⁻¹),?_⟩
  rw [← h]
  change v _ = _
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,show ↑(u.unit⁻¹) * X.presheaf.map i.op s = 1 from u.unit.inv_val,map_one]
end
end Q473Plus.Effect.Payload
