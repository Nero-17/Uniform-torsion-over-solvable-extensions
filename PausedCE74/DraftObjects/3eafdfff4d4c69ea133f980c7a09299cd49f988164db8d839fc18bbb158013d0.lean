import ClassDominant
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

noncomputable def branchGenericMap {B Y : Scheme.{0}} [IsIntegral B] [IsIntegral Y]
    (f : B ⟶ Y) (hit : f (genericPoint B) = genericPoint Y) :
    Y.functionField →+* B.functionField :=
  (eqToHom (congrArg Y.presheaf.stalk hit.symm) ≫ f.stalkMap (genericPoint B)).hom

theorem hilbert_branch_stalk_dimension
    {X B Y : Scheme.{0}} [IsIntegral B] [IsIntegral Y]
    (g : X ⟶ Y) (W : irreducibleComponents X) (i : B ⟶ X)
    (hw : IsGenericPoint (i (genericPoint B)) W.val)
    (hit : g (i (genericPoint B)) = genericPoint Y)
    (k : Type) [Field k] [Algebra k Y.functionField] (n m : ℕ)
    (hn : Algebra.trdeg k Y.functionField = n)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (hm : letI := ((branchGenericMap (i ≫ g) hit).comp
        (algebraMap k Y.functionField)).toAlgebra
      Algebra.trdeg k B.functionField = m)
    (dm : topologicalKrullDim (closure ({i (genericPoint B)} : Set X)) = m) :
    topologicalKrullDim (closure ({genericPoint Y} : Set Y)) ≤
      topologicalKrullDim W.val := by
  let φ := branchGenericMap (i ≫ g) hit
  letI := (φ.comp (algebraMap k Y.functionField)).toAlgebra
  let emb : Y.functionField →ₐ[k] B.functionField :=
    { φ with commutes' := fun _ => rfl }
  have le := Algebra.trdeg_le_of_injective emb emb.injective
  change Algebra.trdeg k B.functionField = m at hm
  rw [hn, hm] at le
  have nm : n ≤ m := by exact_mod_cast le
  change closure ({i (genericPoint B)} : Set X) = W.val at hw
  rw [← hw, dm, dn]
  exact_mod_cast nm

#print axioms hilbert_branch_stalk_dimension
end Q473Plus.Effect.Payload
