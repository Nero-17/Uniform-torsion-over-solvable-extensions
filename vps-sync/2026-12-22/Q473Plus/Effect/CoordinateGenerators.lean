import Q473Plus.Effect.GenericDerivation
import Q473Plus.Effect.AffinePartial
import Q473Plus.Effect.DerivationFrame
import Q473Plus.Effect.SmoothCanonicalAtlas
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) {M L : X.Modules} {n : ℕ}

theorem coordinate_generators
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val))
    (w : AlternatingSections M L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n),
      ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
    (line : isLineModule L) : coordinateGenerators π M L d w := by
  intro V ne av
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  have := affine_base_tower π (V := V)
  have := functionField_isFractionRing_of_isAffineOpen X _ av
  intro b x h
  let B := overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b
  let P (i : Fin n) : X.functionField →+ X.functionField :=
    AddMonoidHom.mk' (fun y => B.repr (D K X.functionField y) i)
      (fun y z => by rw [map_add,map_add,Finsupp.add_apply])
  have mul (i : Fin n) (y z : X.functionField) : P i (y*z) = y*P i z + z*P i y := by
    change B.repr (D K X.functionField (y*z)) i = _
    rw [Derivation.leibniz,map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
      Finsupp.smul_apply]
    rfl
  have zero (i : Fin n) (r : K) : P i (X.germToFunctionField ⊤ (baseRing π ⊤ r)) = 0 := by
    change B.repr (D K X.functionField (algebraMap K X.functionField r)) i = 0
    rw [Derivation.map_algebraMap,map_zero]
    rfl
  have regular (i : Fin n) (U : X.Opens) [Nonempty U] (au : IsAffineOpen U)
      (g : U ≤ V) (y : Γ(X,U)) :
      ∃ z : Γ(X,U), X.germToFunctionField U z = P i (X.germToFunctionField U y) :=
    affine_partial π av au g b x h i y
  choose E he using fun i => generic_derivation π V (P i) (mul i) (zero i) (regular i)
  refine derivation_frame π d hd w hw V x E (fun i => (he i).1)
    (fun i => (he i).2.1) (fun i => (he i).2.2.1) ?_ line
  intro i j
  apply X.germToFunctionField_injective V
  rw [(he i).2.2.2 V le_rfl (x j) ne]
  change B.repr (D K X.functionField (algebraMap Γ(X,V) X.functionField (x j))) i = _
  rw [← overlapBasis_D X.functionField (nonZeroDivisors Γ(X,V)) b x h j]
  change B.repr (B j) i = _
  simp [Basis.repr_self,Finsupp.single_apply,eq_comm,apply_ite]
end
end Q473Plus.Effect.Payload
