import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.PresheafKernel
noncomputable section
universe u
variable {X : Scheme.{u}} {P Q : X.Modules}

theorem preservesPair (f : P ⟶ Q) :
    PreservesLimit (parallelPair f 0) (toPresheaf X) := by
  haveI : PreservesLimitsOfSize.{0,0} (toPresheaf X) :=
    preservesSmallestLimits_of_preservesLimits (toPresheaf X)
  exact PreservesLimitsOfShape.preservesLimit

theorem preservesZero (X : Scheme.{u}) :
    (toPresheaf X).PreservesZeroMorphisms := by
  constructor
  intro A B
  apply NatTrans.ext
  funext U
  rfl

attribute [local instance] preservesZero

def mapKernel {f : P ⟶ Q} (c : KernelFork f) (hc : IsLimit c) :
    IsLimit (KernelFork.ofι ((toPresheaf X).map c.ι)
      (c.map_condition (toPresheaf X)) : KernelFork ((toPresheaf X).map f)) := by
  haveI := preservesPair f
  exact KernelFork.mapIsLimit c hc (toPresheaf X)

theorem mapKernel_arrow {f : P ⟶ Q} (c : KernelFork f) :
    (c.map (toPresheaf X)).ι = (toPresheaf X).map c.ι := rfl

end
end Q473.CE74.PresheafKernel
#print axioms Q473.CE74.PresheafKernel.preservesPair
#print axioms Q473.CE74.PresheafKernel.mapKernel
