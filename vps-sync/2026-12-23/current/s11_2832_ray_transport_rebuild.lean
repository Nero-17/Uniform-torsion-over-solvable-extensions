import s11_2832_ray_prime_rebuild
import s11_2832_ray_field
import Q473Plus.Effect.AffineDimension

namespace Q473.RayTransportRebuild2832
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Order
open Q473Plus.Effect.Payload
open RayPrimeRebuild2832 (genericRay genericRay_X genericIdeal genericVariety)
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

abbrev ProjVariety (k : Type) [Field k] := Q473.RayPrimeRebuild2832.ProjVariety k
#print axioms ProjVariety

attribute [local instance] Q473.RayPrimeRebuild2832.ProjVariety.isPrime

namespace ProjVariety
variable {k : Type} [Field k] (V : Q473.RayTransportRebuild2832.ProjVariety k)

-- Public interface 605, lines 44–50, on the rebuilt constructor.
abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

#print axioms FracField
#print axioms coord
#print axioms functionField
end ProjVariety

variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (n+1))) (j : live g)

theorem ray_eq :
    letI := baseField π
    genericRay π g j = Ray2832.ray k (genericRatios g j) := by
  letI := baseField π
  apply MvPolynomial.algHom_ext
  intro i
  rw [genericRay_X]
  simp only [Ray2832.ray, aeval_X]

#print axioms ray_eq

theorem kernel_eq :
    letI := baseField π
    genericIdeal π g j = Ray2832.I k (genericRatios g j) := by
  letI := baseField π
  ext f
  change genericRay π g j f = 0 ↔ Ray2832.ray k (genericRatios g j) f = 0
  rw [ray_eq]

#print axioms kernel_eq

theorem quotient_eq :
    letI := baseField π
    (MvPolynomial (Fin (n+1)) k ⧸ genericIdeal π g j) =
      Ray2832.A k (genericRatios g j) := by
  letI := baseField π
  exact congrArg (fun I : Ideal (MvPolynomial (Fin (n+1)) k) =>
    MvPolynomial (Fin (n+1)) k ⧸ I) (kernel_eq π g j)

#print axioms quotient_eq

theorem fraction_eq :
    letI := baseField π
    ProjVariety.FracField (genericVariety π g j) = Ray2832.F k (genericRatios g j) := by
  letI := baseField π
  exact congrArg (fun I : Ideal (MvPolynomial (Fin (n+1)) k) =>
    FractionRing (MvPolynomial (Fin (n+1)) k ⧸ I)) (kernel_eq π g j)

#print axioms fraction_eq

theorem ratios_eq :
    letI := baseField π
    ProjVariety.functionField (genericVariety π g j) =
      Ray2832.B k (genericRatios g j) := by
  letI := baseField π
  rfl

#print axioms ratios_eq

theorem ratio_mem (i : Fin (n+1)) :
    let V := genericVariety π g j
    ProjVariety.coord V i / ProjVariety.coord V j.val ∈ ProjVariety.functionField V := by
  letI := baseField π
  exact Ray2832.mem_ratio k (genericRatios g j) j.val (Ray2832.pivot g j) i

#print axioms ratio_mem

variable [IsClosedImmersion (prod.lift π g)] [LocallyOfFiniteType π]

theorem transport :
    letI := baseField π
    let V := genericVariety π g j
    ∃ e : ProjVariety.functionField V ≃ₐ[k] Y.functionField,
      (∀ i : Fin (n+1), e ⟨ProjVariety.coord V i / ProjVariety.coord V j.val,
        ratio_mem π g j i⟩ = genericRatios g j i) ∧
      ∃ d : ℕ, topologicalKrullDim Y = d ∧
        Algebra.trdeg k (ProjVariety.functionField V) = d ∧
        Algebra.trdeg k Y.functionField = d := by
  letI := baseField π
  obtain ⟨_, e, _, he⟩ := Ray2832.ray_field π g j
  obtain ⟨d, hd, ht⟩ := function_field_dimension π
  refine ⟨e, ?_, d, hd, ?_, ht⟩
  · intro i
    exact he i
  · exact e.trdeg_eq.trans ht

#print axioms transport
#print axioms RayPrimeRebuild2832.ProjVariety.mk
#print axioms RayPrimeRebuild2832.ProjVariety.isPrime
#print axioms genericRay
#print axioms genericRay_X
#print axioms genericIdeal
#print axioms genericVariety
#print axioms baseField
#print axioms genericRatios
#print axioms Ray2832.ray
#print axioms Ray2832.I
#print axioms Ray2832.A
#print axioms Ray2832.F
#print axioms Ray2832.B
#print axioms Ray2832.coord
#print axioms Ray2832.mem_ratio
#print axioms Ray2832.pivot
#print axioms Ray2832.ray_field
#print axioms function_field_dimension
#print axioms MvPolynomial.algHom_ext
#print axioms AlgEquiv.trdeg_eq

end
end Q473.RayTransportRebuild2832
