import CommonPower
import Q473Plus.Effect.SmoothChartGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open MvPolynomial
abbrev affineEquations {L : Type} [Field L] {b : ℕ} (E : List (Formula L (Fin b))) :=
  MvPolynomial (Fin b) L ⧸ equationIdeal E

theorem affineEquations_data {L : Type} [Field L] {b : ℕ} (E : List (Formula L (Fin b))) :
    ∃ x : Fin b → affineEquations E, Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x E := by
  let x := fun i => Ideal.Quotient.mkₐ L (equationIdeal E) (MvPolynomial.X i)
  have eq : aeval (R := L) x = Ideal.Quotient.mkₐ L (equationIdeal E) := by
    ext i : 1
    exact aeval_X x i
  refine ⟨x,?_,?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval,eq]
    apply top_unique
    intro z _
    exact Ideal.Quotient.mkₐ_surjective L _ z
  · unfold relations
    rw [eq]
    exact Ideal.Quotient.mkₐ_ker L (equationIdeal E)

set_option maxHeartbeats 2500000 in
theorem powerMap_equations
    {L Ω I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (h : Atlas.Query.holds id (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G)) (algebraMap L Ω ∘ z))
    [IsDomain (affineEquations (E.map (specializeGraphParameter z)))] [IsReduced (affineEquations (F.map (specializeGraphParameter z)))]
    {T : Scheme.{0}} [IsIntegral T]
    (j : Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))) ⟶ pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsOpenImmersion j]
    (k : Spec (CommRingCat.of (affineEquations (E.map (specializeGraphParameter z)))) ⟶ T) [IsOpenImmersion k]
    (t : T ⟶ Spec (CommRingCat.of L))
    (base : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (E.map (specializeGraphParameter z))))))
    (sourceBase : j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (F.map (specializeGraphParameter z))))))
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) 
     {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
     :
    AtlasPowerMap a := by
  obtain ⟨coord,full,rel⟩ := affineEquations_data (E.map (specializeGraphParameter z))
  obtain ⟨r,span,src⟩ := affineEquations_data (F.map (specializeGraphParameter z))
  exact powerMap_regular model z E w F G h coord full rel r span src
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) j k t base sourceBase g empty hd dimension general
#print axioms powerMap_equations
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
