import AtlasLocalIsoPower
import AtlasActualAffine
import AtlasAffineIsoPower
import AtlasTwoCovers
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
open IntermediateField CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem atlasLocalFull [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ∃ m, Tree a m := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have all (b : Spec (CommRingCat.of R)) : topologicalKrullDim ↥(g ⁻¹' {b}) < a.r := by
    let l : ↥(g ⁻¹' {b}) → ↥(a.family.π ⁻¹' {u.inv b}) := fun x =>
      ⟨e.inv x.val,by
        change (e.inv ≫ a.family.π) x.val = u.inv b
        rw [sq]
        exact congrArg (fun z : Spec (CommRingCat.of R) => u.inv z)
          (show g x.val = b from x.property)⟩
    have emb : Topology.IsInducing l := by
      apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
      exact e.inv.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fib _)
  have db : ringKrullDim R ≤ D :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).ge.trans
      (u.inv.isEmbedding.isInducing.topologicalKrullDim_le.trans bd)
  exact atlasLocalIsoPower K L comm a ha ih fib e u sq a.r.pred
    (atlasAffineGenericDim (E := K) all) D db hd₀ (Nat.pred_lt hr.ne') solvers citations ext model

#print axioms atlasLocalFull
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 800000
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
variable {k : Type} [Field k] [CharZero k]

theorem atlasLocalFractions [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (inj : Function.Injective (algebraMap R S))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ∃ m, Tree a m := by
  let φ : k →+* R := (Spec.preimage (u.inv ≫ a.family.t)).hom
  let ψ : k →+* FractionRing R := (algebraMap R (FractionRing R)).comp φ
  have char : CharZero (FractionRing R) := charZero_of_injective_ringHom ψ.injective
  have faith : FaithfulSMul R (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).mpr
      ((IsFractionRing.injective S (FractionRing S)).comp inj)
  letI := FractionRing.liftAlgebra R (FractionRing S)
  letI := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have eb : Algebra.EssFiniteType S (FractionRing S) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors S)
  have ea := Algebra.EssFiniteType.comp R S (FractionRing S)
  have ef := Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing S)
  have comm : (algebraMap S (FractionRing S)).comp (algebraMap R S) =
      (algebraMap (FractionRing R) (FractionRing S)).comp (algebraMap R (FractionRing R)) :=
    (IsScalarTower.algebraMap_eq R S (FractionRing S)).symm.trans
      (IsScalarTower.algebraMap_eq R (FractionRing R) (FractionRing S))
  exact atlasLocalFull (FractionRing R) (FractionRing S) comm a ha ih e u sq fib D bd hd₀ hr
    solvers citations ext model
#print axioms atlasLocalFractions
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k]

theorem atlasLocalActual [Encodable k] [DecidableEq k]
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    [IsIntegral a.family.B] [IsIntegral a.family.X]
    [IsAffine a.family.B] [IsAffine a.family.X]
    [IsDominant a.family.π] [LocallyOfFiniteType a.family.π]
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ∃ m, Tree a m := by
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have rn : IsNoetherianRing Γ(a.family.B,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top _⟩
  let e := a.family.X.isoSpec
  let u := a.family.B.isoSpec
  let g := e.inv ≫ a.family.π ≫ u.hom
  let f : Γ(a.family.B,⊤) →+* Γ(a.family.X,⊤) := (Spec.preimage g).hom
  have eq : Spec.map (CommRingCat.ofHom f) = g := Spec.map_preimage g
  have sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom f) ≫ u.inv := by
    rw [eq]
    simp [g]
  have inj : Function.Injective f := by
    apply (ChildTags.candidate_dominant_iff u.inv f).mp
    rw [← sq]
    infer_instance
  letI := f.toAlgebra
  have ft : f.FiniteType := by
    change (CommRingCat.ofHom f).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [eq]
    unfold g
    infer_instance
  have alg : Algebra.FiniteType Γ(a.family.B,⊤) Γ(a.family.X,⊤) :=
    RingHom.finiteType_algebraMap.mp ft
  exact atlasLocalFractions (R := Γ(a.family.B,⊤)) (S := Γ(a.family.X,⊤)) inj a ha ih e u sq
    fib D bd hd₀ hr solvers citations ext model
#print axioms atlasLocalActual
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

