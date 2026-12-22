import Q473Plus.Effect.DenseGI
import Q473Plus.Effect.DenseDim
import Q473Plus.Effect.OpenIntegral
import Q473Plus.Effect.GeometricHypersurface
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {k : Type} [Field k] {X Y U : Scheme.{0}}
theorem common_open_integral (i : U ⟶ X) (j : U ⟶ Y)
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [QuasiCompact i] [IsOpenImmersion i] [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIntegral g] (eq : i ≫ f = j ≫ g) (r : ℕ)
    (dim : ∀ V ∈ irreducibleComponents X, r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥((Set.range i)ᶜ : Set X) < r) :
    GeometricallyIntegral f := by
  have hd : IsDominant i := ⟨dense_of_component_dim i.isOpenEmbedding.isOpen_range dim drop⟩
  have sur : Surjective (j ≫ g) := by
    obtain ⟨x⟩ := ‹Nonempty U›
    exact ⟨fun y => ⟨x,Subsingleton.elim _ _⟩⟩
  have gi : GeometricallyIntegral (i ≫ f) := by
    rw [eq]
    exact Q473Open.comp_open j g
  exact Q473Plus.Dominance.geometricallyIntegral_of_dense i f
#print axioms common_open_integral
theorem spread_common_open {A J : Type} [CommRing A] [IsDomain A] [Finite J]
    (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (F : MvPolynomial J A) (pos : 0 < F.totalDegree)
    (irr : Irreducible (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) F))) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] (φ : A →+* E), φ a ≠ 0 →
    let R := MvPolynomial J E ⧸ Ideal.span {MvPolynomial.map φ F}
    ∀ (X U : Scheme.{0}) (i : U ⟶ X) (j : U ⟶ Spec (CommRingCat.of R))
      (f : X ⟶ Spec (CommRingCat.of E)) [IsReduced X] [QuasiCompact i]
      [IsOpenImmersion i] [IsOpenImmersion j] [Nonempty U],
      i ≫ f = j ≫ Spec.map (CommRingCat.ofHom (algebraMap E R)) →
      ∀ r : ℕ, (∀ V ∈ irreducibleComponents X, r ≤ topologicalKrullDim ↥V) →
      topologicalKrullDim ↥((Set.range i)ᶜ : Set X) < r → GeometricallyIntegral f := by
  obtain ⟨a,ha,h⟩ := Atlas.Query.spread_geometric_hypersurface K Ω F pos irr
  refine ⟨a,ha,?_⟩
  intro E _ φ he R X U i j f _ _ _ _ _ eq r dim drop
  have gi := h E φ he
  exact common_open_integral i j f _ eq r dim drop
#print axioms spread_common_open
end Q473Plus.Effect.Payload
