import Q473Plus.Effect.PrimitiveCode
import Q473Plus.Effect.AtlasEnumeration
import Q473Plus.Effect.LiveIndices
import Q473Plus.Effect.ProjectivePresentation

namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {R S I K : Type} [Field K] {n : ℕ}

def atlasCoefficients (f : R → S) : Formula R I → Formula S I
  | .coeff a => .coeff (f a)
  | .var i => .var i
  | .add a b => .add (atlasCoefficients f a) (atlasCoefficients f b)
  | .sub a b => .sub (atlasCoefficients f a) (atlasCoefficients f b)
  | .mul a b => .mul (atlasCoefficients f a) (atlasCoefficients f b)

theorem atlasCoefficients_inverse (f : R → S) (g : S → R) (h : Function.LeftInverse g f)
    (a : Formula R I) : atlasCoefficients g (atlasCoefficients f a) = a := by
  induction a <;> simp_all [atlasCoefficients,Function.LeftInverse]

abbrev ProjectiveAtlasCode (n : ℕ) := Fin n → List (Formula Coeff (Fin n))

def atlasDecode (α : K) (m : ℕ) : Option (Fin n → List (Formula K (Fin n))) :=
  (Encodable.decode (α := ProjectiveAtlasCode n) m).map fun E i =>
    (E i).map (atlasCoefficients (value α))

theorem atlasDecode_onto [NumberField K] [DecidableEq K] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (E : Fin n → List (Formula K (Fin n))) :
    ∃ m, atlasDecode α m = some E := by
  let f := fun a : K => (encode α gen a).val
  have inv : Function.LeftInverse (value α) f := fun a => (encode α gen a).property
  refine ⟨Encodable.encode (fun i => (E i).map (atlasCoefficients f)), ?_⟩
  simp only [atlasDecode,Encodable.encodek,Option.map_some,Option.some.injEq]
  funext i
  rw [List.map_map]
  have e : (atlasCoefficients (I := Fin n) (value α)) ∘ (atlasCoefficients f) = id :=
    funext (atlasCoefficients_inverse f _ inv)
  rw [e,List.map_id]

theorem atlasDecode_projective [NumberField K] [DecidableEq K] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    (e : Fin n ≃ I) :
    ∃ m E, atlasDecode α m = some E ∧ allPatchRelations π g e E := by
  letI : ∀ i : Fin n, Algebra K Γ(X,g ⁻¹ᵁ coordOpen (e i)) :=
    fun i => (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
  choose E rel using fun i : Fin n => finite_relations (K := K)
    (fun j => g.app _ (coordRatio (e j) (e i)))
  obtain ⟨m,hm⟩ := atlasDecode_onto α gen E
  exact ⟨m,E,hm,rel⟩

end Q473Plus.Effect.Payload
