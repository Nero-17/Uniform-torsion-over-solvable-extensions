import Mathlib
namespace Q473Plus.Effect

theorem adjoinRoot_fraction {R K C : Type} [CommRing R] [IsDomain R] [Field K] [Field C]
    [Algebra R K] [IsFractionRing R K] [Algebra R C] [Algebra K C] [IsScalarTower R K C]
    (p : Polynomial R) (z : C) (φ : AdjoinRoot p →ₐ[R] C)
    (hφ : Function.Injective φ) (hz : φ (AdjoinRoot.root p) = z)
    (gen : IntermediateField.adjoin K {z} = ⊤) :
    letI := φ.toRingHom.toAlgebra
    IsFractionRing (AdjoinRoot p) C := by
  letI := φ.toRingHom.toAlgebra
  letI : IsDomain (AdjoinRoot p) := Function.Injective.isDomain φ hφ
  let l : FractionRing (AdjoinRoot p) →ₐ[AdjoinRoot p] C :=
    { IsFractionRing.lift (g := φ.toRingHom) hφ with
      commutes' := fun x => IsFractionRing.lift_algebraMap (g := φ.toRingHom) hφ x }
  have eval (x : AdjoinRoot p) : l (algebraMap _ _ x) = φ x := l.commutes x
  have base (x : R) :
      l (algebraMap (AdjoinRoot p) _ (algebraMap R (AdjoinRoot p) x)) =
        algebraMap K C (algebraMap R K x) := by
    rw [eval, φ.commutes, IsScalarTower.algebraMap_apply R K C]
  have onto : Function.Surjective l := by
    intro y
    have hy : y ∈ IntermediateField.adjoin K {z} := by rw [gen]; trivial
    refine IntermediateField.adjoin_induction K (motive := fun w _ => ∃ v, l v = w)
      ?_ ?_ ?_ ?_ ?_ hy
    · rintro x (rfl : x = z)
      exact ⟨_,(eval (AdjoinRoot.root p)).trans hz⟩
    · intro x
      obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective R x
      refine ⟨algebraMap (AdjoinRoot p) _ (algebraMap R _ a) /
        algebraMap (AdjoinRoot p) _ (algebraMap R _ b), ?_⟩
      rw [map_div₀,base,base,← map_div₀,hab]
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,map_add l a b⟩
    · rintro _ _ ⟨a,rfl⟩
      exact ⟨a⁻¹,map_inv₀ l a⟩
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a*b,map_mul l a b⟩
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective l ⟨l.injective,onto⟩)
#print axioms adjoinRoot_fraction
end Q473Plus.Effect
