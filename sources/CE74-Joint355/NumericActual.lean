import NumericFiniteAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas

theorem numericActualBound {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    ∃ (I : Type) (_ : Fintype I) (n m : I → ℕ) (g : ∀ i, Fin (m i) → Formula K (Fin (n i))),
      NumericAtlas g (exactCurveCut u (evaluateRing r.α (List.ofFn r.x) r.out.2) r.sectionValue) ∧
      ∃ h, Degree.familyBound (wholeCurveProduct t s) (numericBound (numericField r.α) g h) := by
  obtain ⟨cl,miss,points⟩ := exact_curve_cut t u base _ _ r.cut_ne r.section_ne r.zero
  obtain ⟨I,fi,n,m,g,atlas⟩ := numericFiniteAtlas t _ cl
  letI := fi
  obtain ⟨h,_,_,_,_,_,_,_,_,_,_,bound⟩ := numericAtlasBound (numericField r.α) g
    (numericField_onto r.α r.hf.2) t s ref dim
    ⟨R,‹CommRing R›,‹IsDomain R›,‹Algebra K R›,u,‹IsOpenImmersion u›,r,base,cl,miss,points,atlas⟩
  exact ⟨I,fi,n,m,g,atlas,h,bound⟩
end Q473Plus.Effect.Payload
