import AtlasSectionFrameSpan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200
theorem differential_local19 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (can : fixedCanonical π D)
    (r : ℕ) (dim : topologicalKrullDim X = r) :
    ∃ (M : X.Modules) (a : AlternatingSections M D r),
      (∀ (N : X.Modules) (b : AlternatingSections M N r),
        ∃! h : D ⟶ N, ∀ U v, h.app U (a.value U v) = b.value U v) ∧
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (s : Fin r → Γ(M,U)),
        (∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin r) (X.presheaf.stalk y) (stalkSpace M y),
          ∀ i, b i = M.presheaf.germ U y hy (s i)) ∧
        ∃ hp : genericPoint X ∈ U,
          ∃ b : Module.Basis (Fin r) X.functionField (stalkSpace M (genericPoint X)),
            ∀ i, b i = M.presheaf.germ U _ hp (s i) := by
  obtain ⟨_,n,M,dim',_,localBasis,a,univ⟩ := can
  have eq : n = r := by exact_mod_cast dim'.symm.trans dim
  subst n
  refine ⟨M,a,univ,?_⟩
  intro x
  obtain ⟨U,hx,s,hs⟩ := localBasis x
  have hp : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (show Nonempty U from ⟨⟨x,hx⟩⟩))
  exact ⟨U,hx,s,hs,hp,hs _ hp⟩
#print axioms differential_local19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
