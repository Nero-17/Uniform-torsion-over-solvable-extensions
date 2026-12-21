import Q473StrataSmoothSlice92

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem selectedSliceDrop92 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [LocallyOfFinitePresentation a.family.π]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus)
    (i : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred})
    (n : ℕ) (bound : topologicalKrullDim ↥a.family.B ≤ n) :
    ∃ (U : a.family.X.Opens) (D : a.family.B.Opens), D ≤ parent ∧
      genericPoint a.family.B ∈ D ∧ Smooth (pullback.fst D.ι (U.ι ≫ a.family.π)) ∧
      topologicalKrullDim ↥((D : Set a.family.B)ᶜ) < n ∧
      pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
        i.val.property.1.genericPoint ∈ U ∧
      (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((U : Set a.family.X) ∩ a.family.π ⁻¹' (D : Set a.family.B)) ⊆ i.val.val ∧
      ∀ x : a.family.X, a.family.π x ∈ parent →
        (x ∈ U ∧ a.family.π x ∈ D) ∨ (x ∉ U ∧ a.family.π x ∈ D) ∨
          a.family.π x ∈ (D : Set a.family.B)ᶜ := by
  obtain ⟨V,W,hm,sub,sm,live,inside,_⟩ := shrinkAtlasLocal90 a ha parent mem d hit
  obtain ⟨D,hD,mD,smD,drop,_⟩ := smoothSliceDrop92 a ha (V i) (sm i) W hm n bound
  refine ⟨V i,D,hD.trans sub,mD,smD,drop,(live i).1,?_,?_⟩
  · intro y hy
    exact inside i ⟨hy.1,hD hy.2⟩
  · intro x _
    by_cases hd : a.family.π x ∈ D
    · by_cases hv : x ∈ V i
      · exact Or.inl ⟨hv,hd⟩
      · exact Or.inr (Or.inl ⟨hv,hd⟩)
    · exact Or.inr (Or.inr hd)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
