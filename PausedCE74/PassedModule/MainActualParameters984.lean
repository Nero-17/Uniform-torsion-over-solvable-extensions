import MainSharedParameters984
import MainFourWitness984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainAffineImageFinite984 {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType π]
    (V : X.Opens) [Nonempty V] (aff : IsAffineOpen V) :
    letI := baseField π
    Algebra.FiniteType L (imageRing π V) := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  letI : Algebra.FiniteType L Γ(X,V) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) aff le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of L)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  exact Algebra.FiniteType.of_surjective (imageEquiv π V).toAlgHom (imageEquiv π V).surjective

theorem mainActualParameters984 {K : Type} [Field K] [Algebra K ℂ] {c b : ℕ}
    (z : Fin c → ℂ) {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [IsProper π]
    (refs : SchemeCitations) (dim : ℕ) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim) :
    ∃ (F : CanonicalFrames934 π g) (e : ℕ), 0 < e ∧ (∀ j, IsAffineOpen (F.U j)) ∧
      letI := F.ne
      letI := baseField π
      let h := fun j => pivots g (F.idx j)
      let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
      let A := fun j => imageRing π (F.U j)
      ∃ (n d : ℕ) (u : Fin d → ℂ) (x : ∀ j, Fin (n+1) → A j)
        (E : Fin F.r → List (Formula K (Fin (n+1) ⊕ Fin (c+d)))),
        let y := Fin.append z u
        y ∘ Fin.castAdd d = z ∧
        (∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤) ∧
        (∀ j, relations (x j) ((E j).map (specializeGraphParameter y))) ∧
        Query.holds id (sectionPointQuery (E F.i) (.var (.inl 0))) y ∧
        ∀ j, (x j 0 : X.functionField) * chartFactor h t (-1,e) F.i =
          (x F.i 0 : X.functionField) * chartFactor h t (-1,e) j := by
  classical
  obtain ⟨_,F,e,he,aff,a,inv,unit,tests⟩ := mainFourWitness984 (K := K) z π g refs dim hd dimension general
  letI := F.ne
  letI := baseField π
  let A := fun j => imageRing π (F.U j)
  letI : ∀ j, Algebra.FiniteType ℂ (A j) := fun j => mainAffineImageFinite984 π _ (aff j)
  have nz : a F.i ≠ 0 := by
    intro hz
    rw [hz] at unit
    change (0 : X.functionField) * inv = 1 at unit
    exact zero_ne_one ((zero_mul inv).symm.trans unit)
  obtain ⟨n,d,u,x,E,left,full,rel,first,pt⟩ := mainSharedParameters984 (K := K) z A a F.i nz
  refine ⟨F,e,he,aff,n,d,u,x,E,left,full,rel,pt,?_⟩
  intro j
  obtain ⟨w,hw,h0,h1,h2,h3⟩ := tests j
  have cross := (sectionFour19_iff z w).mp hw
  rw [h0,h1,h2,h3] at cross
  rw [first j,first F.i]
  exact cross

#print axioms mainActualParameters984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
