import MainOverlapRead984
import MainOpenMatch984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainOverlapVanish984 {K L Ω R : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra L R] {m c : ℕ} (z : Fin c → L)
    (E : List (Formula K (Fin m ⊕ Fin c))) (l s i k : Fin m) (x : Fin m → R)
    (van : ∀ p ∈ E.map (specializeGraphParameter z), chartExpression x p = 0)
    (a b d : R) (pos : x l = a ∧ x s = b ∧ x i = 1 ∧ x k = d)
    (test : Query.holds id (sectionGlueParam E l s i k) (algebraMap L Ω ∘ z)) :
    ∀ v : R →ₐ[L] Ω, v a = v b * v d := by
  have check := (sectionGlueParam_spec E l s i k z).mp test
  rw [sectionGlueSingle_spec] at check
  intro v
  let y := fun j => v (x j)
  have aux (ps : List (Formula L (Fin m))) :
      Query.holds id (vanishes ps) y ↔ ∀ q ∈ ps, chartExpression y q = 0 := by
    clear test check van
    induction ps <;> simp_all [vanishes,Query.holds,Test.holds,Formula.poly,expression_aeval]
  have hy : Query.holds id (vanishes (E.map (specializeGraphParameter z))) y := by
    apply (aux _).mpr
    intro p hp
    change chartExpression (fun j => v (x j)) p = 0
    rw [← expression_map v x,van p hp,map_zero]
  obtain ⟨hl,hs,hi,hk⟩ := pos
  have eq := check y hy
  dsimp only [y] at eq
  rw [hl,hs,hi,hk,map_one,mul_one] at eq
  exact eq

theorem mainOverlapCross984 {K L Ω I : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (i j : Fin F.r)
    (W : X.Opens) [Nonempty W] (aff : IsAffineOpen W) (wi : W ≤ F.U i) (wj : W ≤ F.U j)
    {m c : ℕ} (z : Fin c → L) (E : List (Formula K (Fin m ⊕ Fin c))) (p q r s : Fin m)
    (test : Query.holds id (sectionGlueParam E p q r s) (algebraMap L Ω ∘ z)) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    let C := imageRing π W
    ∀ (a : imageRing π (F.U i)) (b : imageRing π (F.U j)) (x : Fin m → C),
      (∀ P ∈ E.map (specializeGraphParameter z), chartExpression x P = 0) →
      (x p : X.functionField) = (b : X.functionField) →
      (x q : X.functionField) = (a : X.functionField) → x r = 1 →
      (x s : X.functionField) = f j / f i →
      (b : X.functionField) * f i = (a : X.functionField) * f j := by
  letI := baseField π
  letI := F.ne
  dsimp only
  intro a b x van hp hq hr hs
  apply (mainOpenMatch984 (Ω := Ω) π g F e i j W aff wi wj a b).mp
  intro u hu
  exact mainOverlapVanish984 z E p q r s x van _ _ _
    ⟨Subtype.ext hp,Subtype.ext hq,hr,Subtype.ext (hs.trans hu.symm)⟩ test

#print axioms mainOverlapCross984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
