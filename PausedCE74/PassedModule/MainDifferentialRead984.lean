import MainCommonDescent984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainFrameCoordinates984 {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    (a b : M ≃ₗ[R] R) (ω : M) (p q : R) (hp : p ≠ 0)
    (ha : a ω = p) (hb : b ω = q) :
    (∀ x, b x = a x * (q / p)) ∧ b (a.symm 1) = q / p := by
  have eq (x : M) : x = (a x / p) • ω := by
    apply a.injective
    rw [map_smul,ha,smul_eq_mul,div_mul_cancel₀ _ hp]
  have read (x : M) : b x = a x * (q / p) := by
    calc
      b x = b ((a x / p) • ω) := congrArg b (eq x)
      _ = a x * (q / p) := by rw [map_smul,hb,smul_eq_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact ⟨read,by rw [read,a.apply_symm_apply,one_mul]⟩

theorem mainDifferentialRead984 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ)
    {M : Type*} [AddCommGroup M] [Module X.functionField M]
    (triv : Fin F.r → M ≃ₗ[X.functionField] X.functionField) (ω : M) :
    letI := baseField π
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    (∀ j, triv j ω = f j) →
    ∀ i j, triv j ((triv i).symm 1) = f j / f i ∧
      ∀ x, triv j x = triv i x * (f j / f i) := by
  letI := baseField π
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  dsimp only
  intro read i j
  have nz : f i ≠ 0 := (h i ^ (-1 : ℤ) * t i ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  have H := mainFrameCoordinates984 (triv i) (triv j) ω (f i) (f j) nz (read i) (read j)
  exact ⟨H.2,H.1⟩

#print axioms mainDifferentialRead984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
