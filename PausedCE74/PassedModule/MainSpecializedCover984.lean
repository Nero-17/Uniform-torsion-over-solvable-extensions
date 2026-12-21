import MainFrameMatching934
import AtlasSectionPointEval
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

theorem mainSpecializedCover984 {K : Type} [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [FiniteDimensional K L]
    {b n c : ℕ} (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    [IsProper (equationBase H)]
    [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (F : CanonicalFrames934 (equationBase H) (equationCoordinates H))
    (e : ℕ) (he : 0 < e) (z : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Fin F.r → Formula K (Fin n ⊕ Fin c))
    (pt : Query.holds id (sectionPointQuery E (w F.i)) (algebraMap L (AlgebraicClosure K) ∘ z))
    {T : Type} [Field T] (φ : (equationTarget H).functionField →+* T) :
    letI := F.ne
    letI := baseField (equationBase H)
    let A := fun j => imageRing (equationBase H) (F.U j)
    let h := fun j => pivots (equationCoordinates H) (F.idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let fac := chartFactor h t (-1,e)
    ∀ (x : ∀ j, Fin n → A j), Algebra.adjoin L (Set.range (x F.i)) = ⊤ →
      relations (x F.i) (E.map (specializeGraphParameter z)) →
      let a := fun j => chartExpression (fun l => (A j).val (x j l))
        (specializeGraphParameter z (w j))
      (∀ j, φ (a j) * φ (fac F.i) = φ (a F.i) * φ (fac j)) →
      RegularCanonicalCover934 (equationBase H) (equationCoordinates H) ∧
        ∀ dim, NegativeSectionProof (equationBase H) dim := by
  letI := F.ne
  letI := baseField (equationBase H)
  dsimp only
  let A := fun j => imageRing (equationBase H) (F.U j)
  intro x full rel cross
  let a : ∀ j, A j := fun j => chartExpression (x j) (specializeGraphParameter z (w j))
  obtain ⟨v,hv⟩ := sectionPointEval z E (w F.i) (x F.i) full rel pt
  have nz : (a F.i : (equationTarget H).functionField) ≠ 0 := by
    intro hz
    have ha : a F.i = 0 := Subtype.ext hz
    change v (a F.i) ≠ 0 at hv
    exact hv (by rw [ha,map_zero])
  have reg : frameRegular934 (equationBase H) (equationCoordinates H) F e := by
    refine frameRegularOfMatching934 (equationBase H) (equationCoordinates H) F e a nz ?_
    intro j
    have aval (k : Fin F.r) : (a k : (equationTarget H).functionField) =
        chartExpression (fun l => (A k).val (x k l)) (specializeGraphParameter z (w k)) := by
      change (A k).val (chartExpression (x k) (specializeGraphParameter z (w k))) = _
      rw [expression_map (A k).val (x k)]
    apply φ.injective
    rw [map_mul,map_mul,aval j,aval F.i]
    exact cross j
  have C : RegularCanonicalCover934 (equationBase H) (equationCoordinates H) :=
    .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩
  exact ⟨C,fun dim => C.negative dim⟩

#print axioms mainSpecializedCover984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
