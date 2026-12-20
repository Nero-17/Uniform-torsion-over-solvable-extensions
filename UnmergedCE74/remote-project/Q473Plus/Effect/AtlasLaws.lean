import Q473Plus.Effect.GeneratorLaw
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 650000 in
theorem atlas_laws (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (e : Fin n ≃ I) (d : Fin l ≃ live g) (α : K) (c : ℕ)
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let j := atlasMap π U aff i
    let h := fun k => pivots g (idx k)
    ∀ (H : Fin l → X.functionField × (∀ k, A k)) (T : J → X.functionField × (∀ k, A k)),
    (∀ q, H q ∈ tupleSpace A h t (1,0)) →
    (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) →
    (∀ k, T k ∈ tupleSpace A h t (b,-1)) → (∀ k, IsUnit ((T k).2 k)) →
    ∀ (x : Fin m → A i) (p : Packet) (r : Recipe),
    realizesPair A H T α b c i x p.1 →
    realizesCoordinates A α i x (padCoordinates _ (liveLookup e (fun q => (d q).val))
      (fun q => (H q).2 i)) r →
    p.2.1 = p.1 → p.2.2 = ([],true,[(r,[oneEquation])]) →
    ∃ (P : ChartSystem j (posCoords A H i b c)) (Q : ChartSystem j (negCoords A H T i c)),
      Nonempty (tensorLine ((Scheme.Modules.pullback (𝟙 X)).obj D) Q.M ≅ P.M) ∧
      isLineModule P.M ∧ isLineModule Q.M ∧
      (∀ z : X, ∃ k, spansAt P.M (P.s k) z trivial) ∧
      (∀ z : X, ∃ k, spansAt Q.M (Q.s k) z trivial) ∧
      (generatorLaw π j P α x p.1.1 ∧ generatorLaw π j Q α x p.1.2) ∧
      (generatorLaw π j P α x p.2.1.1 ∧ generatorLaw π j Q α x p.2.1.2) ∧
      contactLaw π j g e α x p.2.2 := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let j := atlasMap π U aff i
  dsimp only
  intro H T hm he ht units x p r pair coords same code
  obtain ⟨P,Q,iso,lp,lq,sp,sq,recipes⟩ :=
    atlas_packet π U aff g idx sub t i e d α c D f cover hp norm H T hm he ht units x p r pair coords
  have laws := pair_law π A H T i j (atlas_base π U aff i) α x p.1 pair P Q
  refine ⟨P,Q,identity_presentation D P.M Q.M iso,lp,lq,sp,sq,laws,by rw [same];exact laws,?_⟩
  rw [code]
  refine ⟨rfl,r,[oneEquation],rfl,?_,one_value α n⟩
  apply field_contact π j (atlas_base π U aff i)
  intro F _ _ v
  exact ⟨(recipes F v).1,(recipes F v).2.1⟩
end
end Q473Plus.Effect.Payload
