import Q473Plus.Effect.AtlasRatio
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n m : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

theorem atlas_contact (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (e : Fin n ≃ I) (d : Fin l ≃ live g) (α : K) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let j := atlasMap π U aff i
    ∀ H : Fin l → X.functionField × (∀ k, A k),
    (∀ q, H q ∈ tupleSpace A (fun k => pivots g (idx k)) t (1,0)) →
    (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) →
    ∀ (x : Fin m → A i) (r : Recipe),
    (∀ (L : Type) [Field L] [Algebra K L], ∀ v : A i →ₐ[K] L,
      recipeEval (algebraMap K L α) (List.ofFn fun a => v (x a)) r =
        {List.ofFn fun a => v (padCoordinates (A i) (liveLookup e (fun q => (d q).val))
          (fun q => (H q).2 i) a)}) →
    ∀ (L : Type) [Field L] [Algebra K L] (v : A i →ₐ[K] L),
    let outputs := recipeEval (algebraMap K L α) (List.ofFn fun a => v (x a)) r
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ w : Fin n → L,
      hasCoordinates (chartPoint j v ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let j := atlasMap π U aff i
  dsimp only
  intro H hm he x r hr L _ _ v
  have hv : ⊤ ≤ j ⁻¹ᵁ projectiveOpen g (idx i) :=
    (j.preimage_image_eq ⊤).ge.trans (j.preimage_mono ((atlas_range π U aff i).le.trans (sub i)))
  refine contact_coordinates (A i) α x g j (idx i) hv e _ ?_ r hr L v
  exact pad_correct g e d _ (lookup_found e (fun q => (d q).val)) (lookup_missing g e d)
    (A i) j _ hv _ (fun q => atlas_ratio π U aff g idx sub t i _ hv (H q) (hm q) (he q))
end Q473Plus.Effect.Payload
