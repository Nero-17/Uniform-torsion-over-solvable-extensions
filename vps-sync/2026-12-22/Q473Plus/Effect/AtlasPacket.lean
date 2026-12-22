import Q473Plus.Effect.PaddedChartEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 650000 in
theorem atlas_packet (g : X ⟶ projective I) (idx : J → live g)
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
    ∃ (P : ChartSystem j (posCoords A H i b c)) (Q : ChartSystem j (negCoords A H T i c)),
      Nonempty (tensorLine D Q.M ≅ P.M) ∧ isLineModule P.M ∧ isLineModule Q.M ∧
      (∀ z : X, ∃ k, spansAt P.M (P.s k) z trivial) ∧
      (∀ z : X, ∃ k, spansAt Q.M (Q.s k) z trivial) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (v : A i →ₐ[K] L),
      let xs := List.ofFn fun a => v (x a)
      let β := algebraMap K L α
      let y := chartPoint j v
      (recipeEval β xs r).Nonempty ∧
      (∀ ys ∈ recipeEval β xs r, ∃ w : Fin n → L, hasCoordinates (y ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys) ∧
      recipeEval β xs p.1.1 ⊆ fibreLists (L := L) (sheafFibre P.M y P.s).s ∧
      recipeEval β xs p.1.2 ⊆ fibreLists (L := L) (sheafFibre Q.M y Q.s).s := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let j := atlasMap π U aff i
  let h := fun k => pivots g (idx k)
  dsimp only
  intro H T hm he ht units x p r pair coords
  have pivot : ∀ k, ∃ q, (H q).1 = (h k : X.functionField)⁻¹ := by
    intro k
    exact ⟨d.symm (idx k),by rw [he,d.apply_symm_apply]⟩
  obtain ⟨P,Q,iso,lineP,lineQ,sp, sq⟩ :=
    atlas_presentation π U aff h t D f cover hp norm i c H T hm ht pivot units
  refine ⟨P,Q,iso,lineP,lineQ,sp,sq,?_⟩
  intro L _ _ v
  have contact := atlas_contact π U aff g idx sub t i e d α H hm he x r coords L v
  exact ⟨contact.1,contact.2,sheaf_recipe A H T i j α x p.1 pair P Q v⟩
end
end Q473Plus.Effect.Payload
