import Q473Plus.Effect.PatchReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 1200000 in
theorem atlas_return (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (e : Fin n ≃ I) (d : Fin l ≃ live g) (α : K) (c : ℕ)
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (solver : Input × ℤ →. Cut) (applySolver : onEmptyPatch π D g solver)
    (ext : NormalizedExtension) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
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
    ∀ (field : Coeff) (hf : Represents field α)
      (eqs : List (Atlas.Formula K (Fin m))), relations x eqs →
      Algebra.adjoin K (Set.range x) = ⊤ →
      ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
        returnLaw α (equations α hf.2 eqs) p N out := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let j := atlasMap π U aff i
  dsimp only
  intro H T hm he ht units x p r pair coords same code field hf eqs rel full N
  obtain ⟨P,Q,laws⟩ := atlas_laws π U aff g idx sub t i e d α c D f cover hp norm
    H T hm he ht units x p r pair coords same code
  have base := atlas_base π U aff i
  exact patch_return π A H T i j D g e solver applySolver ext α field hf x eqs rel base
    full p pair P Q ⟨hf,field_encodes π j base α hf.2 x full eqs rel,by rw [code],laws⟩ N
end
end Q473Plus.Effect.Payload
