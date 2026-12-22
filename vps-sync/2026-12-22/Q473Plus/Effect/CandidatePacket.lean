import Q473Plus.Effect.ContactBind
import Q473Plus.Effect.PatchReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 3600000 in
theorem candidate_packet [Encodable K] [DecidableEq X.functionField] (g : X ⟶ projective I) (idx : J → live g)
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

    ∀ (x : Fin m → A i) (field : Coeff) (hf : Represents field α)
      (eqs : List (Atlas.Formula K (Fin m))), relations x eqs →
      ∀ full : Algebra.adjoin K (Set.range x) = ⊤,
      let u := padCoordinates _ (liveLookup e (fun q => (d q).val)) (fun q => (H q).2 i)
      let p := (contactPacket A H T α hf.2 b c i x full u).val
      realizesPair A H T α b c i x p.1 ∧
      ∃ (P : ChartSystem j (posCoords A H i b c)) (Q : ChartSystem j (negCoords A H T i c)),
        presentedEmpty π j D g e α x field (equations α hf.2 eqs) p P Q := by
  let := baseField π
  let A := fun k => imageRing π (U k)
  let j := atlasMap π U aff i
  dsimp only
  intro H T hm he ht units x field hf eqs rel full
  let u := padCoordinates _ (liveLookup e (fun q => (d q).val)) (fun q => (H q).2 i)
  let p := contactPacket A H T α hf.2 b c i x full u
  obtain ⟨pair,same,r,coords,code⟩ := p.property
  obtain ⟨P,Q,laws⟩ := atlas_laws π U aff g idx sub t i e d α c D f cover hp norm
    H T hm he ht units x p.val r pair coords same code
  exact ⟨pair,P,Q,hf,field_encodes π j (atlas_base π U aff i) α hf.2 x full eqs rel,
    show p.val.2.2.1 = [] by rw [code],laws⟩
end
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload
open Atlas

variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field S] [Algebra K S] [DecidableEq S] [Fintype J] [Encodable J] {n m l d : ℕ}
    (test : Formula K (Fin n) → Bool) (G : Fin m → FractionPair K n)
    (X : Fin l → FractionPair K n) (Y : J → FractionPair K n)
    (U : Fin d → FractionPair K n) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (b c : ℕ) (j : J) (x : Fin m → A j) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hg : ∀ i, representsFraction v (G i) (x i : S))
    (hx : ∀ i, representsFraction v (X i) ((H i).2 j : S))
    (hy : ∀ i, representsFraction v (Y i) ((T i).2 j : S))


set_option synthInstance.maxSize 3000
def checkCandidatePacket (hit : contactPacketHit test G X Y U b c) (p : Packet) : Bool :=
  decide (Encodable.encode p = Encodable.encode (contactPacketCode test G X Y U α gen b c hit))

include hz hg hx hy in
theorem checkCandidatePacket_exact (u : Fin d → A j)
    (hu : ∀ i, representsFraction v (U i) (u i : S)) :
    ∃ hit : contactPacketHit test G X Y U b c, ∀ p : Packet,
      checkCandidatePacket test G X Y U α gen b c hit p = true ↔
        p = (contactPacket A H T α gen b c j x full u).val := by
  obtain ⟨hit,eq⟩ := contactPacketCode_correct test G X Y U α gen v hz A H T b c j x full hg hx hy u hu
  exact ⟨hit, fun p => by rw [checkCandidatePacket,decide_eq_true_eq,Encodable.encode_injective.eq_iff,eq]⟩
end Q473Plus.Effect.Payload
