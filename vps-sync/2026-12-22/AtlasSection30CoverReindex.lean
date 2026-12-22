import AtlasSection29Index
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200

theorem equationPrincipalCoverReindex30 {L M : Type} [Field L] [Field M] {b r s : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (G : Fin b → List (Formula M (Fin b))) [IsIntegral (equationTarget G)]
    (J : Fin s ↪ Fin b) (n : Fin s → ℕ) (e : Fin r ≃ Σ k, Fin (n k))
    (checkH : ∀ i, Nonempty ((equationCoordinates H) ⁻¹ᵁ coordOpen i) ↔ i ∈ Set.range J)
    (checkG : ∀ i, Nonempty ((equationCoordinates G) ⁻¹ᵁ coordOpen i) ↔ i ∈ Set.range J) :
    ∃ (d : Fin s ≃ live (equationCoordinates H))
      (f : Fin r ≃ Σ k : live (equationCoordinates H), Fin (n (d.symm k)))
      (d' : Fin s ≃ live (equationCoordinates G))
      (f' : Fin r ≃ Σ k : live (equationCoordinates G), Fin (n (d'.symm k))),
      (∀ k, (d k).val = J k) ∧
      (∀ k, (d' k).val = J k) ∧
      (∀ j, (f j).1 = d (e j).1) ∧
      (∀ j, (f' j).1 = d' (e j).1) ∧
      (∀ j, (f j).1.val = J (e j).1) ∧
      (∀ j, (f' j).1.val = J (e j).1) ∧
      (∀ j, (f j).1.val = (f' j).1.val) ∧
      (∀ j, (f j).2.val = (e j).2.val) ∧
      (∀ j, (f' j).2.val = (e j).2.val) ∧
      ∀ j, (f j).2.val = (f' j).2.val := by
  obtain ⟨d, _, hd, _⟩ := equationPrincipalIndex29 H J n e checkH
  obtain ⟨d', _, hd', _⟩ := equationPrincipalIndex29 G J n e checkG
  let w : ∀ k, Fin (n k) ≃ Fin (n (d.symm (d k))) :=
    fun k => finCongr (congrArg n (d.symm_apply_apply k).symm)
  let w' : ∀ k, Fin (n k) ≃ Fin (n (d'.symm (d' k))) :=
    fun k => finCongr (congrArg n (d'.symm_apply_apply k).symm)
  exact ⟨d, e.trans (Equiv.sigmaCongr d w), d', e.trans (Equiv.sigmaCongr d' w'),
    hd, hd', fun _ => rfl, fun _ => rfl, fun j => hd (e j).1, fun j => hd' (e j).1,
    fun j => (hd (e j).1).trans (hd' (e j).1).symm, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩
#print axioms equationPrincipalCoverReindex30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
