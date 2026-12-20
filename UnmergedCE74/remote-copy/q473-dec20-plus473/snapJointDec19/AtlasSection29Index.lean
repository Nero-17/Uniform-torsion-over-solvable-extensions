import AtlasSection25Cover
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200
theorem equationPrincipalIndex29 {L : Type} [Field L] {b r s : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (J : Fin s ↪ Fin b) (n : Fin s → ℕ) (e : Fin r ≃ Σ k, Fin (n k))
    (check : ∀ i, Nonempty ((equationCoordinates H) ⁻¹ᵁ coordOpen i) ↔ i ∈ Set.range J) :
    ∃ (d : Fin s ≃ live (equationCoordinates H))
      (f : Fin r ≃ Σ k : live (equationCoordinates H), Fin (n (d.symm k))),
      (∀ k, (d k).val = J k) ∧
      (∀ j, (f j).1 = d (e j).1) ∧
      ∀ j, (f j).1.val = J (e j).1 := by
  classical
  let q : Fin s → live (equationCoordinates H) :=
    fun k => ⟨J k, (check _).mpr ⟨k,rfl⟩⟩
  have bij : Function.Bijective q := by
    constructor
    · intro i j h
      exact J.injective (congrArg Subtype.val h)
    · intro i
      obtain ⟨k,hk⟩ := (check i.val).mp i.property
      exact ⟨k, Subtype.ext hk⟩
  let d := Equiv.ofBijective q bij
  let w : ∀ k, Fin (n k) ≃ Fin (n (d.symm (d k))) :=
    fun k => finCongr (congrArg n (d.symm_apply_apply k).symm)
  let f : Fin r ≃ Σ k : live (equationCoordinates H), Fin (n (d.symm k)) :=
    e.trans (Equiv.sigmaCongr d w)
  exact ⟨d,f,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
#print axioms equationPrincipalIndex29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
