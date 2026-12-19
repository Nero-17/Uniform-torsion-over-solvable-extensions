import Q473Plus.Effect.GlobalIndependent
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem power_growth (cover : iSup U = ⊤) {d m : ℕ} (i : J)
    (z : Fin d → X.functionField) (u : X.functionField) (hu : u ≠ 0)
    (can : ∀ k, u * (t k : X.functionField)^m ∈ imageRing π (U k))
    (forms : ∀ k q, u * z q * (t k : X.functionField)^m ∈ imageRing π (U k)) (r : ℕ) :
    letI := baseField π
    let M := linePower D (m*(d*r))
    letI := globalScalars π M
    AlgebraicIndependent K z → FiniteDimensional K Γ(M,⊤) →
      (r+1)^d ≤ Module.finrank K Γ(M,⊤) := by
  letI := baseField π
  let M := linePower D (m*(d*r))
  letI := globalScalars π M
  dsimp only
  intro hz fin
  let y := fun a : Fin d → Fin (r+1) => u^(d*r) * ∏ q, z q ^ (a q).val
  choose s hs using fun a => regular_glue π D U f hp t norm cover (m*(d*r)) (y a)
    (fun k => box_regular (imageRing π (U k)) z u (t k) (can k) (forms k) r a)
  have li : LinearIndependent K s := by
    refine global_independent π M _ (powerTriv D _ (f i) _) (hp i) s
      (fun a => y a * (t i : X.functionField)^(m*(d*r))) (fun a => hs a i) ?_
    have li := box_scaled z hz (u^(d*r)) (pow_ne_zero _ hu) r
    exact li.map' (LinearMap.mulRight K ((t i : X.functionField)^(m*(d*r))))
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_right_cancel₀ (pow_ne_zero _ (t i).ne_zero) h))
  simpa [Fintype.card_fun] using li.fintype_card_le_finrank
end
end Q473Plus.Effect.Payload
