import Q473Plus.Effect.CoefficientOverlap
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
theorem power_regular (m : ℕ) (s : Γ(linePower D m,⊤)) (i : J)
    (a : Γ(X,U i)) (ha : (linePower D m).presheaf.map (homOfLE le_top).op s =
      a • frameOfIso _ _ (powerTriv D _ (f i) m)) (k : J) :
    letI := baseField π
    (X.germToFunctionField (U i) a / (t i : X.functionField)^m) *
      (t k : X.functionField)^m ∈ imageRing π (U k) := by
  letI := baseField π
  let M := linePower D m
  let F := fun j => powerTriv D _ (f j) m
  choose c hc using fun j => local_coefficient M (U j) (F j) s
  have hi : c i = a := by
    apply frame_unique M _ (F i) le_rfl
    rw [show homOfLE (le_refl (U i)) = 𝟙 _ from rfl,op_id,M.presheaf.map_id]
    exact (hc i).symm.trans ha
  obtain ⟨b,hb,tr⟩ := scaled_transition D U f (genericPoint X) hp
    (RingEquiv.refl X.functionField) (fun j => (t j : X.functionField)) norm i k
  have eq := coefficient_germ M U F _ hp s c hc i k _ (power_transition D U f i k b tr m)
  rw [hi,map_pow] at eq
  let r : X.functionField := X.presheaf.germ (U i ⊓ U k) _ ⟨hp i,hp k⟩ b
  change r * (t i : X.functionField) = (t k : X.functionField) at hb
  refine ⟨c k,?_⟩
  change X.presheaf.germ _ _ (hp k) (c k) = (X.presheaf.germ _ _ (hp i) a : X.functionField) / _ * _
  rw [← eq,← hb,mul_pow,mul_comm (r ^ m),← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero m (t i).ne_zero)]
end
end Q473Plus.Effect.Payload
