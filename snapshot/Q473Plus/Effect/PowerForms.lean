import Q473Plus.Effect.PowerRegular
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
theorem power_forms {d m : ℕ} (i : J) (s : Γ(linePower D m,⊤))
    (w : Fin d → Γ(linePower D m,⊤))
    (a : Γ(X,U i)) (b : Fin d → Γ(X,U i)) (nz : a ≠ 0)
    (ha : (linePower D m).presheaf.map (homOfLE le_top).op s =
      a • frameOfIso _ _ (powerTriv D _ (f i) m))
    (hb : ∀ q, (linePower D m).presheaf.map (homOfLE le_top).op (w q) =
      b q • frameOfIso _ _ (powerTriv D _ (f i) m)) :
    letI := baseField π
    let z := fun q => X.germToFunctionField (U i) (b q) / (X.germToFunctionField (U i) a : X.functionField)
    let u := (X.germToFunctionField (U i) a : X.functionField) / (t i : X.functionField)^m
    u ≠ 0 ∧ (∀ k, u * (t k : X.functionField)^m ∈ imageRing π (U k)) ∧
      ∀ k q, u * z q * (t k : X.functionField)^m ∈ imageRing π (U k) := by
  letI := baseField π
  have hn : (X.germToFunctionField (U i) a : X.functionField) ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective (U i))).mpr nz
  refine ⟨div_ne_zero hn (pow_ne_zero m (t i).ne_zero),
    power_regular π D U f hp t norm m s i a ha,?_⟩
  intro k q
  have eq (x y r : X.functionField) (hx : x ≠ 0) : x / r * (y / x) = y / r := by
    rw [div_mul_div_comm,mul_comm r x,mul_div_mul_left _ _ hx]
  dsimp only
  rw [eq _ _ _ hn]
  exact power_regular π D U f hp t norm m (w q) i (b q) (hb q) k
end
end Q473Plus.Effect.Payload
