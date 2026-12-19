import Q473Plus.Effect.ValuativeSystem
import Q473Plus.Effect.RegularPowerFrame
open UniformBombieriLang.BirationalTypes
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module Q473Plus.Effect.Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [CharZero K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem general_of_charts (j₀ : J) {n : ℕ} (hn : 0 < n) (big : ratioDimension π D = n) :
    letI := baseField π
    ∀ (_ : (⊤ : IntermediateField K X.functionField).FG) (_ : Algebra.trdeg K X.functionField = n)
      (b : Basis (Fin n) X.functionField (KaehlerDifferential K X.functionField))
      (_ : ∀ a, ∃ z : Fin n → X.functionField, (∀ l, z l ∈ imageRing π (U a)) ∧
        (t a : X.functionField) * b.det (fun h => KaehlerDifferential.D K X.functionField (z h)) = 1),
      (∀ O : ValuationSubring X.functionField, (∀ c : K, algebraMap K X.functionField c ∈ O) →
        ∃ a, ∀ y ∈ imageRing π (U a), y ∈ O) → GeneralType K X.functionField := by
  letI := baseField π
  intro fg tr b charts center
  choose e he using regular_power_frame π D U f hp t norm j₀
  obtain ⟨m,hm,hd⟩ := full_of_sup π D hn big
  obtain ⟨d,mem,ne,eq⟩ := full_pluri_ratios (linePower D m) (e m) π (U j₀) (hp j₀)
    (powerTriv D _ (f j₀) m) hn hd
  refine general_of_system fg tr hm _ d mem ne eq b ?_
  intro O _ hc
  obtain ⟨a,inc⟩ := center O hc
  obtain ⟨z,hz,det⟩ := charts a
  refine ⟨fun i => ⟨z i,inc _ (hz i)⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  refine ⟨⟨_,inc _ (he m s a)⟩,?_⟩
  rw [mul_assoc,← mul_pow,det,one_pow,mul_one]
  rfl
end Q473Plus.Effect.Payload
