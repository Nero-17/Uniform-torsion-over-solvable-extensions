import Q473Plus.Effect.RegularPowerFrame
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
theorem projective_of_charts (j₀ : J) {n : ℕ} (hn : 0 < n) (big : ratioDimension π D = n) :
    letI := baseField π
    ∀ (_ : Algebra.trdeg K X.functionField = n)
      (b : Basis (Fin n) X.functionField (KaehlerDifferential K X.functionField))
      {r s : ℕ} (x : Fin r → X.functionField) (_ : ∃ i, x i ≠ 0)
      (u v : Fin r → Fin s → X.functionField)
      (_ : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
      (_ : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin K (Set.range fun l => x l / x i) ∧
        v i j ∈ Algebra.adjoin K (Set.range fun l => x l / x i)),
      (∀ i j, x i ≠ 0 → v i j ≠ 0 →
        ∃ (a : J) (z : Fin n → X.functionField),
          imageRing π (U a) ≤ Algebra.adjoin K (insert (v i j)⁻¹ (Set.range fun l => x l / x i)) ∧
          (∀ l, z l ∈ imageRing π (U a)) ∧
          (t a : X.functionField) * b.det (fun h => KaehlerDifferential.D K X.functionField (z h)) = 1) →
      ProjectiveSections K X.functionField := by
  letI := baseField π
  intro tr b r s x hx u v cover reg charts
  choose e he using regular_power_frame π D U f hp t norm j₀
  refine projective_of_ratio_dimension π D (U j₀) (hp j₀) (f j₀) hn big tr e b x hx u v cover reg ?_
  intro i j hi hj
  obtain ⟨a,z,inc,hz,det⟩ := charts i j hi hj
  refine ⟨z,fun l => inc (hz l),?_⟩
  intro m _ w
  refine ⟨_,inc (he m w a),?_⟩
  rw [mul_assoc,← mul_pow,det,one_pow,mul_one]
end Q473Plus.Effect.Payload
