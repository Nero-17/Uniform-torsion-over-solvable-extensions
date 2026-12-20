import AtlasSectionFrameSpan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4200

theorem frame_compare19 {X : Scheme.{0}} [IsIntegral X] {J : Type}
    (U : J → X.Opens) (D : X.Modules)
    (f : ∀ j, SheafOfModules.over D (U j) ≅ SheafOfModules.unit _)
    (hp : ∀ j, genericPoint X ∈ U j) (i : J)
    (h t t' : J → X.functionFieldˣ)
    (hne : D.presheaf.germ _ _ (hp i) (frameOfIso D (U i) (f i)) ≠ 0)
    (ht : ∀ j k, chartFactor h t (0,1) j • D.presheaf.germ _ _ (hp j)
      (frameOfIso D (U j) (f j)) = chartFactor h t (0,1) k •
      D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))
    (ht' : ∀ j k, chartFactor h t' (0,1) j • D.presheaf.germ _ _ (hp j)
      (frameOfIso D (U j) (f j)) = chartFactor h t' (0,1) k •
      D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k))) :
    ∀ j, t' j = (t' i / t i) * t j := by
  intro j
  have a := ht i j
  have b := ht' i j
  simp [chartFactor] at a b
  have eq : ((t' j : X.functionField) * (t i : X.functionField)) •
      D.presheaf.germ _ _ (hp i) (frameOfIso D (U i) (f i)) =
      ((t j : X.functionField) * (t' i : X.functionField)) •
      D.presheaf.germ _ _ (hp i) (frameOfIso D (U i) (f i)) := by
    rw [mul_smul, mul_smul, a, b, smul_comm]
  have he : t' j * t i = t j * t' i := by
    apply Units.ext
    exact (smul_left_injective X.functionField hne) eq
  calc
    t' j = (t' j * t i) / t i := (mul_div_cancel_right _ _).symm
    _ = (t' i / t i) * t j := by rw [he, mul_comm (t j), div_mul_eq_mul_div]

theorem negative_cross_compare19 {S J : Type} [Field S] (h t t' : J → Sˣ)
    (c : Sˣ) (hc : ∀ j, t' j = c * t j) (e : ℕ) (a : J → S) (i : J)
    (hm : ∀ j, a j * chartFactor h t (-1,e) i = a i * chartFactor h t (-1,e) j) :
    ∀ j, a j * chartFactor h t' (-1,e) i = a i * chartFactor h t' (-1,e) j := by
  have fac (j : J) : chartFactor h t' (-1,e) j =
      chartFactor h t (-1,e) j * ((c ^ e : Sˣ) : S) := by
    unfold chartFactor
    rw [hc]
    simp only [zpow_natCast, mul_pow, Units.val_mul]
    ring
  intro j
  rw [fac i, fac j, ← mul_assoc, ← mul_assoc, hm j]

#print axioms frame_compare19
#print axioms negative_cross_compare19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
