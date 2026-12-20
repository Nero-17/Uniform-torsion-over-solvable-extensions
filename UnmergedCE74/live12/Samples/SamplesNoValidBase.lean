import SamplesZeroPoints

namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem occurs_zero_iff_valid_base (F : GeometricFamily K) :
    F.occurs 0 ↔ ∃ b : Spec (CommRingCat.of K) ⟶ F.B, F.valid b := by
  constructor
  · rintro ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    let points : Fin 0 ↪ F.points b :=
      ⟨fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩
    exact ⟨b, hb, ⟨points⟩⟩

theorem no_valid_base_no_occurs (F : GeometricFamily K)
    (empty : ∀ b : Spec (CommRingCat.of K) ⟶ F.B, ¬ F.valid b)
    (k : ℕ) : ¬ F.occurs k := by
  rintro ⟨b, hb, _⟩
  exact empty b hb

namespace Ranked.ChildTags
variable {a : Ranked K}

theorem Stage.zero_actual_empty_contradiction (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    (empty : ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some none)).family.B,
      ¬ (s.actualLabels h (some none)).family.valid b)
    (k : ℕ) : ¬ a.family.occurs k := by
  rintro ⟨b, hb, ⟨points⟩⟩
  have actual := (s.zero_points_base h avoid hb points).2.2
  exact no_valid_base_no_occurs _ empty k actual

#print axioms Stage.zero_actual_empty_contradiction
end Ranked.ChildTags
end Q473Plus.Effect.Payload.GeometricFamily
