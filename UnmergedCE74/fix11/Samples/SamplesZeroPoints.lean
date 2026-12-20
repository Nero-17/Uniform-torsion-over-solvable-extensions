import SamplesEmptyPrefixActualBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {a : Ranked K}

theorem Stage.zero_points_base (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    {m : ℕ} (points : Fin m ↪ a.family.points b) :
    (¬ a.family.powers.good s.V points []) ∧
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs m := by
  have bad : ¬ a.family.powers.good s.V points [] := by
    rintro ⟨hh, hit⟩
    have eq : (a.family.powers.tuple points [] hh).val ≫ a.family.powers.q 0 = b := (a.family.powers.tuple points [] hh).property
    exact avoid (a.family.powers.tuple points [] hh).val
      (by rw [← Category.assoc, eq, hb.1]) hit
  exact ⟨bad, s.emptyPrefix_actualBase h hb points bad⟩

theorem Stage.zero_empty_pool (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b) :
    ∃ points : Fin 0 ↪ a.family.points b,
      (¬ a.family.powers.good s.V points []) ∧
      (a.family.powers.basePart s.V).valid b ∧
      (s.actualLabels h (some none)).family.occurs 0 := by
  let points : Fin 0 ↪ a.family.points b :=
    ⟨fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩
  exact ⟨points, s.zero_points_base h avoid hb points⟩

#print axioms Stage.zero_points_base
#print axioms Stage.zero_empty_pool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

