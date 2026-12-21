import SamplesEmptyPrefixActualBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.zeroBaseFixed (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    {m : ℕ} (points : Fin m ↪ a.family.points b)
    (bad : ¬ a.family.powers.good s.V points []) :
    ∃ zero : Fin 0 ↪ a.family.points b,
      (¬ a.family.powers.good s.V zero []) ∧
      (a.family.powers.basePart s.V).valid b ∧
      (s.actualLabels h (some none)).family.occurs 0 ∧
      (s.actualLabels h (some none)).family.occurs m := by
  let zero : Fin 0 ↪ a.family.points b :=
    ⟨fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩
  have badZero : ¬ a.family.powers.good s.V zero [] := by
    rintro ⟨hz, hit⟩
    apply bad
    refine ⟨by simp, ?_⟩
    rw [Payload.GeometricFamily.Tower.tuple] at hit ⊢
    exact hit
  obtain ⟨vb, occ⟩ := s.emptyPrefix_actualBase h hb points bad
  exact ⟨zero, badZero, vb, (s.emptyPrefix_actualBase h hb zero badZero).2, occ⟩

theorem Stage.zeroLevel_emptyBase (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    (empty : (a.family.powers.basePart s.V).base = ∅) :
    ∀ m, ¬ a.family.occurs m := by
  rintro m ⟨b, hb, ⟨points⟩⟩
  have bad : ¬ a.family.powers.good s.V points [] := by
    rintro ⟨hh, hit⟩
    have eq : (a.family.powers.tuple points [] hh).val ≫ a.family.powers.q 0 = b := (a.family.powers.tuple points [] hh).property
    exact avoid (a.family.powers.tuple points [] hh).val
      (by rw [← Category.assoc, eq, hb.1]) hit
  obtain ⟨_, _, vb, _, _⟩ := s.zeroBaseFixed h hb points bad
  have mem : b (IsLocalRing.closedPoint K) ∈ (a.family.powers.basePart s.V).base := vb.2
  rw [empty] at mem
  exact mem

#print axioms Stage.zeroBaseFixed
#print axioms Stage.zeroLevel_emptyBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

