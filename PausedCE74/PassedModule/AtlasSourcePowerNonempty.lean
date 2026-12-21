import AtlasSourcePowerOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K]
theorem sourcePowerDiagonal (F : GeometricFamily K) (n : ℕ) :
    ∃ d : F.X ⟶ F.powers.W n, d ≫ F.powers.q n = F.π := by
  induction n with
  | zero =>
    refine ⟨F.π, ?_⟩
    change F.π ≫ 𝟙 F.B = F.π
    simp
  | succ n ih =>
    obtain ⟨d,hd⟩ := ih
    have e : d ≫ F.powers.q n = 𝟙 F.X ≫ F.π := by simp [hd]
    refine ⟨pullback.lift d (𝟙 F.X) e, ?_⟩
    change pullback.lift d (𝟙 F.X) e ≫ pullback.fst (F.powers.q n) F.π ≫ F.powers.q n = F.π
    rw [← Category.assoc, pullback.lift_fst, hd]

theorem sourcePowerNonempty (F : GeometricFamily K) [Nonempty F.X] (n : ℕ)
    {L : Type} [Field L] (g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
    Nonempty ↥(pullback (F.powers.q n ≫ F.t) g) := by
  obtain ⟨d,_⟩ := sourcePowerDiagonal F n
  have ne : Nonempty (F.powers.W n) := Nonempty.map d inferInstance
  have sg : Surjective g := by
    constructor
    intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of L)))
    exact ⟨x, Subsingleton.elim _ _⟩
  obtain ⟨y, _⟩ := (pullback.fst (F.powers.q n ≫ F.t) g).surjective (Classical.choice ne)
  exact ⟨y⟩
#print axioms sourcePowerNonempty
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
