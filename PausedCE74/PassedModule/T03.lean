import E10ThreeAction

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

theorem t03_frame_kernel {G V W : Type*} [Group G]
    (ρ : G →* Equiv.Perm V) (frame : W ≃ V) (change : Equiv.Perm W)
    (σ : G) :
    (∀ w, ρ σ (frame (change w)) = frame (change w)) ↔ σ ∈ ρ.ker := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro fixed
    apply Equiv.ext
    intro v
    obtain ⟨w, rfl⟩ := (change.trans frame).surjective v
    exact fixed w
  · intro trivialAction w
    rw [trivialAction]
    rfl

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

include h in
theorem t03_changed_frame_congruence (σ : Field.absoluteGaloisGroup K) :
    letI := threeModule ↥(primary 3 A.Points)
    ∀ {W : Type} (frame : W ≃ _) (change : Equiv.Perm W),
      (∀ w, geometricThreeRep A σ (frame (change w)) = frame (change w)) ↔
        ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
          primaryThreeIntRep A σ x - x = (3 : ℕ) • y := by
  letI := threeModule ↥(primary 3 A.Points)
  intro W frame change
  refine Iff.trans ?_ (e10_three_kernel A h σ)
  constructor
  · intro fixed t
    obtain ⟨w, rfl⟩ := (change.trans frame).surjective t
    exact fixed w
  · intro fixed w
    exact fixed _

end Q473Plus.Cad.Fiber7
