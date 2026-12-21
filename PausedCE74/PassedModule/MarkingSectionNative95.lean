import MarkingFiniteOrbitNative94
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_section95
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (b p : V ≃ₗ[ZMod 3] W) (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) :
    ∃! w, finiteMoments94 a p v = finiteMoments94 a b w := by
  let u := markingRelative93 p b
  have h : markingRight90 p u = b := by
    ext x
    exact p.apply_symm_apply (b x)
  refine ⟨shiftFree91 v u,(finite_orbit94 a shift _ _ _ _).mpr ⟨u,h,rfl⟩,?_⟩
  intro w hw
  obtain ⟨t,ht,he⟩ := (finite_orbit94 a shift _ _ _ _).mp hw
  have hu : t = u := by
    have eq := congrArg (markingCoordinates90 b) (ht.trans h.symm)
    rw [marking_right_coordinates90,marking_right_coordinates90] at eq
    exact mul_left_cancel eq
  exact he.symm.trans (congrArg (shiftFree91 v) hu)

#print axioms marking_section95
end Q473Plus.Lie.Grid.Model
