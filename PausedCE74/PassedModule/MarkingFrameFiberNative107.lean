import MarkingDiagonalOrbitNative104
import MarkingRelativeNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_frame_fiber107 [Fintype (V ≃ₗ[ZMod 3] W)]
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p : V ≃ₗ[ZMod 3] W) :
    {y : MarkingPair104 V W Ω |
      finiteMoments94 a p (a p) = finiteMoments94 a y.1 y.2} =
      Set.range (fun r => (r,a r)) := by
  ext y
  change finiteMoments94 a p (a p) = finiteMoments94 a y.1 y.2 ↔
    ∃ r, (r,a r) = y
  constructor
  · intro h
    obtain ⟨u,hu,_⟩ := (diagonal_fiber104 a shift (p,a p) y).mp h
    refine ⟨markingRight90 p u, ?_⟩
    rw [shift]
    exact hu
  · rintro ⟨r,rfl⟩
    have hr : markingRight90 p (markingRelative93 p r) = r := by
      ext x
      exact p.apply_symm_apply (r x)
    apply (diagonal_fiber104 a shift (p,a p) (r,a r)).mpr
    have he : diagonal104 (p,a p) (markingRelative93 p r) = (r,a r) :=
      Prod.ext hr ((shift _ _).symm.trans (congrArg a hr))
    exact ⟨_,he,fun t ht => (diagonal_laws104 (p,a p) t _).2.2 (ht.trans he.symm)⟩

#print axioms marking_frame_fiber107
end Q473Plus.Lie.Grid.Model
