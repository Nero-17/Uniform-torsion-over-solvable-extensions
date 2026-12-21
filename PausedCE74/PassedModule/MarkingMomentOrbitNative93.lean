import MarkingMomentRecoverNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_moment_orbit93
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p q : V ≃ₗ[ZMod 3] W) (v w : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    : markingMoments93 a p v = markingMoments93 a q w ↔
      ∃ u, markingRight90 p u = q ∧ shiftFree91 v u = w := by
  constructor
  · intro eq
    let u := markingRelative93 p q
    have hq : markingRight90 p u = q := by
      ext x
      exact p.apply_symm_apply (q x)
    refine ⟨u,hq,Subtype.ext ?_⟩
    funext x
    have hx := marking_moment_recover93 a shift p q v w eq (markingRight90 q x)
    have right : markingRelative93 q (markingRight90 q x) = x := by
      ext y
      exact q.symm_apply_apply (x y)
    have left : markingRelative93 p (markingRight90 q x) = u * x := by
      ext y
      rfl
    rw [right,left] at hx
    exact hx
  · rintro ⟨u,rfl,rfl⟩
    exact (marking_weighted_diag93
      (fun r (i : List (V ≃ₗ[ZMod 3] V)) => (i.map (a r).val).prod) p u v).symm

#print axioms marking_moment_orbit93
end Q473Plus.Lie.Grid.Model
