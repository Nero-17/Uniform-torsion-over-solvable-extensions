import Q473.Polar.Bridge
import Q473.Polar.Saturation

/-! In the two-copy coordinates the primitive extra column is obtained
by applying the shear to the vector (0,-1). -/

namespace Q473.Polar

variable {E : Type*} [Ring E] [StarRing E] {i n : ℕ}

def twoCopyInclusion (O : Submodule ℤ E) : (O × O) →+ E × E where
  toFun x := (x.1.val, x.2.val)
  map_zero' := rfl
  map_add' _ _ := rfl

def twoCopyShear (O : Submodule ℤ E) (z : E) : (O × O) →+ E × E where
  toFun x := (z * x.2.val, -(star z) * x.1.val)
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

/-- Saturation and the identity suffice for the two integral projections
in the proof of the image lower bound. Both the inclusion and the shear
are specified in the chosen coordinates. -/
theorem coordinates_of_saturated [Module.Finite ℤ E]
    (O : Submodule ℤ E) (hproper : O ≠ ⊤)
    (hsat : ∀ a : ℤ, a ≠ 0 → ∀ x : E, a • x ∈ O → x ∈ O)
    (hone : (1 : E) ∈ O)
    (small : (O × O) ≃+ (Fin (2 * i) → ℤ))
    (large : (E × E) ≃+ (Fin n → ℤ)) :
    ∃ (z : E) (D : IntersectionCoordinates i) (hn : D.n = n),
      ∀ x : O × O,
        (cast (congrArg (fun k => Fin k → ℤ) hn) (D.j (small x))) = large (twoCopyInclusion O x) ∧
        (cast (congrArg (fun k => Fin k → ℤ) hn) (D.Z (small x))) = large (twoCopyShear O z x) := by
  obtain ⟨π, φ, z, hπ, hφ, hz, _⟩ := splitting_of_saturated O hproper hsat
  let retract : (E × E) →+ O × O :=
    { toFun := fun x => (π x.1, π x.2)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  let extra : (E × E) →+ ℤ := φ.comp (AddMonoidHom.fst E E)
  let x₀ : O × O := (0, ⟨-1, O.neg_mem hone⟩)
  let D : IntersectionCoordinates i := {
    n := n
    j := large.toAddMonoidHom.comp ((twoCopyInclusion O).comp small.symm.toAddMonoidHom)
    Z := large.toAddMonoidHom.comp ((twoCopyShear O z).comp small.symm.toAddMonoidHom)
    π := small.toAddMonoidHom.comp (retract.comp large.symm.toAddMonoidHom)
    retract := by
      intro y
      change small (retract (large.symm (large (twoCopyInclusion O (small.symm y))))) = y
      rw [AddEquiv.symm_apply_apply]
      change small (π (small.symm y).1.val, π (small.symm y).2.val) = y
      rw [hπ, hπ]
      exact small.apply_symm_apply y
    φ := extra.comp large.symm.toAddMonoidHom
    vanish := by
      intro y
      change extra (large.symm (large (twoCopyInclusion O (small.symm y)))) = 0
      rw [AddEquiv.symm_apply_apply]
      exact hφ _
    x₀ := small x₀
    primitive := by
      change extra (large.symm (large (twoCopyShear O z (small.symm (small x₀))))) = -1
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      change φ (z * (-1)) = -1
      rw [mul_neg_one, map_neg, hz] }
  refine ⟨z, D, rfl, ?_⟩
  intro x
  change large (twoCopyInclusion O (small.symm (small x))) = _ ∧
    large (twoCopyShear O z (small.symm (small x))) = _
  rw [AddEquiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

end Q473.Polar
