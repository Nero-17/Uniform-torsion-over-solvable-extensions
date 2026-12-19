import Q473.Division.WeilGround

/-! A polarisation is surjective with finite kernel on geometric points.
Only an inverse up to multiplication on these points is needed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge IntermediateField
namespace Q473.Division

theorem pointwise_quasi_inverse {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    (f : X →+ Z) (hs : Function.Surjective f) [Finite f.ker] :
    ∃ r : Z →+ X, ∀ x : X, r (f x) = Nat.card f.ker • x := by
  choose g hg using hs
  have h (x : X) : Nat.card f.ker • g (f x) = Nat.card f.ker • x := by
    have hker : g (f x) - x ∈ f.ker := by
      change f (g (f x) - x) = 0
      rw [map_sub, hg, sub_self]
    have hzero := congrArg (fun t : f.ker => (t : X))
      (show Nat.card f.ker • (⟨_, hker⟩ : f.ker) = 0 from card_nsmul_eq_zero')
    change Nat.card f.ker • (g (f x) - x) = 0 at hzero
    rw [smul_sub] at hzero
    exact sub_eq_zero.mp hzero
  refine ⟨{ toFun := fun z => Nat.card f.ker • g z
            map_zero' := ?_
            map_add' := ?_ }, h⟩
  · simpa only [map_zero, smul_zero] using h 0
  · intro x y
    have hxy := h (g x + g y)
    rw [map_add, hg, hg, smul_add] at hxy
    exact hxy

/-- Classical inputs: a number-field polarisation isogeny and perfect
finite-level Weil duality for the same dual variety. No reverse map. -/
def PolarisedWeilPairings : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (Y : AbelianVariety k), 0 < Y.dim →
    ∃ (D : AbelianVariety k) (polar : GroundMap Y D),
      Function.Surjective polar.pts ∧ Finite polar.pts.ker ∧
      ∀ N : ℕ, 0 < N → Nonempty (FiniteWeilLevel Y D N)

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))
    {Y D : AbelianVariety (fixedField H)}

omit [NumberField K] in
theorem weilPoints_map (f : GroundMap Y D) (x : Y.sections (fixedGeometricSpec H)) :
    weilPoints H D (f.app (fixedGeometricSpec H) x) = f.pts (weilPoints H Y x) := by
  unfold weilPoints
  exact (f.natural _ x).symm

def polarisedDualityOfIsogeny (polar : GroundMap Y D) (hs : Function.Surjective polar.pts)
    [Finite polar.pts.ker] (e : ∀ N : ℕ, 0 < N → Nonempty (FiniteWeilLevel Y D N)) :
    PolarisedDuality H Y where
  dual := D
  polar := polar.app (fixedGeometricSpec H)
  back := (weilPoints H Y).symm.toAddMonoidHom.comp
    ((Classical.choose (pointwise_quasi_inverse polar.pts hs)).comp
      (weilPoints H D).toAddMonoidHom)
  d := Nat.card polar.pts.ker
  positive := Nat.card_pos
  composite x := by
    change (weilPoints H Y).symm
      ((Classical.choose (pointwise_quasi_inverse polar.pts hs))
        (weilPoints H D (polar.app (fixedGeometricSpec H) x))) = _
    rw [weilPoints_map, Classical.choose_spec (pointwise_quasi_inverse polar.pts hs),
      map_nsmul, AddEquiv.symm_apply_apply]
  equivariant s x := polar.natural (fixedSpecAction H s) x
  weil N hN := fixedWeilLevel H (Classical.choice (e N hN))

/-- The reverse point map is equivariant as well, even though the proof
of the cyclotomic inclusion needs equivariance only in the forward direction. -/
theorem isogenyBack_equivariant (polar : GroundMap Y D) (hs : Function.Surjective polar.pts)
    [Finite polar.pts.ker] (e : ∀ N : ℕ, 0 < N → Nonempty (FiniteWeilLevel Y D N))
    (s : H) (z : D.sections (fixedGeometricSpec H)) :
    (polarisedDualityOfIsogeny H polar hs e).back (D.restrict (fixedSpecAction H s) z) =
      Y.restrict (fixedSpecAction H s) ((polarisedDualityOfIsogeny H polar hs e).back z) := by
  obtain ⟨x,hx⟩ := hs (weilPoints H D z)
  obtain ⟨y,rfl⟩ := (weilPoints H Y).surjective x
  have hz : polar.app (fixedGeometricSpec H) y = z :=
    (weilPoints H D).injective ((weilPoints_map H polar y).trans hx)
  let L := polarisedDualityOfIsogeny H polar hs e
  have h (w : Y.sections (fixedGeometricSpec H)) :
      L.back (polar.app (fixedGeometricSpec H) w) = L.d • w := L.composite w
  change L.back (D.restrict (fixedSpecAction H s) z) =
    Y.restrict (fixedSpecAction H s) (L.back z)
  rw [← hz, ← polar.natural, h, h, map_nsmul]

theorem weilDualityOver_of_isogeny (K : Type) [Field K] [NumberField K]
    (h : PolarisedWeilPairings) : WeilDualityOver K := by
  intro H _ hF Y hY
  let : NumberField (fixedField H) := NumberField.of_module_finite K (fixedField H)
  obtain ⟨D,polar,hs,hk,e⟩ := h (fixedField H) Y hY
  exact ⟨polarisedDualityOfIsogeny H polar hs e⟩

end Q473.Division
