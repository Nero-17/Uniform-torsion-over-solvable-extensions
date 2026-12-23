import s11_b2856_aux_point_rebuild
import s11_b2856_aux_closed
import s11_b2856_aux_scale

namespace Q473.RayLocus2856Rebuild
open MvPolynomial Point2856Rebuild AuxClosed2856

variable {k : Type} [Field k] (V : ProjVariety k)

noncomputable def rayPoint (x : {x : Fin (V.M + 1) → k // V.IsPoint x}) : V.Space :=
  let h := point_properties x.val V.ideal V.homogeneous x.property
  ⟨⟨pointIdeal x.val, h.2.1⟩, h.1, h.2.2⟩

theorem scale_le {M : ℕ} (x : Fin (M + 1) → k) (c : k) :
    pointIdeal x ≤ pointIdeal (c • x) := by
  intro p hp
  change ray x p = 0 at hp
  change ray (c • x) p = 0
  apply Polynomial.ext
  intro d
  have hd : (homogeneousComponent d p).IsHomogeneous d :=
    homogeneousComponent_isHomogeneous _ _
  rw [ray_coeff, hd.aeval_smul c x, ← ray_coeff x p d, hp]
  simp only [Polynomial.coeff_zero, smul_zero]

theorem scale_ideal {M : ℕ} (x : Fin (M + 1) → k) (c : k) (hc : c ≠ 0) :
    pointIdeal (c • x) = pointIdeal x := by
  refine le_antisymm ?_ (scale_le x c)
  simpa only [inv_smul_smul₀ hc] using scale_le (c • x) c⁻¹

theorem rayPoint_scale (x : Fin (V.M + 1) → k) (hx : V.IsPoint x)
    (c : k) (hc : c ≠ 0) :
    rayPoint V ⟨c • x, Scale2856.scale_point V.ideal V.homogeneous x hx c hc⟩ =
      rayPoint V ⟨x, hx⟩ := by
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact scale_ideal x c hc

theorem ray_locus
    (h : ∃ (G : V.CoordRing) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ x : Fin (V.M + 1) → k, V.IsPoint x → aeval x G = 0) :
    ∃ (G : V.CoordRing) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      (∀ x : Fin (V.M + 1) → k, V.IsPoint x → aeval x G = 0) ∧
      IsClosed (V.locus G) ∧ V.locus G ≠ Set.univ ∧
      closure (Set.range (rayPoint V)) ⊆ V.locus G := by
  obtain ⟨G, e, hg, hout, hz⟩ := h
  have hclosed := V.isClosed_locus G
  refine ⟨G, e, hg, hout, hz, hclosed, V.proper_locus G hout, closure_minimal ?_ hclosed⟩
  rintro _ ⟨x, rfl⟩
  change G ∈ pointIdeal x.val
  exact (mem_form x.val hg).mpr (hz x.val x.property)

end Q473.RayLocus2856Rebuild

#print axioms Q473.Point2856Rebuild.pointIdeal
#print axioms Q473.Point2856Rebuild.ray
#print axioms Q473.Point2856Rebuild.point_properties
#print axioms Q473.Point2856Rebuild.ray_coeff
#print axioms Q473.Point2856Rebuild.mem_form
#print axioms Q473.Scale2856.scale_point
#print axioms Q473.AuxClosed2856.ProjVariety
#print axioms Q473.AuxClosed2856.ProjVariety.M
#print axioms Q473.AuxClosed2856.ProjVariety.ideal
#print axioms Q473.AuxClosed2856.ProjVariety.homogeneous
#print axioms Q473.AuxClosed2856.ProjVariety.IsPoint
#print axioms Q473.AuxClosed2856.ProjVariety.CoordRing
#print axioms Q473.AuxClosed2856.ProjVariety.Space
#print axioms Q473.AuxClosed2856.ProjVariety.locus
#print axioms Q473.AuxClosed2856.ProjVariety.isClosed_locus
#print axioms Q473.AuxClosed2856.ProjVariety.proper_locus
#print axioms Q473.RayLocus2856Rebuild.rayPoint
#print axioms Q473.RayLocus2856Rebuild.scale_le
#print axioms Q473.RayLocus2856Rebuild.scale_ideal
#print axioms Q473.RayLocus2856Rebuild.rayPoint_scale
#print axioms Q473.RayLocus2856Rebuild.ray_locus
