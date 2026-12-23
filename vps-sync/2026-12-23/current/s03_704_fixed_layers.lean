import Q473Plus.Surface.SurfaceTotal
import Q473Plus.Surface.Density

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Q473Plus.Exact NormedSpace Filter Topology

set_option maxHeartbeats 3000000 in
theorem fixed_layers704 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace M]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* G)
    (cont : Continuous ρ) (sur : Function.Surjective ρ)
    (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)
    (symp : standardDualGroup M) (sub : G ≤ M) (op : IsOpen {g : M | g.val ∈ G})
    (bch : SurfaceBCH p) (_hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L)
    (D e f q : ℤ_[p]) (_hD : ¬ IsSquare D)
    (x : QuadraticAlgebra ℤ_[p] D 0) (_hx : x * ⟨1,-p⟩ = ⟨1,p⟩)
    (he : ((1 : ℤ_[p])^2-D*(-p)^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) 1 (-p) e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (B : ℕ → ℕ → Subgroup (SurfaceEnd p)ˣ)
    (layers : ∀ᶠ r : ℕ in atTop, ∀ h : ℕ,
      IsClosed (B r (2^h) : Set (SurfaceEnd p)ˣ) ∧
      (∀ g : (SurfaceEnd p)ˣ, g ∈ B r (2^h) ↔
        ∃ z ∈ (scaledF D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im p
          (r*2^h)).map (rationalOperator p), exp z = g.val) ∧
      closedLayer (B r 1) h = B r (2^h)) :
    ∀ᶠ r : ℕ in atTop, ∃ V : Subgroup G, IsOpen (V : Set G) ∧
      B r 1 ≤ (V.map (dualFrame G F)).topologicalClosure ∧
      (V.map (dualFrame G F)).topologicalClosure ≤ B r 1 ⊔ Subgroup.center (SurfaceEnd p)ˣ ∧
      ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
        E.fixingSubgroup.map ρ = V ∧
        ∀ (T : PullbackModel A (baseSpecMap E)) (h : ℕ), 0 < h →
          let H := (LayerCoordinates.representation (Gal ↥E)
            (transferred (T.geometricPoints (closureIso E)) C)).range
          ((Subgroup.derivedSeries H h).map (dualFrame H F)).topologicalClosure = B r (2^h) := by
  letI : CompactSpace G := sur.compactSpace cont
  let P := symplecticBasis D ((p : ℤ_[p])^L) 1 (-p) e f q (pow_ne_zero L (NeZero.ne _)) he hf hq
  obtain ⟨k,inj,ct,inside,near⟩ := open_chart bch M G symp sub op F
  have hc : (p : ℤ_[p]) ∣ (p : ℤ_[p])^L := dvd_pow_self _ (by omega)
  filter_upwards [layers,eventually_ge_atTop (k+4*L),
    profile_open_subgroup (G := G) bch D p x.re x.im 1 (-p) e f q L he hf hq hc]
    with r hr depth build
  have mem : ∀ g : (SurfaceEnd p)ˣ, g ∈ B r 1 ↔
      ∃ z ∈ (scaledF D ((p : ℤ_[p])^L) p x.re x.im p r).map (rationalOperator p),
        exp z = g.val := by
    simpa only [pow_zero, pow_one, mul_one] using (hr 0).2.1
  have smallU : B r 1 ≤ (dualFrame G F).range := by
    intro g hg
    obtain ⟨_,⟨Y,hY,rfl⟩,eq⟩ := (mem g).mp hg
    obtain ⟨N,hN,eN⟩ := scaled_chart_depth D p x.re x.im 1 (-p) e f q L r k depth he hf hq F hF Y hY
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩
  have smallZ : ∀ g : (SurfaceEnd p)ˣ, (∃ z ∈ scalarLattice p r, exp z = g.val) →
      g ∈ (dualFrame G F).range := by
    rintro g ⟨z,hz,eq⟩
    obtain ⟨s,rfl⟩ := (scalar_mem r z).mp hz
    obtain ⟨N,hN,eN⟩ := scalar_chart_depth P F hF r k (by omega) s
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩
  obtain ⟨V,vo,_,lo,hi⟩ := build F hF (dualFrame G F) inj ct (near _ (by omega))
    (B r 1) mem smallU smallZ
  obtain ⟨E,fin,img⟩ := open_field ρ cont sur V vo
  refine ⟨V,vo,lo,hi,E,fin,img,?_⟩
  intro T h hh
  dsimp only
  rw [closed_derived_image, pullback_dual_range C G ρ action E T F V img]
  cases h with
  | zero => omega
  | succ n => exact (central_closed_layers lo hi n).trans (hr (n+1)).2.2

end Q473Plus.Surface
