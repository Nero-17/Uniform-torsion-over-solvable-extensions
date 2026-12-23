import Q473Plus.Surface.Profile
import s03_711_fixedx
import s03_711a_readout

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

set_option maxHeartbeats 1600000 in
theorem s03_711a_diffprofile (bch : SurfaceBCH p) (hp5 : 5 ≤ p) (hD : IsUnit D)
    (x : QuadraticAlgebra ℤ_[p] D 0)
    (rel : x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩)
    (L : ℕ) (hL : 2 ≤ L)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) 1 (-p)) :
    ∀ᶠ r : ℕ in atTop, ∃ (F : (SurfaceEnd p)ˣ) (U : Subgroup (SurfaceEnd p)ˣ),
      (∀ X, F.val (rationalVector p X) = rationalVector p (E X).val) ∧
      IsClosed (U : Set (SurfaceEnd p)ˣ) ∧
      (∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
        ∃ z ∈ (scaledF D ((p : ℤ_[p])^L) p x.re x.im p r).map (rationalOperator p),
          exp z = g.val) ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
        (C : LayerCoordinates p (Fin 4) A.Points),
      let ρ := dualFrame (LayerCoordinates.representation (Gal K) C).range F
      U ≤ ρ.range.topologicalClosure →
      ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ →
      ∀ h : ℕ, 0 < h →
      let v : QuadraticAlgebra ℤ_[p] D 0 := ⟨1,-p⟩
      let q := x^(2^h)
      let f := readout (q*v).re (q*v).im
      ∀ X, X ∈ integralCoinvariants (LayerCoordinates.representation (Gal K) C).range h ↔
        ∃ Y : Fin 4 → ℤ_[p], (E X).val = (p : ℤ_[p])^(r*2^h) • Y ∧
          (p : ℤ_[p])^(L+1) ∣ (f Y).1 ∧
          (p : ℤ_[p])^(correction p L h) ∣ (f Y).2 := by
  obtain ⟨hb,layers⟩ := principal_lattices_fixedx hp5 hD x rel
  obtain ⟨I,J,hr,P,nbhd,small,left,series,comm⟩ := bch
  filter_upwards [op_small P nbhd,eventually_ge_atTop (4*L+12)] with r sub depth
  obtain ⟨F,U,hF,closed,mem,realize⟩ := surface_log_realization hr P small left series comm
    D p x.re x.im 1 (-p) L r (dvd_pow_self _ (by omega)) hb (by omega) (sub _ _ _ _ _) E
  refine ⟨F,U,hF,closed,mem,?_⟩
  intro K _ _ A C ρ lower upper h hh v q f X
  obtain ⟨l,span,act⟩ := realize K A C lower upper h hh
  rw [(layers L r hL (by omega)).1 h] at span
  have hj : 4*L+3 ≤ r*2^h :=
    (show 4*L+3 ≤ r by omega).trans (Nat.le_mul_of_pos_right r (by positivity))
  let H := (LayerCoordinates.representation (Gal K) C).range
  let T := surfaceProduct D ((p : ℤ_[p])^L) p q.re q.im 1 (-p)
  have image_eq : (integralCoinvariants H h).map (frameEmbedding E) =
      T.map ((p : ℤ_[p])^(r*2^h) • LinearMap.id) := by
    apply surface_near_image D p q.re q.im 1 (-p) L (r*2^h) (by omega) E
      (integralTranspose H h) l span
    intro i Z
    obtain ⟨g,sum,term⟩ := act i Z
    have hm : l i ∈ scaledF D ((p : ℤ_[p])^L) p q.re q.im p (r*2^h) := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    exact surface_exp_error D p q.re q.im 1 (-p) L _ hj hm (E Z).property _ g sum term
  have test := (s03_711a_readout hp5 hD x rel L h hL hh).2.2
  constructor
  · intro hX
    have hx : frameEmbedding E X ∈ (integralCoinvariants H h).map (frameEmbedding E) :=
      ⟨X,hX,rfl⟩
    rw [image_eq] at hx
    obtain ⟨Y,hY,e⟩ := hx
    exact ⟨Y,e.symm,(test Y).mp hY⟩
  · rintro ⟨Y,e,hY⟩
    have hx : frameEmbedding E X ∈ (integralCoinvariants H h).map (frameEmbedding E) := by
      rw [image_eq]
      exact ⟨Y,(test Y).mpr hY,e.symm⟩
    obtain ⟨Z,hZ,hZX⟩ := hx
    have eq : Z = X := E.injective (Subtype.ext hZX)
    exact eq ▸ hZ

end Q473Plus.Surface
