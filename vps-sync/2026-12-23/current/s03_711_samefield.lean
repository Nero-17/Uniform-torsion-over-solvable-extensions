import s03_711a_diffprofile
import Q473Plus.Surface.PullbackImage
import s03_711_fixedx
import s03_711a_readout

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

set_option maxHeartbeats 3200000 in
theorem s03_711_samefield (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p) (hp5 : 5 ≤ p) (hD : IsUnit D)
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
        (K' : IntermediateField K (AlgebraicClosure K)) [NumberField ↥K']
        (B : PullbackModel A (baseSpecMap K'))
        (C : LayerCoordinates p (Fin 4) B.variety.Points),
      let H := (LayerCoordinates.representation (Gal ↥K') C).range
      let ρ := dualFrame H F
      U ≤ ρ.range.topologicalClosure →
      ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ →
      ∀ h : ℕ, 0 < h →
      (integralCoinvariants H h).map (frameEmbedding E) =
        (surfaceProduct D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im 1 (-p)).map
          ((p : ℤ_[p])^(r*2^h) • LinearMap.id) ∧
      Nat.card (PrimaryTower B.variety p h) =
        p^(4*r*2^h-7*L+1+min (2*L) (L+1+multiplicity p (2^h-1 : ℕ))) := by
  filter_upwards [s03_711a_diffprofile bch hp5 hD x rel L hL E,
    eventually_ge_atTop (4*L)] with r profile hr
  obtain ⟨F,U,hF,closed,mem,test⟩ := profile
  refine ⟨F,U,hF,closed,mem,?_⟩
  intro K _ _ A K' _ B C H ρ lower upper h hh
  have diff := test ↥K' B.variety C lower upper h hh
  have read := (s03_711a_readout hp5 hD x rel L h hL hh).2.2
  let T := surfaceProduct D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im 1 (-p)
  let M := integralCoinvariants H h
  have hj : 4*L ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
  have image_eq : M.map (frameEmbedding E) =
      T.map ((p : ℤ_[p])^(r*2^h) • LinearMap.id) := by
    ext Z
    constructor
    · rintro ⟨X,hX,rfl⟩
      obtain ⟨Y,e,h₁,h₂⟩ := (diff X).mp hX
      exact ⟨Y,(read Y).mpr ⟨h₁,h₂⟩,e.symm⟩
    · rintro ⟨Y,hY,rfl⟩
      have hz := surfaceP_floor D ((p : ℤ_[p])^L) 1 (-p)
        ((p : ℤ_[p])^(r*2^h-4*L) • Y)
      rw [smul_smul, ← pow_mul, ← pow_add, show L*4+(r*2^h-4*L) = r*2^h by omega] at hz
      let Z' : surfaceP D ((p : ℤ_[p])^L) 1 (-p) := ⟨_,hz⟩
      have e := congrArg Subtype.val (E.apply_symm_apply Z')
      exact ⟨E.symm Z', (diff _).mpr ⟨Y,e,(read Y).mp hY⟩, e⟩
  refine ⟨image_eq, ?_⟩
  apply surface_primary_of_index analytic B.variety C h
  have idx := ((principal_lattices_fixedx hp5 hD x rel).2 L r hL hr).2 h hh
  refine Eq.trans ?_ idx
  let f := (frameEmbedding E).toAddMonoidHom
  have inj : Function.Injective f := fun _ _ e => E.injective (Subtype.ext e)
  have ran : f.range = (surfaceP D ((p : ℤ_[p])^L) 1 (-p)).toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,rfl⟩
      exact (E Y).property
    · intro hX
      exact ⟨E.symm ⟨X,hX⟩,congrArg Subtype.val (E.apply_symm_apply ⟨X,hX⟩)⟩
  have hm : M.toAddSubgroup.map f = T.toAddSubgroup.map (fourScale p (r*2^h)) :=
    congrArg Submodule.toAddSubgroup image_eq
  change M.toAddSubgroup.index =
    (T.toAddSubgroup.map (fourScale p (r*2^h))).relIndex
      (surfaceP D ((p : ℤ_[p])^L) 1 (-p)).toAddSubgroup
  rw [← hm, ← ran, ← AddSubgroup.index_comap]
  have back : (M.toAddSubgroup.map f).comap f = M.toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,hY,e⟩
      exact inj e ▸ hY
    · exact fun hX => ⟨X,hX,rfl⟩
  rw [back]

#print axioms s03_711_samefield
end Q473Plus.Surface
