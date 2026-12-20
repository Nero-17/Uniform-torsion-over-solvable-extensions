import AtlasSourceDen
import AtlasSourceRange
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4000
theorem sourceAway {k A C F ι : Type} [Field k] [CommRing A] [IsDomain A]
    [CommRing C] [Field F] [Algebra k C] [Algebra k A] [Algebra A F]
    [Algebra k F] [IsScalarTower k A F] [IsFractionRing A F] [Fintype ι]
    (x : ι → C) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (σ : C →ₐ[k] F) (inj : Function.Injective σ) :
    ∃ f : A, f ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra A S]
      [IsScalarTower k A S] [IsLocalization.Away f S],
      ∃ t : C →ₐ[k] S, Function.Injective t := by
  obtain ⟨f,hf,h⟩ := sourceDen (A := A) (fun i => σ (x i))
  refine ⟨f,hf,?_⟩
  intro S _ _ _ _ _
  let g := IsScalarTower.toAlgHom k A F
  have gi : Function.Injective g := IsFractionRing.injective A F
  have gn : g f ≠ 0 := (map_ne_zero_iff _ gi).mpr hf
  have hu := isUnit_iff_ne_zero.mpr gn
  let j : S →ₐ[k] F := IsLocalization.Away.liftAlgHom f (f := g) hu
  have comp (a : A) : j (algebraMap A S a) = g a :=
    IsLocalization.Away.lift_eq f (g := g.toRingHom) hu a
  have v : IsUnit (algebraMap A S f) := IsLocalization.Away.algebraMap_isUnit f
  have ji : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj f y
    have eq := congrArg j hb
    rw [map_mul,hy,zero_mul,comp] at eq
    have bz : b = 0 := gi (eq.symm.trans (map_zero g).symm)
    apply (v.pow n).mul_right_cancel
    rw [hb,bz,map_zero,zero_mul]
  have hr : ∀ i, ∃ a, j a = σ (x i) := by
    intro i
    obtain ⟨a,ha⟩ := h i
    obtain ⟨u,hu'⟩ := v
    refine ⟨algebraMap A S a * ↑u⁻¹,?_⟩
    apply mul_right_cancel₀ gn
    rw [← comp f,← map_mul,← hu',mul_assoc,Units.inv_mul,mul_one,comp]
    rw [hu',comp]
    exact ha
  obtain ⟨t,ht,_⟩ := sourceRange x hx σ inj j ji hr
  exact ⟨t,ht⟩
#print axioms sourceAway
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
