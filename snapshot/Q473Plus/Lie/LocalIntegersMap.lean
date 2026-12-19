import Q473Plus.Lie.WeightIntegral
namespace Q473Plus.Lie
theorem LocalIntegers.map_to_closed {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra ℚ_[p] F] {L : IntermediateField ℚ_[p] F}
    (O : LocalIntegers p L) (V : Type) [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [Algebra ℤ_[p] V] [Algebra V F] [IsFractionRing V F]
    (compat : ∀ z : ℤ_[p], algebraMap V F (algebraMap ℤ_[p] V z) =
      algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] z)) :
    letI : Algebra O.V L := O.incl
    ∃ φ : O.V →+* V, Function.Injective φ ∧
      (∀ x, algebraMap V F (φ x) = (algebraMap O.V L x : F)) ∧
      ∀ z : ℤ_[p], φ (algebraMap ℤ_[p] O.V z) = algebraMap ℤ_[p] V z := by
  letI : Algebra O.V L := O.incl
  letI : IsFractionRing O.V L := O.frac
  letI : Algebra ℤ_[p] F := ((algebraMap V F).comp (algebraMap ℤ_[p] V)).toAlgebra
  haveI : IsScalarTower ℤ_[p] V F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite ℤ_[p] O.V := Module.Finite.of_basis O.basis
  let f : O.V →ₐ[ℤ_[p]] F := {
    toRingHom := L.val.toRingHom.comp (algebraMap O.V L)
    commutes' := by
      intro z
      change L.val (algebraMap O.V L (algebraMap ℤ_[p] O.V z)) =
        algebraMap V F (algebraMap ℤ_[p] V z)
      rw [O.compat,compat,L.val.commutes] }
  have ex (x : O.V) : ∃ y : V, algebraMap V F y = f x :=
    IsIntegrallyClosed.algebraMap_eq_of_integral
      (IsIntegral.tower_top (A := V) ((IsIntegral.of_finite ℤ_[p] x).map f))
  choose g hg using ex
  have inj := IsFractionRing.injective V F
  let φ : O.V →+* V := {
    toFun := g
    map_zero' := inj (by rw [hg,map_zero,map_zero])
    map_one' := inj (by rw [hg,map_one,map_one])
    map_add' := fun x y => inj (by rw [hg,map_add,map_add,hg,hg])
    map_mul' := fun x y => inj (by rw [hg,map_mul,map_mul,hg,hg]) }
  refine ⟨φ,?_,hg,?_⟩
  · intro a b h
    apply IsFractionRing.injective O.V L
    apply L.val.injective
    change f a = f b
    rw [← hg,← hg,show g a = g b from h]
  · intro z
    apply inj
    exact (hg _).trans (f.commutes z)
end Q473Plus.Lie
