import Q473Plus.Effect.Capture
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
set_option maxHeartbeats 2000000

private theorem integral_tensor_nontrivial (A B : Type) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [Algebra.IsIntegral A B] (inj : Function.Injective (algebraMap A B))
    (E : Type) [Field E] [Algebra A E] : Nontrivial (E ⊗[A] B) := by
  let p : PrimeSpectrum A := ⟨RingHom.ker (algebraMap A E), RingHom.ker_isPrime _⟩
  have le : RingHom.ker (algebraMap A B) ≤ p.asIdeal := by
    intro x hx
    rw [inj ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)]
    exact p.asIdeal.zero_mem
  have : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p.asIdeal le
  have : Nontrivial (p.asIdeal.ResidueField ⊗[A] B) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mpr ⟨⟨q,hq⟩,PrimeSpectrum.ext he⟩
  have good : p.asIdeal.primeCompl ≤ (IsUnit.submonoid E).comap (algebraMap A E) :=
    fun x hx => isUnit_iff_ne_zero.mpr (show algebraMap A E x ≠ 0 from hx)
  let : Algebra p.asIdeal.ResidueField E :=
    (Ideal.ResidueField.lift p.asIdeal (algebraMap A E) le_rfl good).toAlgebra
  have : IsScalarTower A p.asIdeal.ResidueField E := IsScalarTower.of_algebraMap_eq
    fun x => (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap A E) le_rfl good x).symm
  let e := Algebra.TensorProduct.cancelBaseChange A p.asIdeal.ResidueField E E B
  exact e.symm.toEquiv.nontrivial

private theorem nontrivial_open_of_point [Algebra.FiniteType A B]
    {L : Type} [Field L] [Algebra A L] [Algebra.IsAlgebraic A L]
    (inj : Function.Injective (algebraMap A L)) (f : B →ₐ[A] L) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E],
      algebraMap A E a ≠ 0 → Nontrivial (E ⊗[A] B) := by
  let C := integralClosure A L
  have clear (x : L) : ∃ a : A, a ≠ 0 ∧ ∃ c : C, algebraMap A L a * x = C.val c := by
    obtain ⟨a,ha,h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) x).exists_integral_multiple
    exact ⟨a,ha,⟨a • x,h⟩,(Algebra.smul_def a x).symm⟩
  obtain ⟨a,ha,h⟩ := capture_generators f C.val clear
  obtain ⟨u,iu,_,sub,unit⟩ := away_image C.val a
    (isUnit_iff_ne_zero.mpr (fun z => ha (inj (z.trans (map_zero _).symm))))
    (fun x hx => by rw [show x = 0 from Subtype.ext hx,mul_zero])
  let g := (AlgEquiv.ofInjective u iu).symm.toAlgHom.comp
    (f.codRestrict u.range fun x => h _ sub unit ⟨x,rfl⟩)
  refine ⟨a,ha,?_⟩
  intro E _ _ he
  have ci : Function.Injective (algebraMap A C) := fun x y eq => inj (congrArg Subtype.val eq)
  have : Nontrivial (E ⊗[A] C) := integral_tensor_nontrivial A C ci E
  let i : C →ₐ[A] E ⊗[A] C := Algebra.TensorProduct.includeRight
  have unit' : IsUnit (i (algebraMap A C a)) := by
    rw [i.commutes,IsScalarTower.algebraMap_apply A E (E ⊗[A] C)]
    exact (isUnit_iff_ne_zero.mpr he).map _
  let v : Localization.Away (algebraMap A C a) →ₐ[A] E ⊗[A] C :=
    IsLocalization.Away.liftAlgHom _ unit'
  exact RingHom.domain_nontrivial (AlgHom.liftEquiv A E B (E ⊗[A] C) (v.comp g)).toRingHom

theorem nontrivial_open (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (inj : Function.Injective (algebraMap A B)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E],
      algebraMap A E a ≠ 0 → Nontrivial (E ⊗[A] B) := by
  let K := FractionRing A
  have : Nontrivial (K ⊗[A] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left A K B inj
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (K ⊗[A] B)
  let L := (K ⊗[A] B) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic A L := ⟨fun x =>
    (IsFractionRing.isAlgebraic_iff A K L).mpr (Algebra.IsAlgebraic.isAlgebraic (R := K) x)⟩
  have al : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  exact nontrivial_open_of_point al ((Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight)

#print axioms nontrivial_open
end Q473Plus.Effect.RelativeConstants
