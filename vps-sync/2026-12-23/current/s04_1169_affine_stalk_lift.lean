import s04_1169_generator_open
import s04_1169_regular_open

namespace Q473.AffineStalk1169

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem affine_stalk_lift (I : Ideal R)
    (localGen : ∀ p : PrimeSpectrum R, ∃ y : Localization.AtPrime p.asIdeal,
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = Ideal.span {y} ∧
      Function.Injective (fun z => y * z))
    (p : PrimeSpectrum R) :
    ∃ x ∈ I, ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, I.map (algebraMap R (Localization.AtPrime q.asIdeal)) =
        Ideal.span {algebraMap R (Localization.AtPrime q.asIdeal) x} ∧
        Function.Injective (fun z : Localization.AtPrime q.asIdeal =>
          algebraMap R (Localization.AtPrime q.asIdeal) x * z) := by
  let S := Localization.AtPrime p.asIdeal
  let f := algebraMap R S
  obtain ⟨y, hgen, hreg⟩ := localGen p
  have hy : y ∈ I.map f := by
    change y ∈ I.map (algebraMap R (Localization.AtPrime p.asIdeal))
    rw [hgen]
    exact Ideal.subset_span (Set.mem_singleton y)
  obtain ⟨⟨x, d⟩, he⟩ :=
    (IsLocalization.mem_map_algebraMap_iff p.asIdeal.primeCompl S).mp hy
  change y * f d.val = f x.val at he
  have hu : IsUnit (f d.val) := IsLocalization.map_units S d
  have hg : I.map f = Ideal.span {f x.val} := by
    rw [← he, Ideal.span_singleton_mul_right_unit hu]
    exact hgen
  have hr : Function.Injective (fun z : S => f x.val * z) := by
    intro a b hab
    change f x.val * a = f x.val * b at hab
    rw [← he, mul_assoc, mul_assoc] at hab
    have hd : f d.val * a = f d.val * b := hreg hab
    apply sub_eq_zero.mp
    apply (IsUnit.mul_right_eq_zero hu).mp
    rw [mul_sub, hd, sub_self]
  refine ⟨x.val, x.property, _, (Q473Generator1169.generatorOpen I x.val x.property).inter
    (Q473.Regular1169.regular_open x.val), ⟨hg, hr⟩, ?_⟩
  intro q hq
  exact hq

#print axioms affine_stalk_lift

end Q473.AffineStalk1169
