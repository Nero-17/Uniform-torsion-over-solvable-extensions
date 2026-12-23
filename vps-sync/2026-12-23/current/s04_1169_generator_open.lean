import Mathlib

namespace Q473Generator1169

variable {R : Type*} [CommRing R]

theorem localMembershipOpen (J : Ideal R) (a : R) :
    IsOpen {p : PrimeSpectrum R |
      algebraMap R (Localization.AtPrime p.asIdeal) a ∈
        J.map (algebraMap R (Localization.AtPrime p.asIdeal))} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change algebraMap R (Localization.AtPrime p.asIdeal) a ∈
    J.map (algebraMap R (Localization.AtPrime p.asIdeal)) at hp
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
    p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)] at hp
  obtain ⟨s, hs, hsa⟩ := hp
  refine ⟨↑(PrimeSpectrum.basicOpen s), ?_, (PrimeSpectrum.basicOpen s).isOpen, hs⟩
  intro q hq
  change algebraMap R (Localization.AtPrime q.asIdeal) a ∈
    J.map (algebraMap R (Localization.AtPrime q.asIdeal))
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
    q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)]
  exact ⟨s, hq, hsa⟩

theorem generatorOpen [IsNoetherianRing R] (I : Ideal R) (x : R) (hx : x ∈ I) :
    IsOpen {p : PrimeSpectrum R |
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) =
        Ideal.span {algebraMap R (Localization.AtPrime p.asIdeal) x}} := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  have gen : Ideal.span (F : Set R) = I := hF
  let J : Ideal R := Ideal.span {x}
  have sub : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let U (a : ↥F) := {p : PrimeSpectrum R |
    algebraMap R (Localization.AtPrime p.asIdeal) a.val ∈
      J.map (algebraMap R (Localization.AtPrime p.asIdeal))}
  suffices {p : PrimeSpectrum R |
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) =
        Ideal.span {algebraMap R (Localization.AtPrime p.asIdeal) x}} = ⋂ a : ↥F, U a by
    rw [this]
    exact isOpen_iInter_of_finite fun a => localMembershipOpen J a.val
  ext p
  let f := algebraMap R (Localization.AtPrime p.asIdeal)
  change I.map f = Ideal.span {f x} ↔ _
  have hj : J.map f = Ideal.span {f x} := by
    rw [show J = Ideal.span {x} from rfl, Ideal.map_span, Set.image_singleton]
  rw [← hj, Set.mem_iInter]
  constructor
  · intro he a
    change f a.val ∈ J.map f
    rw [← he]
    apply Ideal.mem_map_of_mem
    rw [← gen]
    exact Ideal.subset_span a.property
  · intro ha
    refine le_antisymm ?_ (Ideal.map_mono sub)
    rw [Ideal.map_le_iff_le_comap, ← gen, Ideal.span_le]
    intro a h
    exact ha ⟨a, h⟩

#print axioms generatorOpen

end Q473Generator1169
