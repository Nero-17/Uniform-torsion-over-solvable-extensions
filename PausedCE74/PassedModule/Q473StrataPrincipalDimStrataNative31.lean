import Q473StrataFiniteDimStrataNative31
import Q473StrataTreeO
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace

theorem principalDimStrataNative31 {R α : Type*} [CommRing R] [NoetherianSpace (PrimeSpectrum R)]
    (dim : PrimeSpectrum R → α)
    (cert : ∀ Z : Set (PrimeSpectrum R), IsClosed Z → IsIrreducible Z →
      ∃ (x : PrimeSpectrum R) (s : Finset R), x ∈ Z ∧
        (∀ r ∈ s, r ∉ x.asIdeal) ∧
        ∀ y ∈ Z, (∀ r ∈ s, r ∉ y.asIdeal) → dim y = dim x) :
    ∃ p : Finset (Set (PrimeSpectrum R) × Set (PrimeSpectrum R)),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : PrimeSpectrum R, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c) := by
  classical
  apply finiteDimStrataNative31 dim
  intro Z hz irr
  obtain ⟨x,s,hx,hs,stable⟩ := cert Z hz irr
  let U : Set (PrimeSpectrum R) := {y | ∀ a ∈ s, a ∉ y.asIdeal}
  have allOpen (t : Finset R) : IsOpen {y : PrimeSpectrum R | ∀ r ∈ t, r ∉ y.asIdeal} := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert r t _ ih =>
      have eq : {y : PrimeSpectrum R | ∀ a ∈ insert r t, a ∉ y.asIdeal} =
          (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∩ {y | ∀ a ∈ t, a ∉ y.asIdeal} := by
        ext y
        change (∀ a ∈ insert r t, a ∉ y.asIdeal) ↔ r ∉ y.asIdeal ∧ ∀ a ∈ t, a ∉ y.asIdeal
        simp
      rw [eq]
      exact (PrimeSpectrum.basicOpen r).isOpen.inter ih
  have mem (y : PrimeSpectrum R) : y ∈ U ↔ ∀ r ∈ s, r ∉ y.asIdeal := by
    rfl
  refine ⟨U,allOpen s,⟨x,hx,(mem x).mpr hs⟩,?_⟩
  intro b hb c hc
  exact (stable b hb.2 ((mem b).mp hb.1)).trans (stable c hc.2 ((mem c).mp hc.1)).symm

#print axioms principalDimStrataNative31
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

