import Mathlib
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Q473Plus.Effect.Atlas.Query

theorem atlas_minimal_finite (S : Type*) [CommRing S] [IsNoetherianRing S] :
    (minimalPrimes S).Finite :=
  minimalPrimes.finite_of_isNoetherianRing S

theorem atlas_minimal_factor {S K : Type*} [CommRing S] [Field K] (f : S →+* K) :
    ∃ q ∈ minimalPrimes S, ∃ g : S ⧸ q →+* K,
      g.comp (Ideal.Quotient.mk q) = f := by
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨q, hq, sub⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal S) ≤ RingHom.ker f from bot_le)
  refine ⟨q, hq, Ideal.Quotient.lift q f (fun _ h => RingHom.mem_ker.mp (sub h)), ?_⟩
  exact RingHom.ext (fun _ => rfl)

theorem atlas_minimal_cover (S : Type*) [CommRing S] [IsNoetherianRing S] :
    ∃ s : Finset (Ideal S), (∀ q, q ∈ s ↔ q ∈ minimalPrimes S) ∧
      ∀ (K : Type) [Field K] (f : S →+* K),
        ∃ q ∈ s, ∃ g : S ⧸ q →+* K, g.comp (Ideal.Quotient.mk q) = f := by
  classical
  let h := atlas_minimal_finite S
  refine ⟨h.toFinset, fun q => h.mem_toFinset, ?_⟩
  intro K _ f
  obtain ⟨q,hq,g,eq⟩ := atlas_minimal_factor f
  exact ⟨q,h.mem_toFinset.mpr hq,g,eq⟩

#print axioms atlas_minimal_cover
end Q473Plus.Effect.Atlas.Query

