import Mathlib
namespace Q473Plus.Cad

theorem finite_summand_images {A I S : Type*}
    (ambient : Set A) (hambient : ambient.Finite)
    (pieces : A → Multiset I) (reconstruct : A → Multiset I → S)
    (images : Set S)
    (himages : ∀ s ∈ images, ∃ a ∈ ambient,
      ∃ m ≤ pieces a, reconstruct a m = s) :
    images.Finite := by
  classical
  have hfinite : (⋃ a ∈ ambient,
      reconstruct a '' (↑(pieces a).powerset.toFinset : Set (Multiset I))).Finite :=
    hambient.biUnion fun a _ =>
      (pieces a).powerset.toFinset.finite_toSet.image (reconstruct a)
  apply hfinite.subset
  intro s hs
  obtain ⟨a, ha, m, hm, rfl⟩ := himages s hs
  exact Set.mem_iUnion₂.mpr ⟨a, ha, m, by
    simpa only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset] using hm,
    rfl⟩

end Q473Plus.Cad
