import Q473Plus.Effect.FibreTower

namespace Q473Plus.Effect.Payload.GeometricFamily.Tower
open CategoryTheory AlgebraicGeometry

theorem sample_extension_fibre_occurs {K : Type} [Field K] {F : GeometricFamily K}
    (T : Tower F) (V : ∀ i, Set ↥(T.W i))
    {b : Spec (CommRingCat.of K) ⟶ F.B} {k : ℕ} (s : Fin k ↪ F.points b)
    (hb : F.valid b) (xs : List ℕ) (good : T.good V s xs) :
    ∃ a : Finset ℕ, (∀ x, x ∈ a ↔ ∃ h : ∀ y ∈ x :: xs, y < k,
      (T.tuple s (x :: xs) h).val (IsLocalRing.closedPoint K) ∈ (T.fibrePart V xs.length).total) ∧
      (T.fibrePart V xs.length).occurs a.card := by
  classical
  obtain ⟨h, hit⟩ := good
  refine ⟨(Finset.range k).filter (fun x => ¬ T.good V s (x :: xs)), ?_, ?_⟩
  · intro x
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, bad⟩
      have ext : ∀ y ∈ x :: xs, y < k := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact h y hy
      exact ⟨ext, fun mem => bad ⟨ext, mem⟩⟩
    · rintro ⟨ext, outside⟩
      exact ⟨ext x (List.mem_cons_self ..), fun ⟨_, mem⟩ => outside mem⟩
  · apply T.bad_sample V s hb xs h hit
    · exact fun _ ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    · exact fun _ ha => (Finset.mem_filter.mp ha).2

end Q473Plus.Effect.Payload.GeometricFamily.Tower
