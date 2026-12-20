import Q473SamplesSubembeddingTerminal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
noncomputable section
open scoped Classical

theorem sampleImageEnumeration {α : Type*} {k : ℕ} (f : α → Fin k) :
    ∃ (r : ℕ) (e : Fin r ↪ Fin k) (label : α → Fin r),
      Function.Surjective label ∧ (∀ x, e (label x) = f x) ∧
      Set.range e = Set.range f := by
  letI : Fintype ↥(Set.range f) := Fintype.ofFinite _
  let E := Fintype.equivFin ↥(Set.range f)
  let e : Fin (Fintype.card ↥(Set.range f)) ↪ Fin k :=
    ⟨fun j => (E.symm j).val, fun _ _ h => E.symm.injective (Subtype.ext h)⟩
  let label : α → Fin (Fintype.card ↥(Set.range f)) :=
    fun x => E ⟨f x, x, rfl⟩
  have surj : Function.Surjective label := by
    intro j
    obtain ⟨x, hx⟩ := (E.symm j).property
    refine ⟨x, ?_⟩
    apply E.symm.injective
    unfold label
    rw [E.symm_apply_apply]
    exact Subtype.ext hx
  have eq (x : α) : e (label x) = f x := by
    change (E.symm (E ⟨f x, x, rfl⟩)).val = f x
    rw [E.symm_apply_apply]
  refine ⟨_, e, label, surj, eq, ?_⟩
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨x, rfl⟩ := surj j
    exact ⟨x, (eq x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨label x, eq x⟩

theorem Stage.finiteImageTerminal {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k)
    {α : Type*} (f : α → Fin k) :
    ∃ (r : ℕ) (e : Fin r ↪ Fin k) (label : α → Fin r),
      Function.Surjective label ∧ Set.range e = Set.range f ∧
      (∀ x, (e.trans points) (label x) = points (f x)) ∧
      ∀ xs : List α, xs.length ≤ n →
        ((xs.map label).map (fun j => (e j).val) = xs.map (fun x => (f x).val)) ∧
        (¬ a.family.powers.good s.V (e.trans points)
          ((xs.map label).map Fin.val).reverse) ∧
        (¬ a.family.powers.good s.V points (xs.map (fun x => (f x).val)).reverse) := by
  obtain ⟨r, e, label, surj, eq, image⟩ := sampleImageEnumeration f
  refine ⟨r, e, label, surj, image, fun x => congrArg points (eq x), ?_⟩
  intro xs le
  have coord : (xs.map label).map (fun j => (e j).val) =
      xs.map (fun x => (f x).val) := by
    simp only [List.map_map, Function.comp_def, eq]
  have sub := s.subembeddingTerminalPrefixes h points hb e avoid small
    (xs.map label) (by simpa only [List.length_map] using le)
  refine ⟨coord, sub, ?_⟩
  intro good
  apply sub
  have rel := a.family.powers.good_subembedding points e s.V (xs.map label).reverse
  simp only [List.map_reverse, coord] at rel
  exact rel.mpr good

#print axioms Stage.finiteImageTerminal
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
