import Q473.Polar.Corners

/-! Descent from a finite list of ambient orders to their corners.
The right-ideal finiteness hypothesis is the required part of
Jordan-Zassenhaus. It is imposed only on the finite list. -/

namespace Q473.Polar

/-- Ambient ring equivalences restrict to corner equivalences. -/
def cornerCongr {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (e : R) :
    ↥(cornerRing e) ≃+* ↥(cornerRing (f e)) where
  toFun x := ⟨f x.val, by
    change f e * f x.val = f x.val ∧ f x.val * f e = f x.val
    have hx : e * x.val = x.val ∧ x.val * e = x.val := x.property
    rw [← map_mul, ← map_mul, hx.1, hx.2]
    exact ⟨rfl, rfl⟩⟩
  invFun y := ⟨f.symm y.val, by
    change e * f.symm y.val = f.symm y.val ∧ f.symm y.val * e = f.symm y.val
    constructor
    · apply f.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      exact y.property.1
    · apply f.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      exact y.property.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

/-- The class of the right ideal alone suffices. The resulting finite
representatives are chosen among the actual corners of the family. -/
theorem finite_corner_representatives {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)]
    (e : ∀ i, R i) (he : ∀ i, e i * e i = e i)
    (s : Set ι) (hs : s.Finite)
    (ambient : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (rightIdeals : ∀ j ∈ s, ∃ t : Set (R j), t.Finite ∧
      ∀ a : R j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, ∃ j ∈ u,
      Nonempty (↥(cornerRing (e i)) ≃+* ↥(cornerRing (e j))) := by
  classical
  haveI : Finite s := hs.to_subtype
  choose reps hfin hcover using fun j : s => rightIdeals j.val j.property
  haveI : ∀ j : s, Finite (reps j) := fun j => (hfin j).to_subtype
  have classify (i : ι) : ∃ c : Σ j : s, ↥(reps j),
      Nonempty (↥(cornerRing (e i)) ≃+* ↥(cornerRing c.2.val)) := by
    obtain ⟨j, hj, ⟨g⟩⟩ := ambient i
    have hge : g (e i) * g (e i) = g (e i) := by rw [← map_mul, he]
    obtain ⟨b, hb, hb', ⟨F⟩⟩ := hcover ⟨j, hj⟩ (g (e i)) hge
    obtain ⟨φ, _⟩ := F.corner_equiv hge hb'
    exact ⟨⟨⟨j, hj⟩, ⟨b, hb⟩⟩, ⟨(cornerCongr g (e i)).trans φ⟩⟩
  choose label hlabel using classify
  have hfinite : (label '' Set.univ).Finite := Set.toFinite _
  obtain ⟨u, _, hu, himage⟩ := hfinite.exists_subset_finite_image_eq
    (f := label) (s := Set.univ) (Set.Subset.refl _)
  refine ⟨u, hu, fun i => ?_⟩
  have hi : label i ∈ label '' u := by
    rw [himage]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨j, hj, heq⟩ := hi
  have hj' := hlabel j
  rw [heq] at hj'
  exact ⟨j, hj, ⟨(Classical.choice (hlabel i)).trans (Classical.choice hj').symm⟩⟩

end Q473.Polar
