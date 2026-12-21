import CadIncidenceStabilizer

namespace Q473Plus.Cad

variable {R A ι G H : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Group G] [Group H]

local notation "L" => AlgebraicClosure (FractionRing R)

theorem incidence_action_commutes
    (a : A →+* L)
    (ha : ∀ r, a (algebraMap R A r) =
      algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r))
    (f : G →* Frames ι H) (i : ι)
    (γ : (L ≃ₐ[incidenceField (FractionRing R) a] L) →* G)
    (coordinates : ι → (R →+* L)) (inj : Function.Injective coordinates)
    (mark : ∀ r, coordinates i r = a (algebraMap R A r))
    (equiv : ∀ s j r, coordinates (f (γ s) • j) r = s (coordinates j r))
    (ρ : (L ≃ₐ[FractionRing R] L) →* H)
    (cmp : ∀ s, (frameStalk ι H).act (f (γ s)) i = ρ (s.restrictScalars (FractionRing R)))
    (b : ι → H) (s : L ≃ₐ[incidenceField (FractionRing R) a] L) :
    f (γ s) • i = i ∧
    b (f (γ s) • i) * (frameStalk ι H).act (f (γ s)) i =
      MulAut.conj (b i) (ρ (s.restrictScalars (FractionRing R))) * b i := by
  obtain ⟨fix, changeBasis⟩ := incidence_frame_stabilizer a ha f i γ coordinates inj mark equiv
  constructor
  · exact fix (show f (γ s) ∈ (f.comp γ).range from ⟨s,rfl⟩)
  · have h := congrArg (fun x => x * b i) (changeBasis s b)
    simpa only [mul_assoc, inv_mul_cancel, mul_one, cmp] using h

end Q473Plus.Cad
