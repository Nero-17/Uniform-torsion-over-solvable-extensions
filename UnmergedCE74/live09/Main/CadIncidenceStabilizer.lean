import CadGenericMark

namespace Q473Plus.Cad

variable {R A ι G H : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Group G] [Group H]

local notation "L" => AlgebraicClosure (FractionRing R)

theorem incidence_frame_stabilizer
    (a : A →+* L)
    (ha : ∀ r, a (algebraMap R A r) =
      algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r))
    (f : G →* Frames ι H) (i : ι)
    (γ : (L ≃ₐ[incidenceField (FractionRing R) a] L) →* G)
    (coordinates : ι → (R →+* L)) (inj : Function.Injective coordinates)
    (mark : ∀ r, coordinates i r = a (algebraMap R A r))
    (equiv : ∀ s j r, coordinates (f (γ s) • j) r = s (coordinates j r)) :
    (f.comp γ).range ≤ MulAction.stabilizer (Frames ι H) i ∧
    ∀ (s : L ≃ₐ[incidenceField (FractionRing R) a] L) (b : ι → H),
      b (f (γ s) • i) * (frameStalk ι H).act (f (γ s)) i * (b i)⁻¹ =
        MulAut.conj (b i) ((frameStalk ι H).act (f (γ s)) i) := by
  have marked := fun r => (mark r).trans (ha r)
  constructor
  · rintro _ ⟨s,rfl⟩
    change f (γ s) • i = i
    exact generic_mark_fixed473 (algebraMap R (FractionRing R)) coordinates inj i
      (f (γ s) • i) marked (s.restrictScalars (FractionRing R)) (equiv s i)
  · intro s b
    exact generic_mark_frame473 (algebraMap R (FractionRing R)) coordinates inj i
      marked (s.restrictScalars (FractionRing R)) (f (γ s)) (equiv s i) b

end Q473Plus.Cad
