import Q473Plus.Cad.GenericLift

namespace Q473Plus.Cad
variable {R K A L G Γ ι : Type} [CommRing R] [Field K] [Algebra R K]
  [CommRing A] [Algebra R A] [Field L] [Algebra K L]
  [Group G] [Group Γ] [MulAction G ι]

theorem genericMarkedLift (ρ : (L ≃ₐ[K] L) →* Γ) (B : StalkAction G Γ ι) (i : ι)
    (point : ∀ a : A →+* L,
      (∀ r, a (algebraMap R A r) = algebraMap K L (algebraMap R K r)) →
      ∃ γ : (L ≃ₐ[incidenceField K a] L) →* G,
        ∃ coordinates : ι → (R →+* L),
        Function.Injective coordinates ∧
        (∀ r, coordinates i r = a (algebraMap R A r)) ∧
        (∀ s j r, coordinates (γ s • j) r = s (coordinates j r)) ∧
        (∀ s, B.act (γ s) i = ρ (s.restrictScalars K)))
    (E : IntermediateField K L) [FiniteDimensional K E]
    (q : A →+* E) (hq : ∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) :
    ∃ lift : E.fixingSubgroup →* MulAction.stabilizer G i,
      ∀ h : E.fixingSubgroup, B.onBlock i (lift h) = ρ h := by

  refine genericLift ρ B i ?_ E q hq
  intro a ha
  obtain ⟨γ,coordinates,inj,mark,perm,compare⟩ := point a ha
  refine ⟨γ,?_,compare⟩
  intro s
  apply inj
  ext r
  rw [perm,mark,ha]
  exact (s.restrictScalars K).commutes (algebraMap R K r)

end Q473Plus.Cad


