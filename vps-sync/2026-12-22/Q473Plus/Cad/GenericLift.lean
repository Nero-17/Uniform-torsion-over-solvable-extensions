import Q473Plus.Cad.DenseEvaluation

namespace Q473Plus.Cad
variable {R K A L G Γ ι : Type} [CommRing R] [Field K] [Algebra R K]
  [CommRing A] [Algebra R A] [Field L] [Algebra K L]
  [Group G] [Group Γ] [MulAction G ι]

def incidenceField (K : Type) [Field K] [Algebra K L] (a : A →+* L) :
    IntermediateField K L := IntermediateField.adjoin K (Set.range a)

theorem genericLift (ρ : (L ≃ₐ[K] L) →* Γ) (B : StalkAction G Γ ι) (i : ι)
    (point : ∀ a : A →+* L,
      (∀ r, a (algebraMap R A r) = algebraMap K L (algebraMap R K r)) →
      ∃ γ : (L ≃ₐ[incidenceField K a] L) →* G,
        (∀ s, γ s • i = i) ∧
        (∀ s, B.act (γ s) i = ρ (s.restrictScalars K)))
    (E : IntermediateField K L) [FiniteDimensional K E]
    (q : A →+* E) (hq : ∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) :
    ∃ lift : E.fixingSubgroup →* MulAction.stabilizer G i,
      ∀ h : E.fixingSubgroup, B.onBlock i (lift h) = ρ h := by
  let a := E.val.toRingHom.comp q
  have ha (r : R) : a (algebraMap R A r) = algebraMap K L (algebraMap R K r) := by
    change E.val (q (algebraMap R A r)) = _
    rw [hq,E.val.commutes]
  obtain ⟨γ,fix,compare⟩ := point a ha
  have le : incidenceField K a ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z,rfl⟩
    exact (q z).property
  have sub : E.fixingSubgroup ≤ (incidenceField K a).fixingSubgroup := by
    intro s hs
    rw [IntermediateField.mem_fixingSubgroup_iff] at hs ⊢
    exact fun x hx => hs x (le hx)
  let t := (incidenceField K a).fixingSubgroupEquiv.toMonoidHom.comp (Subgroup.inclusion sub)
  refine ⟨(γ.comp t).codRestrict (MulAction.stabilizer G i) (fun h => fix (t h)), ?_⟩
  intro h
  exact compare (t h)

end Q473Plus.Cad

