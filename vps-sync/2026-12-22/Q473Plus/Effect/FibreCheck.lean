import Q473Plus.Effect.ProjectionChecks

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {P : Ranked K → Prop} (a : Subtype P)

/-- The ambient schemes and both structure maps are fixed at level i. -/
noncomputable def fibreFrame (i : ℕ) (U : Set ↥(a.val.family.powers.W i))
    (Z : Set ↥(a.val.family.powers.W (i+1))) : GeometricFamily K where
  X := a.val.family.powers.W (i+1)
  B := a.val.family.powers.W i
  π := a.val.family.powers.p i
  t := a.val.family.powers.q i ≫ a.val.family.t
  base := U
  total := Z

theorem fibreFrame_eq (V : ∀ i, Set ↥(a.val.family.powers.W i)) (i : ℕ)
    (U : Set ↥(a.val.family.powers.W i)) (Z : Set ↥(a.val.family.powers.W (i+1))) :
    fibreFrame a i U Z = a.val.family.powers.fibrePart V i ↔
      U = V i ∧ Z = (V (i+1))ᶜ := by
  constructor
  · intro h
    have hb : ∀ x y : GeometricFamily K, x = y → HEq x.base y.base := by
      rintro x _ rfl
      exact HEq.rfl
    have ht : ∀ x y : GeometricFamily K, x = y → HEq x.total y.total := by
      rintro x _ rfl
      exact HEq.rfl
    exact ⟨eq_of_heq (hb _ _ h), eq_of_heq (ht _ _ h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable {n : ℕ}

/-- The first test rejects candidates with different ambient data. The two
remaining tests compare subsets only within the matching ambient schemes. -/
def fibreTest (matching baseTest totalTest : Fin n → Subtype P → Bool)
    (i : Fin n) (b : Subtype P) : Bool :=
  matching i b && (baseTest i b && totalTest i b)

theorem fibreTest_iff (V : ∀ i, Set ↥(a.val.family.powers.W i))
    (matching baseTest totalTest : Fin n → Subtype P → Bool)
    (U : ∀ i : Fin n, Subtype P → Set ↥(a.val.family.powers.W i.val))
    (Z : ∀ i : Fin n, Subtype P → Set ↥(a.val.family.powers.W (i.val+1)))
    (frame : ∀ i b, matching i b = true →
      b.val.family = fibreFrame a i.val (U i b) (Z i b))
    (recognize : ∀ (i : Fin n) (b : Subtype P) S T,
      b.val.family = fibreFrame a i.val S T → matching i b = true)
    (base_ok : ∀ i b, matching i b = true → (baseTest i b = true ↔ U i b = V i.val))
    (total_ok : ∀ i b, matching i b = true →
      (totalTest i b = true ↔ Z i b = (V (i.val+1))ᶜ)) :
    ∀ i b, fibreTest matching baseTest totalTest i b = true ↔
      b.val.family = a.val.family.powers.fibrePart V i.val := by
  intro i b
  simp only [fibreTest, Bool.and_eq_true_iff]
  constructor
  · rintro ⟨hm, hu, hz⟩
    exact (frame i b hm).trans ((fibreFrame_eq a V i.val _ _).mpr
      ⟨(base_ok i b hm).mp hu, (total_ok i b hm).mp hz⟩)
  · intro h
    have hm := recognize i b (V i.val) (V (i.val+1))ᶜ h
    have hs := (fibreFrame_eq a V i.val _ _).mp ((frame i b hm).symm.trans h)
    exact ⟨hm, (base_ok i b hm).mpr hs.1, (total_ok i b hm).mpr hs.2⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

