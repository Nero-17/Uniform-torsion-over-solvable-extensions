import Q473.Variety.CM
import Q473.Variety.Points

/-! Extracting a geometric CM image and identifying it with a cleared projector image. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Q473.Variety

namespace Q473.Division

variable {K : Type} [Field K] {A : AbelianVariety K}

/-- A nonzero represented map from a geometrically simple CM variety witnesses
the failure of the no-CM hypothesis. Its image on geometric points is nonzero. -/
theorem exists_simpleCM_range_of_not_noGeometricCMFactor (hA : ¬ NoGeometricCMFactor A) :
    ∃ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B ∧ 0 < B.dim ∧
      RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f ∧ f ≠ 0 ∧ f.range ≠ ⊥ := by
  by_contra h
  apply hA
  intro B hB f hrep
  by_contra hf
  apply h
  refine ⟨B, f, hB, hB.1.1, hrep, hf, ?_⟩
  intro hrange
  apply hf
  apply AddMonoidHom.ext
  intro x
  exact AddSubgroup.mem_bot.mp (hrange.le ⟨x, rfl⟩)

section Images

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {n : ℕ}

/-- Surjectivity of multiplication by the denominator identifies the image of
the cleared endomorphism on points. It suffices to know its restriction to the image. -/
theorem cleared_projector_range_eq (f : X →+ Y) (u : Y →+ Y)
    (hdiv : Function.Surjective (fun x : X => n • x))
    (hle : u.range ≤ f.range) (hact : ∀ x, u (f x) = n • f x) :
    u.range = f.range ∧ ∀ y, u (u y) = n • u y := by
  constructor
  · refine le_antisymm hle ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hdiv x
    exact ⟨f z, (hact z).trans (map_nsmul f n z).symm⟩
  · intro y
    have hy : u y ∈ f.range := hle ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    rw [← hx, hact]

/-- A left inverse up to an integer multiple produces a cleared projector. -/
theorem scaled_retraction_range_eq (f : X →+ Y) (r : Y →+ X)
    (hdiv : Function.Surjective (fun x : X => n • x))
    (hret : ∀ x, r (f x) = n • x) :
    (f.comp r).range = f.range ∧ ∀ y, (f.comp r) ((f.comp r) y) = n • (f.comp r) y := by
  apply cleared_projector_range_eq f (f.comp r) hdiv
  · rintro _ ⟨y, rfl⟩
    exact ⟨r y, rfl⟩
  · intro x
    rw [AddMonoidHom.comp_apply, hret, map_nsmul]

end Images

/-- The geometric splitting input specifies a cleared endomorphism with property P,
its image containment, and its action on the CM image. Divisibility gives equality
of the two images and the scaled idempotent identity. -/
theorem exists_projector_range_of_not_noGeometricCMFactor (hA : ¬ NoGeometricCMFactor A)
    (P : (A.Points →+ A.Points) → Prop)
    (hdiv : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
      ∀ n : ℕ, 0 < n → Function.Surjective
        (fun x : B.sections (CMBasePoint (AlgebraicClosure K)) => n • x))
    (hsplit : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∃ (n : ℕ) (u : A.Points →+ A.Points), 0 < n ∧ P u ∧
        u.range ≤ f.range ∧ ∀ x, u (f x) = n • f x) :
    ∃ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
      (n : ℕ) (u : A.Points →+ A.Points),
      SimpleCM B ∧ 0 < B.dim ∧
      RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f ∧ f ≠ 0 ∧ 0 < n ∧ P u ∧
      u.range = f.range ∧ u.range ≠ ⊥ ∧ ∀ y, u (u y) = n • u y := by
  obtain ⟨B, f, hB, hdim, hrep, hf, hrange⟩ :=
    exists_simpleCM_range_of_not_noGeometricCMFactor hA
  obtain ⟨n, u, hn, hu, hle, hact⟩ := hsplit B f hB hrep hf
  obtain ⟨heq, hidem⟩ := cleared_projector_range_eq f u (hdiv B hB n hn) hle hact
  exact ⟨B, f, n, u, hB, hdim, hrep, hf, hn, hu, heq, heq.symm ▸ hrange, hidem⟩

end Q473.Division
