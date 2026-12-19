import Q473.Division.VarietyTower
import Q473.Division.CMRange
import Q473.Division.EndomorphismField

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime]

theorem range_proP (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (hopen : ∀ x : A.Points, IsOpen {s : Field.absoluteGaloisGroup K | s • x = x})
    (hp : RasmussenTamagawaCondition A p)
    (H : Subgroup (Field.absoluteGaloisGroup K))
    (hc : IsClosed (H : Set (Field.absoluteGaloisGroup K)))
    (S : AddSubgroup A.Points) (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) :
    ProPOver.{0,0} p ((primeCyclotomic K p).comp H.subtype).ker
      (divisionKernel (rangeLayerAction H S hS p)) := by
  letI := hfin
  letI : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  letI : CompactSpace ((primeCyclotomic K p).comp H.subtype).ker :=
    isCompact_iff_compactSpace.mp
      ((isClosed_ker_primeCyclotomic K p).preimage
        (continuous_subtype_val : Continuous (fun x : H => (x : Field.absoluteGaloisGroup K)))).isCompact
  apply (proPOver_iff_levels ((primeCyclotomic K p).comp H.subtype)
    (rangeLayerAction H S hS p) (rangeLayerAction_ker_antitone H S hS p)
    (fun n => rangeLayerAction_ker_isOpen H S hS p n hopen)
    (fun n => rangeLayerAction_ker_isClosed H S hS p n hopen)).mpr
  apply ((torsionAction_proP_iff A p hfin hopen).mp hp.2).subvariety H.subtype
  intro n s hs
  have h : torsionAction A p n s = 1 := MonoidHom.mem_ker.mp hs
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  apply (rangeInclusion S p n).injective
  rw [rangeInclusion_equivariant]
  exact congrArg (fun t : Equiv.Perm (geomLayer A.Points p n) => t (rangeInclusion S p n x)) h

/-- Lombardo's bound on geometrically simple CM images, expressed on the
geometric points of the image over the field fixed by H. The image form
uses descent of a Galois-stable abelian subvariety and invariance of CM
under isogeny. -/
def LombardoOnImages (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (H : Subgroup (Field.absoluteGaloisGroup K)), IsClosed (H : Set (Field.absoluteGaloisGroup K)) →
    FiniteDimensional K (fixedField H) →
    ∀ b, Module.finrank ℚ (fixedField H) ≤ b →
    ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∀ hS : ∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range,
        divisionKernel (rangeLayerAction H f.range hS p) ≤
          ((primeCyclotomic K p).comp H.subtype).ker →
        ProPOver.{0,0} p ((primeCyclotomic K p).comp H.subtype).ker
          (divisionKernel (rangeLayerAction H f.range hS p)) → p ≤ bound b B.dim

/-- Splitting and multiplication on the geometric source are the
Poincaré reducibility and divisibility inputs. -/
structure ImageGeometry (H : Subgroup (Field.absoluteGaloisGroup K)) : Prop where
  divisible : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
    ∀ n : ℕ, 0 < n → Function.Surjective
      (fun x : B.sections (CMBasePoint (AlgebraicClosure K)) => n • x)
  split : ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
    ∃ (n : ℕ) (u : A.Points →+ A.Points), 0 < n ∧
      (∀ s ∈ H, ∀ x, u (s • x) = s • u x) ∧
      u.range ≤ f.range ∧ ∀ x, u (f x) = n • f x
  dim_le : ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 → B.dim ≤ A.dim
  pairing : ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
    ∀ hS : ∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range,
      HasPrimeEquivariantPairing H.subtype (rangeLayerAction H f.range hS p) p

/-- Uniform prime bound on the canonical Galois action. No abstract CM
factor or collection of torsion embeddings is assumed. -/
theorem variety_rasmussen_tamagawa (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (primeBound lombardo : ℕ → ℕ → ℕ)
    (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (hopen : ∀ x : A.Points, IsOpen {s : Field.absoluteGaloisGroup K | s • x = x})
    (ht : ∃ x : A.Points, x ≠ 0 ∧ p • x = 0)
    (hprime : NoGeometricCMFactor A → ∀ x : A.Points, x ≠ 0 → p • x = 0 →
      (∃ h, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) →
        p ≤ primeBound A.dim d)
    {D : Type*} [Group D] [TopologicalSpace D] [T1Space D]
    (ρ : Field.absoluteGaloisGroup K →* D) (hρ : Continuous ρ)
    (red : ρ.range → Fin ((2 * A.dim)^2) → Fin ((2 * A.dim)^2) → ZMod 3)
    (hred : Function.Injective red)
    (himage : ImageGeometry A p ρ.ker)
    (hLombardo : LombardoOnImages A p lombardo)
    (hp : RasmussenTamagawaCondition A p) :
    p ≤ divisionPrimeBound A.dim d (3 ^ (((2 * A.dim)^2)^2))
      (primeBound A.dim d) lombardo := by
  classical
  by_cases hno : NoGeometricCMFactor A
  · exact le_max_of_le_left (prime_le_of_no_cm A p hfin hopen ht hno hprime hp)
  obtain ⟨B, f, _, u, hB, hdim, hrep, hf, _, hu, hrange, _, _⟩ :=
    exists_projector_range_of_not_noGeometricCMFactor hno
      (fun u => ∀ s ∈ ρ.ker, ∀ x, u (s • x) = s • u x)
      himage.divisible himage.split
  have hS : ∀ s ∈ ρ.ker, ∀ x ∈ f.range, s • x ∈ f.range := by
    rw [← hrange]
    rintro s hs _ ⟨x, rfl⟩
    exact ⟨s • x, hu s hs x⟩
  obtain ⟨hc, hi, hb⟩ := endomorphismField_index_bound ρ hρ _ red hred
  have hdeg := (absolute_degree_fixedField ρ.ker hc).trans_le (Nat.mul_le_mul hd hb)
  have hroots := (himage.pairing B f hB hrep hf hS).ker_le
  have hpro := range_proP A p hfin hopen hp ρ.ker hc f.range hS
  have hbound := hLombardo ρ.ker hc (finiteDimensional_fixedField_of_finiteIndex _ hc hi)
    _ hdeg B f hB hrep hf hS hroots hpro
  apply le_max_of_le_right
  exact hbound.trans (Finset.le_sup (f := lombardo (d * 3 ^ (((2 * A.dim)^2)^2)))
    (Finset.mem_Icc.mpr ⟨hdim, himage.dim_le B f hB hrep hf⟩))

end Q473.Division
