import Q473.Variety.Points
import Q473.Variety.CM
import Q473.Division.RangeTower
import Q473.Division.LayerOpen
import Q473.Division.GaloisPairing
import Q473.Division.NumberFieldBound

/-! # Division fields of the canonical action on geometric points -/

noncomputable section

namespace Q473.Division
open Q473.Variety IntermediateField

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime]

abbrev torsionAction (n : ℕ) :
    Field.absoluteGaloisGroup K →* Equiv.Perm (geomLayer A.Points p n) :=
  geomLayerAction (Field.absoluteGaloisGroup K) A.Points p n

def divisionField : IntermediateField K (AlgebraicClosure K) :=
  fixedField (divisionKernel (torsionAction A p))

def primeRootsField (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    IntermediateField K (AlgebraicClosure K) :=
  fixedField (primeCyclotomic K p).ker

/-- The Galois action over the p-th roots of unity, modulo the kernel on
all division layers, has only p-groups as finite continuous quotients. -/
def RasmussenTamagawaCondition : Prop :=
  primeRootsField K p ≤ divisionField A p ∧
  ProPOver.{0,0} p (primeCyclotomic K p).ker (divisionKernel (torsionAction A p))

theorem divisionField_eq_iSup
    (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (hopen : ∀ x : A.Points, IsOpen {s : Field.absoluteGaloisGroup K | s • x = x}) :
    divisionField A p = ⨆ n, fixedField (torsionAction A p n).ker := by
  letI := hfin
  exact fixedField_iInf_ker (torsionAction A p)
    (fun n => geomLayerAction_ker_isClosed (Field.absoluteGaloisGroup K) A.Points p n hopen)

theorem torsionAction_proP_iff
    (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (hopen : ∀ x : A.Points, IsOpen {s : Field.absoluteGaloisGroup K | s • x = x}) :
    ProPOver.{0,0} p (primeCyclotomic K p).ker (divisionKernel (torsionAction A p)) ↔
      LevelProP p (primeCyclotomic K p) (torsionAction A p) := by
  letI := hfin
  letI : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  letI : CompactSpace (primeCyclotomic K p).ker :=
    isCompact_iff_compactSpace.mp (isClosed_ker_primeCyclotomic K p).isCompact
  exact proPOver_iff_levels (primeCyclotomic K p) (torsionAction A p)
    (geomLayerAction_ker_antitone _ _ p)
    (fun n => geomLayerAction_ker_isOpen _ _ p n hopen)
    (fun n => geomLayerAction_ker_isClosed _ _ p n hopen)

theorem primeRootsField_le_of_pairing
    (he : HasPrimeEquivariantPairing (MonoidHom.id (Field.absoluteGaloisGroup K))
      (torsionAction A p) p) :
    primeRootsField K p ≤ divisionField A p :=
  IntermediateField.fixedField_le he.ker_le

theorem prime_le_of_no_cm {d : ℕ}
    (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (hopen : ∀ x : A.Points, IsOpen {s : Field.absoluteGaloisGroup K | s • x = x})
    (ht : ∃ x : A.Points, x ≠ 0 ∧ p • x = 0)
    (hno : NoGeometricCMFactor A)
    (hprime : NoGeometricCMFactor A → ∀ x : A.Points, x ≠ 0 → p • x = 0 →
      (∃ h, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) → p ≤ d)
    (hp : RasmussenTamagawaCondition A p) : p ≤ d := by
  letI := hfin 0
  obtain ⟨x, hx, hx0⟩ := ht
  obtain ⟨h, hh⟩ := ((torsionAction_proP_iff A p hfin hopen).mp hp.2).first_layer
  apply hprime hno x hx hx0
  refine ⟨h, fun s hs => ?_⟩
  exact congrArg Subtype.val (hh s hs ⟨x, by simpa using hx0⟩)

end Q473.Division
