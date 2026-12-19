import Q473.CountBridge.Uniform

/-! # Counting marked polarizations over variable fields containing a fixed field -/

open AlgebraicGeometry CategoryTheory Q473.Height

namespace Q473.CountBridge

universe u

/-- A chosen primitive value of the level pairing in the marking field
determines an embedding of the fixed cyclotomic field. The associated
algebra structure is compatible with the given rational structure. -/
theorem cyclotomic_marking_algebra (N : ℕ) [NeZero N]
    (k L : Type*) [Field k] [Field L] [Algebra ℚ k] [Algebra ℚ L]
    [IsCyclotomicExtension {N} ℚ k] (ζ : L) (hζ : IsPrimitiveRoot ζ N) :
    ∃ a : Algebra k L, letI := a
      IsScalarTower ℚ k L ∧ algebraMap k L (IsCyclotomicExtension.zeta N ℚ k) = ζ := by
  let E := (IsCyclotomicExtension.zeta_spec N ℚ k).embeddingsEquivPrimitiveRoots
    L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  let z : ↥(primitiveRoots N L) := ⟨ζ, (mem_primitiveRoots (NeZero.pos N)).mpr hζ⟩
  let f : k →ₐ[ℚ] L := E.symm z
  letI : Algebra k L := f.toRingHom.toAlgebra
  refine ⟨inferInstance, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq (fun q => (f.commutes q).symm)
  · exact congrArg (fun w : ↥(primitiveRoots N L) => w.val) (E.apply_symm_apply z)

variable {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] [FiniteDimensional ℚ k]
    {Y : Scheme.{u}} {ι : Type*}
    {admissible : Problem k → Prop} {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop}

/-- The moduli scheme may be defined over a fixed cyclotomic field.
Each marking field carries its chosen embedding of that field.
Only the absolute degree of the marking field enters the budget. -/
theorem polarPoints_of_geometry (y : Y ⟶ ptSpec k)
    (L : ι → Type u) [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
    [∀ i, Algebra k (L i)] [∀ i, IsScalarTower ℚ k (L i)]
    [∀ i, FiniteDimensional ℚ (L i)] (d m : ℕ)
    (models : HasEligibleWeilModels y (d * m) admissible)
    (geometry : HasStratifications admissible target) (lang : LangFor target) :
    ∃ C : ℕ, ∀ i, Module.finrank ℚ (L i) ≤ d * m →
      PointBound (FieldPoints y (L i)) C := by
  obtain ⟨C, hC⟩ := bounded_degree_of_geometry y (d * m) models geometry lang
  refine ⟨C, ?_⟩
  intro i hi
  letI : FiniteDimensional k (L i) := Module.Finite.of_restrictScalars_finite ℚ k (L i)
  apply hC (L i)
  calc
    Module.finrank k (L i) = 1 * Module.finrank k (L i) := (one_mul _).symm
    _ ≤ Module.finrank ℚ k * Module.finrank k (L i) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Module.finrank_pos)
    _ = Module.finrank ℚ (L i) := Module.finrank_mul_finrank ℚ k (L i)
    _ ≤ d * m := hi

/-- The point bound for the polarized family also applies to a type of
isomorphism classes on which the moduli map separates classes. -/
theorem polarClasses_of_geometry (y : Y ⟶ ptSpec k)
    (L : ι → Type u) [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
    [∀ i, Algebra k (L i)] [∀ i, IsScalarTower ℚ k (L i)]
    [∀ i, FiniteDimensional ℚ (L i)] (d m : ℕ)
    (models : HasEligibleWeilModels y (d * m) admissible)
    (geometry : HasStratifications admissible target) (lang : LangFor target)
    (objects : ι → Type*) (iso : ∀ i, Setoid (objects i))
    (classify : ∀ i, objects i → FieldPoints y (L i))
    (faithful : ∀ i a b, classify i a = classify i b ↔ (iso i).r a b) :
    ∃ C : ℕ, ∀ i, Module.finrank ℚ (L i) ≤ d * m →
      PointBound (Quotient (iso i)) C := by
  obtain ⟨C, hC⟩ := polarPoints_of_geometry y L d m models geometry lang
  refine ⟨C, ?_⟩
  intro i hi
  let ev : Quotient (iso i) → FieldPoints y (L i) :=
    Quotient.lift (classify i) (fun a b h => (faithful i a b).mpr h)
  apply (hC i hi).of_injective ev
  intro x z
  refine Quotient.inductionOn₂ x z ?_
  intro a b hab
  exact Quotient.sound ((faithful i a b).mp hab)

end Q473.CountBridge
