import Mathlib
import Q473Plus.Effect.TableDegree

namespace Q473.CE74.Zero1546

open CategoryTheory CategoryTheory.Limits
open Q473Plus.Effect Q473Plus.Effect.RankTables Q473Plus.Effect.CornerTransport

/-- The zero object has only the zero endomorphism, including its identity. -/
theorem zero_end {C : Type*} [Category C] [Preadditive C] {Z : C} (hz : IsZero Z) :
    Subsingleton (Z ⟶ Z) ∧ (𝟙 Z : Z ⟶ Z) = 0 :=
  ⟨⟨fun f g => hz.eq_of_src f g⟩, hz.eq_of_src _ _⟩

variable {R : Type*} [Ring R] [Subsingleton R]

def emptyCoordinates (R : Type*) [Ring R] [Subsingleton R] : Coordinates (1 : R) 0 where
  encode := 0
  decode := 0
  roundtrip := fun _ => Subsingleton.elim _ _
  project := fun _ => Subsingleton.elim _ _
  action := fun _ => 0
  right := fun _ _ => Subsingleton.elim _ _

/-- Prepend the unique empty multiplication table independently of the
positive-rank input filter. -/
def withZero (catalog : List (Σ k, ProductTable k)) : List (Σ k, ProductTable k) :=
  ⟨0, 0⟩ :: catalog

theorem zero_catalog (catalog : List (Σ k, ProductTable k)) (D : Coordinates (1 : R) 0) :
    regularCoefficients D = (0 : ProductTable 0) ∧
    (⟨0, regularCoefficients D⟩ : Σ k, ProductTable k) ∈ withZero catalog ∧
    (tableTrace (regularCoefficients D)).det = 1 ∧
    (∀ k (T : ProductTable k), (⟨k, T⟩ : Σ n, ProductTable n) ∈ catalog → (⟨k, T⟩ : Σ n, ProductTable n) ∈ withZero catalog) := by
  have h : regularCoefficients D = (0 : ProductTable 0) := Subsingleton.elim _ _
  refine ⟨h, ?_, Matrix.det_isEmpty, ?_⟩
  · rw [h]
    exact List.mem_cons_self
  · exact fun _ _ hm => List.mem_cons_of_mem _ hm

/-- The same rank-zero coordinates and the unique module occur together.
The last two clauses use the surjectivity and kernel convention of regular_degree. -/
theorem zero_model (R : Type*) [Ring R] [Subsingleton R]
    (M : Type*) [AddCommGroup M] [Module R M] (catalog : List (Σ k, ProductTable k)) :
    (∃ D : Coordinates (1 : R) 0,
      (⟨0, regularCoefficients D⟩ : Σ k, ProductTable k) ∈ withZero catalog ∧
      (tableTrace (regularCoefficients D)).det = 1) ∧
    Subsingleton M ∧ Nonempty (M ≃+ (Fin 0 → ℤ)) ∧
    Function.Surjective (fun x : M => (1 : R) • x) ∧
    {x : M | (1 : R) • x = x ∧ (1 : R) • x = 0}.Finite ∧
    {x : M | (1 : R) • x = x ∧ (1 : R) • x = 0}.ncard = 1 := by
  have hz (x : M) : x = 0 := by
    calc
      x = (1 : R) • x := (one_smul R x).symm
      _ = (0 : R) • x := by rw [show (1 : R) = 0 from Subsingleton.elim _ _]
      _ = 0 := zero_smul R x
  letI : Subsingleton M := ⟨fun x y => (hz x).trans (hz y).symm⟩
  have hk : {x : M | (1 : R) • x = x ∧ (1 : R) • x = 0} = {0} := by
    ext x
    simp
  obtain ⟨_, hm, hd, _⟩ := zero_catalog catalog (emptyCoordinates R)
  refine ⟨⟨emptyCoordinates R, hm, hd⟩, inferInstance, ?_, fun x => ⟨x, one_smul R x⟩, ?_⟩
  · exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => Subsingleton.elim _ _ }⟩
  · rw [hk]
    exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

end Q473.CE74.Zero1546
