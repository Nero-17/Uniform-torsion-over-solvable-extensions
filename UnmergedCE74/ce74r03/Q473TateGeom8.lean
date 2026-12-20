import Q473TateActual7
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Q473Plus.Cad.Fiber7

open scoped QuotientGroup

/-- A nonempty finite type affine chart in a fibre admits a geometric
point. The coordinate algebra may have nilpotents. -/
theorem affine_geometric_point8 (K B : Type) [Field K] [IsAlgClosed K]
    [CommRing B] [Nontrivial B] [Algebra K B] [Algebra.FiniteType K B] :
    Nonempty (B →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  haveI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let u : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨u.comp (Ideal.Quotient.mkₐ K m)⟩

/-- Evaluate the fibre chart at a closed point, then lift the entire
compatible system using surjectivity of multiplication by three. -/
theorem geometric_three_surjective8 (K : Type) [Field K] [IsAlgClosed K]
    {M : Type*} [AddCommGroup M] (B : M → Type)
    [∀ a, CommRing (B a)] [∀ a, Nontrivial (B a)]
    [∀ a, Algebra K (B a)] [∀ a, Algebra.FiniteType K (B a)]
    (point : ∀ a, (B a →ₐ[K] K) → M)
    (fibre : ∀ a v, (3 : ℕ) • point a v = a) :
    Function.Surjective (fun x : M => (3 : ℕ) • x) ∧
    Function.Surjective (fun x : compatible 3 M => x.val 1) := by
  have div3 : Function.Surjective (fun x : M => (3 : ℕ) • x) := by
    intro a
    obtain ⟨v⟩ := affine_geometric_point8 K (B a)
    exact ⟨point a v, fibre a v⟩
  exact ⟨div3, levelOne_surjective div3⟩

end Q473Plus.Cad.Fiber7
