import Q473Plus.Effect.DeterminantSections
import Q473Plus.Effect.PositiveWord
import Q473Plus.Effect.SmoothTensorImage

namespace Q473Plus.Effect.Degree
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e : ℕ}

def determinantField (k : Type) [Field k] [Algebra k K] {ι : Type} (v : ι → K) :=
  IntermediateField.adjoin k (Set.range fun p : ι × ι => v p.1 / v p.2)

theorem big_determinant (ht : ¬ Algebra.IsAlgebraic k K) (h : bigTensorSystem k K e) :
    ∃ (n m : Fin e → ℕ) (x : ∀ i, Fin (n i) → K) (c : Fin e → K),
      0 < ∑ i, m i * n i ∧ productWord k m x c ≠ 0 ∧
      regularProduct k m x c 1 ∧ (∀ i j, regularProduct k m x c (x i j)) ∧
      Algebra.IsAlgebraic (determinantField k (ratioGenerators x)) K ∧
      ∀ (A : Subring K) [IsFractionRing A K],
        let v := ratioGenerators x
        let M := Submodule.span A (Set.range v)
        ∃ (s : Option (Σ i, Fin (n i)) → Module.Dual A (Module.Dual A M)),
          (∀ i, s i = Module.Dual.eval A M ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩) ∧
          (∀ i, s i = 0 ↔ v i = 0) ∧
          (∀ i j (a b : A), a • s i = b • s j ↔ (a : K) * v i = (b : K) * v j) := by
  obtain ⟨n,m,x,c,hm,hn,h0,h1,ha⟩ := h
  refine ⟨n,m,x,c,positive_word n m x hm ha ht,hn,h0,h1,?_,
    fun A _ => determinant_sections (ratioGenerators x) A ⟨none,rfl⟩⟩
  let F := IntermediateField.adjoin k (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)
  let L := determinantField k (ratioGenerators x)
  have le : F ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(some p,none),div_one _⟩
  letI : Algebra F L := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) (L := L) (A := K)
end Q473Plus.Effect.Degree
