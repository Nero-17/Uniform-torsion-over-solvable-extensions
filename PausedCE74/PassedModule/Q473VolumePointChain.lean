import Q473VolumePointFiltration
open Module
namespace Q473Plus.Cad

variable {K S : Type*} [Field K] [AddCommGroup S] [Module K S]

private def volumeNestedEquiv (A B : Submodule K S) (h : A ≤ B) :
    (A.comap B.subtype) ≃ₗ[K] A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem volume_point_chain_sections [FiniteDimensional K S]
    {C : Type*} [Fintype C] (L : C → Type*) [∀ c, Field (L c)]
    [∀ c, Algebra K (L c)] [∀ c, FiniteDimensional K (L c)]
    (length : C → ℕ) (n : ℕ) (labels : Fin n ≃ Σ c, Fin (length c))
    (V : ℕ → Submodule K S) (start : V 0 = ⊥) (finish : V n = ⊤)
    (inc : ∀ i : Fin n, V i.val ≤ V (i.val + 1))
    (graded : ∀ i : Fin n,
      (↥(V (i.val+1)) ⧸ (V i.val).comap (V (i.val+1)).subtype) ≃ₗ[K] L (labels i).1)
    (p : Polynomial ℝ) (deg : p.natDegree = 0) (m : ℝ)
    (sample : p.eval m = (finrank K S : ℝ)) :
    finrank K S = ∑ c, length c * finrank K (L c) ∧
    ((0 : ℕ).factorial : ℝ) * p.coeff 0 =
      ((∑ c, length c * finrank K (L c) : ℕ) : ℝ) := by
  let A := fun i : Fin n => (V i.val).comap (V (i.val+1)).subtype
  let q := fun i : Fin n => (graded i).toLinearMap.comp (A i).mkQ
  have onto (i : Fin n) : Function.Surjective (q i) :=
    (graded i).surjective.comp (A i).mkQ_surjective
  have ker (i : Fin n) : LinearMap.ker (q i) = A i := by
    ext x
    rw [LinearMap.mem_ker]
    change graded i ((A i).mkQ x) = 0 ↔ _
    rw [← (graded i).map_zero, (graded i).injective.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  let exactStep : ∀ i : Fin n, LinearMap.ker (q i) ≃ₗ[K] V i.val := by
    intro i
    rw [ker i]
    exact volumeNestedEquiv _ _ (inc i)
  have topDim : finrank K (V n) = finrank K S := by rw [finish, finrank_top]
  have h := volume_point_filtered_sections (K := K) L length n labels
    (fun j => ↥(V j)) (by rw [start]; simp) q onto exactStep p deg m
    (by rw [topDim]; exact sample)
  rw [topDim] at h
  exact h

#print axioms volume_point_chain_sections
end Q473Plus.Cad
