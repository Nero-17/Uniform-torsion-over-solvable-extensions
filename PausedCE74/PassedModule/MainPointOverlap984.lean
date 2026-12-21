import MainFrameMatching934
import AtlasSectionPointEval
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainPointOverlap984 {K L S J : Type} [Field K] [Field L] [Field S]
    [Algebra K L] [Algebra L S] {c n : ℕ} (y : Fin c → L)
    (E : List (Formula K (Fin (n+1) ⊕ Fin c))) (w : Fin (n+1) → L) (r : L)
    (van : ∀ p ∈ E.map (specializeGraphParameter y), chartExpression w p = 0)
    (inv : w 0 * r = 1)
    (A : J → Subalgebra L S) (i : J) (x : ∀ j, Fin (n+1) → A j)
    (full : Algebra.adjoin L (Set.range (x i)) = ⊤)
    (rel : relations (x i) (E.map (specializeGraphParameter y)))
    (f : J → S) (hf : ∀ j, f j ≠ 0)
    (C : J → Subalgebra L S) (left : ∀ j, A j ≤ C j) (right : ∀ j, A i ≤ C j)
    (unit : ∀ j, (C j)ˣ) (ratio : ∀ j, ((unit j : C j) : S) = f j / f i)
    (overlap : ∀ j, (⟨(x j 0 : S),left j (x j 0).property⟩ : C j) =
        (⟨(x i 0 : S),right j (x i 0).property⟩ : C j) * (unit j : C j)) :
    (∃ v : A i →ₐ[L] L, (∀ k, v (x i k) = w k) ∧
      ∀ m : ℕ, v ((x i 0)^m) * r^m = 1) ∧
    ∃! s : S, s ≠ 0 ∧ (∀ j, (x j 0 : S) = s * f j) ∧
      (∀ j, s * f j ∈ A j) ∧ ∀ j, (x j 0 : S) / f j = s := by
  obtain ⟨v,hv⟩ := (patch_points (x i) full _ rel w).mp van
  constructor
  · refine ⟨v,hv,?_⟩
    intro m
    rw [map_pow,hv,← mul_pow,inv,one_pow]
  · have nz : (x i 0 : S) ≠ 0 := by
      intro hz
      have zero : x i 0 = 0 := Subtype.ext hz
      rw [← hv 0,zero,map_zero,zero_mul] at inv
      exact zero_ne_one inv
    refine frameMatching934 A f hf (fun j => x j 0) i nz ?_
    intro j
    have eq : (x j 0 : S) = (x i 0 : S) * ((unit j : C j) : S) :=
      congrArg (fun a : C j => (a : S)) (overlap j)
    rw [eq,ratio,mul_assoc,div_mul_cancel₀ _ (hf i)]

#print axioms mainPointOverlap984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
