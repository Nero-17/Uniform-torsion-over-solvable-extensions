import Mathlib

namespace Q473.CE74

theorem transverse_factor_2741 {E B F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup F] [Module ℝ F]
    (D : E →ₗ[ℝ] B) (P : E →ₗ[ℝ] F) (onto : Function.Surjective D)
    (same : LinearMap.ker D = LinearMap.ker P) :
    (∃ s : B →ₗ[ℝ] E, D.comp s = LinearMap.id) ∧
    ∃ Q : B →ₗ[ℝ] F, Q.comp D = P ∧ Function.Injective Q ∧
      (∀ T : B →ₗ[ℝ] F, T.comp D = P → T = Q) ∧
      ∀ s : B →ₗ[ℝ] E, D.comp s = LinearMap.id → P.comp s = Q := by
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sec (b : B) : D (s b) = b := DFunLike.congr_fun hs b
  have fibers (x y : E) : D x = D y ↔ P x = P y := by
    have h : x - y ∈ LinearMap.ker D ↔ x - y ∈ LinearMap.ker P := by rw [same]
    simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using h
  let Q := P.comp s
  have desc (x : E) : Q (D x) = P x := (fibers (s (D x)) x).mp (sec (D x))
  refine ⟨⟨s, hs⟩, Q, LinearMap.ext desc, ?_, ?_, ?_⟩
  · intro b c he
    have h := (fibers (s b) (s c)).mpr he
    rwa [sec, sec] at h
  · intro T ht
    apply LinearMap.ext
    intro b
    have h : T (D (s b)) = P (s b) := DFunLike.congr_fun ht (s b)
    rw [sec] at h
    exact h
  · intro r hr
    apply LinearMap.ext
    intro b
    have h : D (r b) = b := DFunLike.congr_fun hr b
    change P (r b) = Q b
    rw [← desc (r b), h]

#print axioms transverse_factor_2741
end Q473.CE74
