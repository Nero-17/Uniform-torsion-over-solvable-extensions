import Mathlib

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem greedy_expansion {L X J : Type} [Field L] [Fintype J] (v : J → X → L)
    (w : X → L) (h : w ∈ Submodule.span L (Set.range v)) :
    ∃ a : J → L, ∀ x, w x = ∑ i, a i * v i x := by
  classical
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    refine ⟨fun i => if i = j then 1 else 0, fun x => ?_⟩
    simp [ite_mul]
  | zero =>
    exact ⟨fun _ => 0, fun x => by simp⟩
  | add u z _ _ ihu ihz =>
    obtain ⟨a, ha⟩ := ihu
    obtain ⟨b, hb⟩ := ihz
    refine ⟨fun i => a i + b i, fun x => ?_⟩
    simp only [Pi.add_apply, ha x, hb x, add_mul, Finset.sum_add_distrib]
  | smul c u _ ihu =>
    obtain ⟨a, ha⟩ := ihu
    refine ⟨fun i => c * a i, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ha x, Finset.mul_sum, mul_assoc]

end Q473Plus.Effect.Payload.HilbertBoundedCode
