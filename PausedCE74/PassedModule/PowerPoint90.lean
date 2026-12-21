import PowerNat76
import IrrelevantClear67
open MvPolynomial
open Q473Plus.Effect.Payload.HilbertSingle
namespace Cartier473

variable {σ k : Type} [DecidableEq σ] [Field k]

theorem powerPoint90 (i j : σ) (x : {l : σ // l ≠ j} → k)
    (hu : eval x (dehom11 k j (X i)) ≠ 0)
    (J : Ideal (MvPolynomial σ k)) (a : MvPolynomial σ k)
    (point : ∀ f ∈ J, eval x (dehom11 k j f) = 0)
    (clear : ∃ m : ℕ, X i ^ m * a ∈ J) :
    eval x (dehom11 k j a) = 0 := by
  have sub : Ideal.map (eval x) (Ideal.map (dehom11 k j) J) ≤ ⊥ := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    exact Ideal.mem_bot.mpr (point f hf)
  exact Ideal.mem_bot.mp (sub (powerNat76_overlap i j (eval x)
    (isUnit_iff_ne_zero.mpr hu) J a clear))

theorem powerKernel90 [Fintype σ] (x : ∀ i : σ, {j : σ // j ≠ i} → k)
    (J : Ideal (MvPolynomial σ k)) (N t : ℕ)
    (stop : satStep J (Ideal.span (Set.range X)) (t + 1) ≤
      satStep J (Ideal.span (Set.range X)) t)
    (point : ∀ i, ∀ f ∈ J, eval (x i) (dehom11 k i f) = 0)
    (clear : ∀ i (f : MvPolynomial σ k), f.IsHomogeneous (2 * N) →
      eval (x i) (dehom11 k i f) = 0 → ∃ m : ℕ, X i ^ m * f ∈ J)
    (a : MvPolynomial σ k) (ha : a.IsHomogeneous (2 * N)) :
    a ∈ satStep J (Ideal.span (Set.range X)) t ↔
      ∀ i, a ∈ RingHom.ker ((eval (x i)).comp (dehom11 k i)) := by
  constructor
  · intro h i
    apply RingHom.mem_ker.mpr
    change eval (x i) (dehom11 k i a) = 0
    refine powerPoint90 i i (x i) (by simp [dehom11_pivot]) J a (point i) ?_
    · exact ⟨t, h (X i ^ t) (Ideal.pow_mem_pow
        (Ideal.subset_span (Set.mem_range_self i)) t)⟩

  · intro h
    choose n hn using fun i => clear i a ha (RingHom.mem_ker.mp (h i))
    apply (satStep_iff _ _ t stop a).mpr
    exact ⟨(∑ i, n i) + 1, irrelevantClear67 J a n _ le_rfl hn⟩

end Cartier473

