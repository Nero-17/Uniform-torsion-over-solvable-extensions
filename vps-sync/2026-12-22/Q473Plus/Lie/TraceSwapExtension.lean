import Q473Plus.Lie.TraceRank
import Q473Plus.Effect.Swap
namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.Swap Q473.Rank Matrix
variable {N I K L : Type} [Fintype N] [DecidableEq N] [Fintype I] [Field K] [Field L]

private theorem trace_extend_expansion (f : K →+* L)
    {E : Subalgebra K (Matrix N N K)} {e dual : I → Matrix N N K}
    (expan : ∀ a ∈ E, ∀ i j, ∑ t, (a * dual t).trace * e t i j = a i j)
    (x : Matrix N N L) (hx : x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N K)))) :
    ∀ i j, ∑ t, (x * f.mapMatrix (dual t)).trace * f.mapMatrix (e t) i j = x i j := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,ha,rfl⟩ := hy
    intro i j
    have h := congrArg f (expan a ha i j)
    simp only [map_sum,map_mul,Matrix.trace,Matrix.diag_apply] at h
    simp only [← map_mul,Matrix.trace,Matrix.diag_apply]
    exact h
  | zero => simp
  | add a b _ _ ha hb =>
    intro i j
    simp only [add_mul,Matrix.trace_add,Finset.sum_add_distrib,ha,hb,Matrix.add_apply]
  | smul c a _ ha =>
    intro i j
    simp only [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      ha,Matrix.smul_apply]

theorem trace_swap_extension (f : K →+* L)
    {E : Subalgebra K (Matrix N N K)} {e dual : I → Matrix N N K}
    (hb : TraceBases E e dual) (S : Matrix (N × N) (N × N) K)
    (hs : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b)
    (g : ℕ) (poly : swapPoly S (2*g) = 0)
    (good : (∏ m ∈ Finset.Icc 2 (2*g), ((m : K)^2 - 1)) ≠ 0)
    (x : Matrix N N L) (hx : x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N K)))) :
    ¬ hasRankOne x := by
  let V := Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N K)))
  have inc (a : Matrix N N K) (ha : a ∈ E) : f.mapMatrix a ∈ V :=
    Submodule.subset_span ⟨a,ha,rfl⟩
  have mulV (a b : Matrix N N L) (ha : a ∈ V) (hb' : b ∈ V) : a*b ∈ V := by
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,hz,rfl⟩ := hy
      induction hb' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨t,ht,rfl⟩ := hw
        rw [← map_mul]
        exact inc _ (E.mul_mem hz ht)
      | zero => rw [mul_zero]; exact V.zero_mem
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact V.add_mem h1 h2
      | smul c _ _ h => rw [mul_smul_comm]; exact V.smul_mem c h
    | zero => rw [zero_mul]; exact V.zero_mem
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact V.add_mem h1 h2
    | smul c _ _ h => rw [smul_mul_assoc]; exact V.smul_mem c h
  let A : Subalgebra L (Matrix N N L) := {
    V with
    mul_mem' := fun {a b} => mulV a b
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact V.smul_mem c (by simpa using inc 1 E.one_mem) }
  have hA : TraceBases A (fun t => f.mapMatrix (e t)) (fun t => f.mapMatrix (dual t)) :=
    ⟨fun t => inc _ (hb.basis_mem t), fun t => inc _ (hb.dual_mem t),
      trace_extend_expansion f hb.expand, trace_extend_expansion f hb.expand_dual⟩
  refine no_rankOne_of_trace_tensor hA (f.mapMatrix S) ?_ (fixed_zero _ g ?_ ?_) x hx
  · intro i j a b
    change f (S (i,j) (a,b)) = _
    rw [hs,map_sum]
    simp only [map_mul]
    rfl
  · rw [← swapPoly_map,poly,map_zero]
  · intro m h₁ h₂
    have h : (m : K)^2 - 1 ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp good) m (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)
    have ne := (map_ne_zero_iff f f.injective).mpr h
    rw [map_sub,map_pow,map_natCast,map_one] at ne
    exact sub_ne_zero.mp ne
end Q473Plus.Lie.Primes
