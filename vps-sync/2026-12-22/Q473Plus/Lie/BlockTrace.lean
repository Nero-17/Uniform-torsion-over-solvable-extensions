import Q473.Rank.Uniform

namespace Q473Plus.Lie.Primes
open Q473.Rank
theorem block_trace {N : Type} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) (hid : M * M = M) (hn : M ≠ 0) (hr : ¬ hasRankOne M) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ Fintype.card N ∧ M.trace = (m : ℂ) := by
  have hp : IsIdempotentElem M.toLin' := by
    change M.toLin' * M.toLin' = M.toLin'
    apply LinearMap.ext
    intro v
    change M.mulVec (M.mulVec v) = M.mulVec v
    rw [Matrix.mulVec_mulVec, hid]
  let col (j : N) : LinearMap.range M.toLin' :=
    ⟨fun i => M i j, fun i => M i j, by
      funext i
      exact congrArg (fun A : Matrix N N ℂ => A i j) hid⟩
  have hentry : ∃ a b, M a b ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  obtain ⟨a,b,hab⟩ := hentry
  have hb : col b ≠ 0 := fun h => hab (congrArg (fun x : LinearMap.range M.toLin' => x.val a) h)
  let : Nontrivial (LinearMap.range M.toLin') := ⟨col b, 0, hb⟩
  refine ⟨Module.finrank ℂ (LinearMap.range M.toLin'), ?_, ?_, ?_⟩
  · have hpos := Module.finrank_pos (R := ℂ) (M := LinearMap.range M.toLin')
    by_contra! h
    have hone : Module.finrank ℂ (LinearMap.range M.toLin') = 1 := by omega
    have hspan := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) (col b) hb).mp hone
    apply hr
    refine ⟨⟨a,b,hab⟩, ?_⟩
    intro i j k l
    obtain ⟨c,hc⟩ := hspan (col k)
    obtain ⟨d,hd⟩ := hspan (col l)
    change (col k).val i * (col l).val j = (col l).val i * (col k).val j
    rw [← hc, ← hd]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    ring
  · simpa using (LinearMap.range M.toLin').finrank_le
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hp).trace]
end Q473Plus.Lie.Primes
