import Mathlib

open Filter Topology
namespace Q473.CE74.BaseSubsequence
noncomputable section

variable (a : ℕ → ℝ)
    (lo : IsBoundedUnder (· ≥ ·) atTop a)
    (hi : IsBoundedUnder (· ≤ ·) atTop a)

include lo hi in
theorem extraction :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (nhds (limsup a atTop)) := by
  obtain ⟨x, hx, hx'⟩ := exists_seq_tendsto_limsup lo.isCoboundedUnder_le hi
  obtain ⟨ψ, hψ, hstrict⟩ := strictMono_subseq_of_tendsto_atTop hx'
  exact ⟨x ∘ ψ, hstrict, hx.comp hψ.tendsto_atTop⟩

def index := Classical.choose (extraction a lo hi)

theorem specification (pos : 0 < limsup a atTop) :
    StrictMono (index a lo hi) ∧
    Tendsto (a ∘ index a lo hi) atTop (nhds (limsup a atTop)) ∧
    ∀ᶠ j in atTop, 0 < a (index a lo hi j) := by
  obtain ⟨hm, ht⟩ := Classical.choose_spec (extraction a lo hi)
  exact ⟨hm, ht, ht.eventually (lt_mem_nhds pos)⟩

end
end Q473.CE74.BaseSubsequence

#print axioms Q473.CE74.BaseSubsequence.specification