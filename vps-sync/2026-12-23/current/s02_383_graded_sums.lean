import Mathlib

open Filter Topology
namespace Q473.Graded383

variable {M : Type*} [AddCommGroup M] [UniformSpace M]
  [IsUniformAddGroup M] [CompleteSpace M] [T2Space M]

structure Filtration (M : Type*) [AddCommGroup M] [UniformSpace M] where
  F : ℤ → AddSubgroup M
  anti : Antitone F
  closed : ∀ k, IsClosed (F k : Set M)
  basis : ∀ U ∈ 𝓝 (0 : M), ∃ k, (F k : Set M) ⊆ U

def depth (a b q : ℤ) := q*a - 3*q - (q-1)*b

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]

def grade (w : ∀ n, I n → M) (n : ℕ) : M := ∑ i, w n i

theorem graded (G : Filtration M) (a b k : ℤ) (ha : b+4 ≤ a)
    (w : ∀ n, I n → M)
    (hw : ∀ (n : ℕ) (i : I n), w n i ∈ G.F (depth a b ((n : ℤ)+k))) :
    Summable (grade w) ∧ (∑' n, grade w n) ∈ G.F (depth a b k) := by
  have hg (n : ℕ) : grade w n ∈ G.F (depth a b k + n) := by
    have h : depth a b k + (n : ℤ) ≤ depth a b ((n : ℤ)+k) := by
      unfold depth
      nlinarith [mul_nonneg (Int.natCast_nonneg n) (sub_nonneg.mpr ha)]
    exact (G.F _).sum_mem fun i _ => G.anti h (hw n i)
  have hs : Summable (grade w) := by
    apply summable_iff_vanishing.mpr
    intro U hU
    obtain ⟨m, hm⟩ := G.basis U hU
    refine ⟨Finset.range (m - depth a b k).toNat, ?_⟩
    intro t ht
    apply hm
    apply (G.F m).sum_mem
    intro n hn
    have hn' : n ∉ Finset.range (m - depth a b k).toNat := by
      intro h
      first
      | exact Finset.disjoint_left.mp ht hn h
      | exact Finset.disjoint_left.mp ht h hn
    rw [Finset.mem_range] at hn'
    exact G.anti (show m ≤ depth a b k + (n : ℤ) by omega) (hg n)
  refine ⟨hs, ?_⟩
  apply (G.closed _).mem_of_tendsto hs.hasSum
  apply Filter.Eventually.of_forall
  intro t
  exact (G.F _).sum_mem fun n _ =>
    G.anti (show depth a b k ≤ depth a b k + (n : ℤ) by omega) (hg n)

theorem commutator (G : Filtration M) (d b : ℤ) (hd : b+4 ≤ d)
    (w : ∀ n, I n → M)
    (hw : ∀ (n : ℕ) (i : I n), w n i ∈ G.F (depth d b ((n : ℤ)+3))) :
    Summable (grade w) ∧ (∑' n, grade w n) ∈ G.F (3*d-9-2*b) := by
  rw [show 3*d-9-2*b = depth d b 3 by unfold depth; ring]
  exact graded G d b 3 hd w hw

theorem product (G : Filtration M) (d b : ℤ) (hd : b+4 ≤ d)
    (w : ∀ n, I n → M)
    (hw : ∀ (n : ℕ) (i : I n), w n i ∈ G.F (depth (2*d-b) b ((n : ℤ)+2))) :
    Summable (grade w) ∧ (∑' n, grade w n) ∈ G.F (4*d-6-3*b) := by
  rw [show 4*d-6-3*b = depth (2*d-b) b 2 by unfold depth; ring]
  exact graded G (2*d-b) b 2 (by omega) w hw

end Q473.Graded383
