import Q473MarkedCartierLocal

namespace Q473Plus.Volume.MarkedGerms
open Set
variable {X : Type*} {R : X → Type*} [∀ x, CommRing (R x)]

noncomputable def piece (U : Set X) (I : ∀ x, Ideal (R x)) (x : X) : Ideal (R x) := by
  classical
  exact if x ∈ U then I x else ⊤

theorem piece_on {U : Set X} (I : ∀ x, Ideal (R x)) {x : X} (h : x ∈ U) :
    piece U I x = I x := by
  classical
  simp [piece, h]

theorem piece_off {U V D : Set X} (I : ∀ x, Ideal (R x))
    (support : ∀ x, x ∉ D → I x = ⊤) (away : Disjoint (U ∩ V) D)
    {x : X} (h : x ∈ V) : piece U I x = ⊤ := by
  classical
  by_cases hu : x ∈ U
  · rw [piece_on I hu]
    exact support x (fun hd => Set.disjoint_left.mp away ⟨hu,h⟩ hd)
  · simp [piece, hu]

theorem glue_marked [TopologicalSpace X] {ι : Type*} [Finite ι]
    (D : Set X) (C : ι → Set X) (m : Set ι)
    (closed : ∀ i, IsClosed (C i)) (cover : ∀ x ∈ D, ∃ i, x ∈ C i)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (I : ∀ x, Ideal (R x)) (support : ∀ x, x ∉ D → I x = ⊤) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      (Subtype.val : D → X) ⁻¹' U = markedPullbackPart D C m ∧
      ∃! J : ∀ x, Ideal (R x), (∀ x ∈ U, J x = I x) ∧ (∀ x ∈ V, J x = ⊤) := by
  obtain ⟨U,V,hu,hv,hc,hm,ha,_⟩ := marked_cartier_opens D C m closed cover sep
  refine ⟨U,V,hu,hv,hc,hm,piece U I,⟨fun _ h => piece_on I h,
    fun _ h => piece_off I support ha h⟩,?_⟩
  intro J hJ
  funext x
  have hx : x ∈ U ∪ V := by rw [hc]; exact mem_univ _
  rcases hx with h | h
  · exact (hJ.1 x h).trans (piece_on I h).symm
  · exact (hJ.2 x h).trans (piece_off I support ha h).symm

variable {A : Type*} [CommRing A]

def vanishing (germ : ∀ x, A →+* R x) (J : ∀ x, Ideal (R x)) (j : ℕ) : Ideal A :=
  ⨅ x, Ideal.comap (germ x) (J x ^ j)

theorem successor_kernel (germ : ∀ x, A →+* R x) (J : ∀ x, Ideal (R x))
    (j : ℕ) (s : ↥(vanishing germ J j)) :
    (∀ x, Ideal.Quotient.mk (J x ^ (j+1)) (germ x s.val) = 0) ↔
      s.val ∈ vanishing germ J (j+1) := by
  simp only [vanishing, Ideal.mem_iInf, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]

theorem original_divisor_kernel (germ : ∀ x, A →+* R x)
    (I : ∀ x, Ideal (R x)) (U : Set X) (j : ℕ)
    (s : ↥(vanishing germ (piece U I) j)) :
    (∀ x ∈ U, Ideal.Quotient.mk (I x ^ (j+1)) (germ x s.val) = 0) ↔
      s.val ∈ vanishing germ (piece U I) (j+1) := by
  classical
  rw [← successor_kernel germ (piece U I) j s]
  constructor
  · intro h x
    by_cases hx : x ∈ U
    · rw [piece_on I hx]
      exact h x hx
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have ht : piece U I x = ⊤ := by simp [piece, hx]
      rw [ht, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
      exact Submodule.mem_top
  · intro h x hx
    have hh := h x
    rw [piece_on I hx] at hh
    exact hh

end Q473Plus.Volume.MarkedGerms


