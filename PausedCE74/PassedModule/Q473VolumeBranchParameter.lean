import Q473VolumeMatchingPowerUpper
open Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

variable {I C : Type} {R : I → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℂ (R j)]

noncomputable def volumeBranchParameter [DecidableEq C]
    (x : ∀ j, R j) (tag : I → Option C) (c : C)
    (t : ∀ j : {j // tag j = some c}, R j.val) (j : I) : Fibre x j :=
  if h : tag j = some c then
    Ideal.Quotient.mk (Ideal.span ({x j} : Set (R j))) (t ⟨j,h⟩)
  else 0

theorem volume_branch_parameter_nil [DecidableEq C]
    (x : ∀ j, R j) (tag : I → Option C) (c : C)
    (t : ∀ j : {j // tag j = some c}, R j.val) (e : ℕ) (he : 0 < e)
    (equation : ∀ j : {j // tag j = some c}, x j.val ∣ t j ^ e) (j : I) :
    volumeBranchParameter x tag c t j ^ e = 0 := by
  unfold volumeBranchParameter
  split
  · rename_i h
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact equation ⟨j,h⟩
  · exact zero_pow he.ne'

end Q473Plus.Cad
