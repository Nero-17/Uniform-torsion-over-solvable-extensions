import s03_782_pair_reduce
import s03_782_pair_stab
import s03_782_orbit
import s03_778_group_iso

namespace Q473.CE74.MatrixPerfect782

open Q473.Blocks782 Q473Plus.Surface778.GroupIso Matrix
open scoped commutatorElement
variable {K : Type*} [Field K]

theorem generated_top (K : Type*) [Field K] : Factor782.generated K = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨h, hh, h₁, h₃⟩ := PairReduce782.pair_reduce g
  have hg := PairStab782.pair_stab (h * g) h₁ h₃
  simpa only [inv_mul_cancel_left] using
    (Factor782.generated K).mul_mem ((Factor782.generated K).inv_mem hh) hg

theorem shear_comm (b : K) : ⁅shear (K := K), upper b⁆ = root (2*b) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change shearByMap 1 (upperMap b (shearByMap (-1) (upperMap (-b) x))) =
    rootMap (2*b) x
  ext <;> simp [shearByMap, upperMap, rootMap] <;> ring

theorem all_transvections (odd : (2 : K) ≠ 0) (v : V K) (a : K) :
    Orbit782.trans v a ∈ commutator (symp K) := by
  by_cases hv : v = 0
  · rw [hv, Orbit782.trans_zero]
    exact (commutator (symp K)).one_mem
  obtain ⟨g, _, conj⟩ := Orbit782.orbit v hv
  have hr : root a ∈ commutator (symp K) := by
    have h : ⁅shear (K := K), upper (a / 2)⁆ ∈ commutator (symp K) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have half : (2 : K) * (a / 2) = a := by field_simp
    rw [shear_comm, half] at h
    exact h
  rw [← conj a]
  exact (inferInstance : (commutator (symp K)).Normal).conj_mem _ hr g

theorem block_perfect (odd : (2 : K) ≠ 0) : commutator (symp K) = ⊤ := by
  apply top_unique
  rw [← generated_top K]
  unfold Factor782.generated
  apply (Subgroup.closure_le _).2
  rintro _ ⟨v, a, rfl⟩
  exact all_transvections odd v a

theorem matrix_perfect (odd : (2 : K) ≠ 0) :
    commutator (symplecticGroup (Fin 2) K) = ⊤ := by
  have hs : Function.Surjective (Φ K).toMonoidHom := (Φ K).surjective
  rw [← map_commutator_of_surjective hs, block_perfect odd]
  apply top_unique
  intro g _
  obtain ⟨x, hx⟩ := hs g
  exact Subgroup.mem_map.mpr ⟨x, Subgroup.mem_top x, hx⟩

theorem matrix_fixed (x : (Fin 2 ⊕ Fin 2) → K) :
    (∀ g : symplecticGroup (Fin 2) K, g.val *ᵥ x = x) ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := (C K).surjective x
    have hy : y = 0 := by
      apply (Orbit782.fixed y).mp
      intro v a
      apply (C K).injective
      rw [← apply_coords]
      exact hx _
    rw [hy, map_zero]
  · rintro rfl g
    exact Matrix.mulVec_zero _

end Q473.CE74.MatrixPerfect782
