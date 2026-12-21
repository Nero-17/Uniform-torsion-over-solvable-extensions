import RegularFreeLocusNative91
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E]

theorem marking_basic_open96 (v : ↥(regularFree91 F E)) :
    ∃ P : MvPolynomial F E, eval v.val P = 1 ∧
      ∀ w : F → E, eval w P ≠ 0 → w ∈ regularFree91 F E := by
  classical
  have move (u : {u : F // u ≠ 1}) : ∃ x, v.val (u.val*x) ≠ v.val x := by
    by_contra! fixed
    exact u.property (v.property _ fixed)
  choose x hx using move
  let P : MvPolynomial F E := ∏ u : {u : F // u ≠ 1}, (X (u.val*x u) - X (x u))
  have ev (w : F → E) : eval w P = ∏ u : {u : F // u ≠ 1}, (w (u.val*x u) - w (x u)) := by
    simp [P]
  have nz : eval v.val P ≠ 0 := by
    rw [ev]
    exact Finset.prod_ne_zero_iff.mpr fun u _ => sub_ne_zero.mpr (hx u)
  refine ⟨C (eval v.val P)⁻¹ * P,by simp [nz],?_⟩
  intro w hw u fixed
  by_contra ne
  have z : eval w P = 0 := by
    rw [ev]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨u,ne⟩ : {u : F // u ≠ 1}))
    exact sub_eq_zero.mpr (fixed _)
  exact hw (by rw [map_mul,z,mul_zero])

#print axioms marking_basic_open96
end Q473Plus.Lie.Grid.Model
