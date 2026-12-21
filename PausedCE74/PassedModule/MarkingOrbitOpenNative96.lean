import MarkingBasicOpenNative96
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E]

theorem marking_orbit_open96 (v : ↥(regularFree91 F E)) :
    ∃ P : MvPolynomial F E, (∀ u, eval (shiftFree91 v u).val P = 1) ∧
      ∀ w : F → E, eval w P ≠ 0 → w ∈ regularFree91 F E := by
  classical
  choose P hp hs using fun u => marking_basic_open96 (shiftFree91 v u)
  refine ⟨1 - ∏ u, (1 - P u),?_,?_⟩
  · intro u
    rw [map_sub,map_one,map_prod]
    have z : (∏ x, eval (shiftFree91 v u).val (1 - P x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (by rw [map_sub,map_one,hp,sub_self])
    rw [z,sub_zero]
  · intro w hw
    by_contra hn
    have z (u : F) : eval w (1 - P u) = 1 := by
      rw [map_sub,map_one,show eval w (P u) = 0 from by
        by_contra he
        exact hn (hs u w he),sub_zero]
    exact hw (by simp only [map_sub,map_one,map_prod,z,Finset.prod_const_one,sub_self])

#print axioms marking_orbit_open96
end Q473Plus.Lie.Grid.Model
