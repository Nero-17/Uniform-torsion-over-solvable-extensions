import MarkingOrbitOpenNative96
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E]

theorem marking_stable_open96 (v : ↥(regularFree91 F E)) :
    ∃ P : MvPolynomial F E, eval v.val P = 1 ∧
      (∀ w : F → E, eval w P ≠ 0 → w ∈ regularFree91 F E) ∧
      ∀ u : F, rename (fun x => u*x) P = P := by
  classical
  obtain ⟨P,hp,hs⟩ := marking_orbit_open96 v
  let Q := ∏ u : F, rename (fun x => u*x) P
  have ev (w : F → E) (u : F) :
      eval w (rename (fun x => u*x) P) = eval (fun x => w (u*x)) P := by
    have eq : (eval w).comp (rename (fun x => u*x)).toRingHom =
        eval (fun x => w (u*x)) := by
      ext <;> simp
    exact DFunLike.congr_fun eq P
  refine ⟨Q,?_,?_,?_⟩
  · unfold Q
    rw [map_prod]
    exact Finset.prod_eq_one fun u _ => (ev v.val u).trans (hp u)
  · intro w hw
    apply hs w
    intro he
    apply hw
    unfold Q
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : F))
    rw [ev]
    simpa only [one_mul] using he
  · intro u
    unfold Q
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ ?_
    intro t
    have eq : (rename (R := E) (fun x => u*x)).comp (rename (fun x => t*x)) =
        rename (fun x => (u*t)*x) := by
      ext x
      simp [mul_assoc]
    exact DFunLike.congr_fun eq P

#print axioms marking_stable_open96
end Q473Plus.Lie.Grid.Model
