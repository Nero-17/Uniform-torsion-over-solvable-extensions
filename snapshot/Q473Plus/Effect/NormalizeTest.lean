import Q473Plus.Effect.MatrixTest
import Q473Plus.Effect.FirstProjective
namespace Q473Plus.Effect.Atlas
open MvPolynomial Q473Plus.Effect.RankTables
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def normalizeTest (one : R) (f : Fin r → Formula R I) (out : Fin r → I) : Test R I :=
  .neg (matrixAll one fun i => .neg (.conj (.neg (.zero (f i)))
    (.conj (matrixAll one fun j => if j < i then .zero (f j)
      else .zero (.sub (.coeff one) (.coeff one)))
    (matrixAll one fun j => .zero (.sub (.mul (.var (out j)) (f i)) (f j))))))

theorem normalizeTest_spec (c : R → k) (one : R) (f : Fin r → Formula R I)
    (out : Fin r → I) (x : I → Ω) :
    (normalizeTest one f out).holds c x ↔
      ∃ h : (fun i => aeval x ((f i).poly c)) ≠ 0,
        x ∘ out = normalizeProjective (fun i => aeval x ((f i).poly c)) h := by
  classical
  let v := fun i => aeval x ((f i).poly c)
  have earlier (i : Fin r) : (∀ j, Test.holds c x
      (if j < i then Test.zero (f j) else .zero (.sub (.coeff one) (.coeff one)))) ↔
      ∀ j < i, v j = 0 := by
    apply forall_congr'
    intro j
    by_cases hj : j < i <;> simp [hj,Test.holds,Formula.poly,v]
  rw [normalizeTest,Test.holds,matrixAll_spec,not_forall]
  simp only [Test.holds,not_not,matrixAll_spec,earlier,Formula.poly,map_sub,map_mul,
    aeval_X,sub_eq_zero]
  constructor
  · rintro ⟨i,hi,prev,mul⟩
    have hv : v ≠ 0 := fun h => hi (congrFun h i)
    have eq : firstProjective v hv = i := by
      apply le_antisymm ((firstProjective_spec v hv).2 i hi)
      exact le_of_not_gt fun h => (firstProjective_spec v hv).1 (prev _ h)
    refine ⟨hv,?_⟩
    funext j
    change x (out j) = v j / v (firstProjective v hv)
    rw [eq]
    exact (eq_div_iff hi).mpr (mul j)
  · rintro ⟨hv,h⟩
    let i := firstProjective v hv
    have hi : v i ≠ 0 := (firstProjective_spec v hv).1
    refine ⟨i,hi,fun j hj => by
      by_contra h'
      exact hj.not_ge ((firstProjective_spec v hv).2 j h'),fun j => ?_⟩
    exact (eq_div_iff hi).mp (congrFun h j)
end Q473Plus.Effect.Atlas
