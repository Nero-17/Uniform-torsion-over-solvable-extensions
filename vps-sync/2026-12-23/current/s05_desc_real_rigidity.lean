import s05_desc_bound
import s05_desc_mod3
import s05_three

namespace Q473.Descent1395
open Matrix

theorem real_rigidity {A I : Type} [Group A] [Fintype I] [DecidableEq I]
    (ρ : A →* Matrix I I ℤ) (faithful : Function.Injective ρ)
    (Q : QuadraticForm ℝ (I → ℝ)) (hQ : Q.PosDef)
    (preserve : ∀ a : A, ∀ x : I → ℝ, Q ((ρ a).map (fun z => (z : ℝ)) *ᵥ x) = Q x) :
    Finite A ∧ ∀ a : A,
      (∀ x : I → ZMod 3, (ρ a).map (fun z => (z : ZMod 3)) *ᵥ x = x) → a = 1 := by
  have col (a : A) (j : I) :
      Q (fun i => (ρ a i j : ℝ)) = Q (Pi.single j 1) := by
    have h := preserve a (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at h
    exact h
  choose B hB using fun j : I => length_bound Q hQ (Q (Pi.single j 1))
  let encode : A → ((j : I) → I → Set.Icc (-(B j)) (B j)) :=
    fun a j i => ⟨ρ a i j, abs_le.mp (hB j (fun k => ρ a k j) (col a j) i)⟩
  have fin : Finite A := by
    apply Finite.of_injective encode
    intro a b hab
    apply faithful
    ext i j
    exact congrArg Subtype.val (congrFun (congrFun hab j) i)
  refine ⟨fin, ?_⟩
  intro a trivialMod
  letI : Finite A := fin
  apply faithful
  rw [map_one]
  exact Q473.S05Three.torsion_free (ρ a) (Q473.DescMod3.three (ρ a) trivialMod)
    (orderOf a) (orderOf_pos a) (by rw [← map_pow, pow_orderOf_eq_one, map_one])

end Q473.Descent1395
