import Q473Plus.Effect.DimensionDrop
import Mathlib

namespace Q473Plus.Support2574
open TopologicalSpace Polynomial
open scoped ENat

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {Sheaf Polarization : Type*}

/-- The nonzero stalk locus, including the case of a zero sheaf. -/
def supp (stalk : Sheaf → X → Type*) (G : Sheaf) : Set X :=
  {x | ¬ Subsingleton (stalk G x)}

theorem support_drop (stalk : Sheaf → X → Type*) (G : Sheaf)
    (closed : IsClosed (supp stalk G)) (η : X) (zero : Subsingleton (stalk G η))
    {d : ℕ} (dim : topologicalKrullDim X ≤ d) :
    topologicalKrullDim ↥(supp stalk G) < d := by
  have h : (supp stalk G)ᶜ.Nonempty := ⟨η, fun hn => hn zero⟩
  have drop := Q473Plus.Effect.Payload.complement_dim_lt dim closed.isOpen_compl h
  rw [compl_compl] at drop
  exact drop

/-- Uniform support and Hilbert-polynomial laws are used at precisely
the given ample polarization and the error sheaf. -/
theorem error_degree
    (stalk : Sheaf → X → Type*) (coherent : Sheaf → Prop)
    (ample : Polarization → Prop) (HP : Polarization → Sheaf → Polynomial ℚ)
    (support_closed : ∀ G, coherent G → IsClosed (supp stalk G))
    (empty_HP : ∀ A, ample A → ∀ G, coherent G → supp stalk G = ∅ → HP A G = 0)
    (HP_dimension : ∀ A, ample A → ∀ G, coherent G → (supp stalk G).Nonempty →
      topologicalKrullDim ↥(supp stalk G) = ((HP A G).natDegree : WithBot ENat))
    (A : Polarization) (hA : ample A) (G : Sheaf) (hG : coherent G)
    (η : X) (hz : Subsingleton (stalk G η))
    {d : ℕ} (hd : 0 < d) (dim : topologicalKrullDim X = d) :
    (HP A G).degree < (d : WithBot ℕ) ∧ (HP A G).coeff d = 0 := by
  have drop := support_drop stalk G (support_closed G hG) η hz dim.le
  have lt : (HP A G).natDegree < d := by
    rcases Set.eq_empty_or_nonempty (supp stalk G) with he | hn
    · rw [empty_HP A hA G hG he, Polynomial.natDegree_zero]
      exact hd
    · rw [HP_dimension A hA G hG hn] at drop
      exact Nat.cast_lt.mp drop
  refine ⟨?_, Polynomial.coeff_eq_zero_of_natDegree_lt lt⟩
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr lt)

end Q473Plus.Support2574
