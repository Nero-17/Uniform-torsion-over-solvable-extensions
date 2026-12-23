import Mathlib

namespace Q473.CE74.Deck2727A

open Polynomial

variable {G Y K : Type*} [Group G] [Fintype G] [TopologicalSpace Y] [Field K]

theorem commonOpen (U : G → Set Y) (ho : ∀ g, IsOpen (U g))
    (hd : ∀ g, Dense (U g)) :
    ∃ V : Set Y, IsOpen V ∧ Dense V ∧ ∀ g, V ⊆ U g := by
  classical
  have aux (s : Finset G) :
      ∃ V : Set Y, IsOpen V ∧ Dense V ∧ ∀ g ∈ s, V ⊆ U g := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Set.univ, isOpen_univ, dense_univ, by simp⟩
    | @insert g s _ ih =>
      obtain ⟨V, hV, dV, sub⟩ := ih
      refine ⟨V ∩ U g, hV.inter (ho g), ?_, ?_⟩
      · rw [dense_iff_inter_open]
        intro W hW ne
        have ne' : (W ∩ V).Nonempty := by
          have h := dense_iff_inter_open.mp dV W hW ne
          simpa only [Set.inter_comm] using h
        have h := dense_iff_inter_open.mp (hd g) (W ∩ V) (hW.inter hV) ne'
        simpa only [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using h
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Set.inter_subset_right
        · exact Set.inter_subset_left.trans (sub i hi)
  obtain ⟨V, hV, dV, sub⟩ := aux Finset.univ
  exact ⟨V, hV, dV, fun g => sub g (Finset.mem_univ g)⟩

noncomputable def orbitPoly (a : G → K) : K[X] :=
  ∏ g : G, (X - C (a g))

theorem common_and_descent (U : G → Set Y) (ho : ∀ g, IsOpen (U g))
    (hd : ∀ g, Dense (U g)) (act : G → K ≃+* K) (a : G → K)
    (conj : ∀ h g, act h (a g) = a (h * g))
    (F : Subfield K) (fixed : ∀ x : K, x ∈ F ↔ ∀ h, act h x = x) :
    (∃ V : Set Y, IsOpen V ∧ Dense V ∧ ∀ g, V ⊆ U g) ∧
    (∀ n, ∃ b : F, (b : K) = (orbitPoly a).coeff n) := by
  refine ⟨commonOpen U ho hd, ?_⟩
  intro n
  suffices hm : (orbitPoly a).coeff n ∈ F from ⟨⟨_, hm⟩, rfl⟩
  apply (fixed _).mpr
  intro h
  have inv : (orbitPoly a).map (act h).toRingHom = orbitPoly a := by
    unfold orbitPoly
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    simp [conj]
  have hc := congrArg (fun p : K[X] => p.coeff n) inv
  simp only [Polynomial.coeff_map] at hc
  exact hc

end Q473.CE74.Deck2727A
