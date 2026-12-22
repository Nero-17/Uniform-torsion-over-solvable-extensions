import Q473Plus.Effect.PolynomialFibre
import Q473Plus.Effect.FibreEquations
import Mathlib.Data.Fintype.BigOperators
namespace Q473Plus.Effect.Degree
open Polynomial
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [CharZero K]

def coefficientFibre (E : Set (MvPolynomial ι K)) (e : ℕ) (a : Fin e → K) :=
  {x : ι × Fin e → K // MvPolynomial.aeval (Sum.elim a x) (separableOpen K ι e) ≠ 0 ∧
    ∀ F ∈ E, ∀ i : Fin e, MvPolynomial.aeval (Sum.elim a x) ((universalResidue e F).coeff i.val) = 0}

omit [CharZero K] in
theorem coefficient_embedding {e : ℕ} (E : Set (MvPolynomial ι K)) (f : Polynomial K)
    (hm : f.Monic) (hs : f.Separable) (hd : f.natDegree = e) :
    Nonempty (fibre f E ↪ coefficientFibre E e (fun i => f.coeff i.val)) := by
  refine ⟨⟨fun p => ⟨fun ji => (p.val ji.1).coeff ji.2.val,
    (open_criterion (K := K) f hm hd p.val).mpr hs,
    fun F hF => (fibre_equations f hm hd p.val p.property.1 F).mpr (p.property.2 F hF)⟩, ?_⟩⟩
  intro p q h
  apply Subtype.ext
  funext j
  have eq : f.degree = e := by rw [degree_eq_natDegree hm.ne_zero,hd]
  rw [← coordinate_coeffs (e := e) (p.val j) (by rw [← eq]; exact p.property.1 j),
      ← coordinate_coeffs (e := e) (q.val j) (by rw [← eq]; exact q.property.1 j)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (p.val j).coeff i.val = (q.val j).coeff i.val :=
    congrFun (congrArg Subtype.val h) (j,i)
  rw [hi]

def degreeMaximum (D : ℕ) (b : ℕ → ℕ) := (Finset.Icc 1 D).sup b

theorem degree_maximum (E : Set (MvPolynomial ι K)) (D : ℕ) (b : ℕ → ℕ)
    (bound : ∀ e, 1 ≤ e → e ≤ D → ∀ a : Fin e → K,
      Nonempty (coefficientFibre E e a ↪ Fin (b e))) (hd : Module.finrank K L ≤ D) :
    Nonempty (points E L ↪ Fin (degreeMaximum D b)) := by
  obtain ⟨f,hm,hs,he,⟨u⟩⟩ := field_fibre (L := L) E
  obtain ⟨v⟩ := coefficient_embedding E f hm hs he
  have hp : 1 ≤ Module.finrank K L := Module.finrank_pos
  obtain ⟨w⟩ := bound _ hp hd (fun i => f.coeff i.val)
  have h : b (Module.finrank K L) ≤ degreeMaximum D b :=
    Finset.le_sup (f := b) (Finset.mem_Icc.mpr ⟨hp,hd⟩)
  exact ⟨((u.trans v).trans w).trans (Fin.castLEEmb h)⟩

theorem degree_charts {I : Type} [Fintype I] {J : I → Type}
    (E : ∀ i, Set (MvPolynomial (J i) K)) (D : ℕ) (b : I → ℕ → ℕ)
    (bound : ∀ i e, 1 ≤ e → e ≤ D → ∀ a : Fin e → K,
      Nonempty (coefficientFibre (E i) e a ↪ Fin (b i e))) (hd : Module.finrank K L ≤ D)
    {Y : Type} (chart : (Σ i, points (E i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  classical
  let v := fun i => (degree_maximum (E i) D (b i) (bound i) hd).some
  let w : (Σ i, points (E i) L) ↪ Σ i, Fin (degreeMaximum D (b i)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl I) v
  have := Finite.of_injective w w.injective
  have := Finite.of_surjective chart cover
  refine ⟨inferInstance, (Nat.card_le_card_of_surjective chart cover).trans
    ((Nat.card_le_card_of_injective w w.injective).trans ?_)⟩
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
end Q473Plus.Effect.Degree
