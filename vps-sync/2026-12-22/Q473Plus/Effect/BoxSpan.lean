import Q473Plus.Effect.SpanningRelationCount
import Q473Plus.Effect.WordFormula
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Polynomial
open scoped Pointwise
variable {K : Type} [Field K] {n : ℕ}

open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

def exponentBox {R : Type} (one : R) (n D : ℕ) (j : Fin (D^n)) : Formula R (Fin n) :=
  formulaProd one fun i : Fin n =>
    formulaProd one fun _ : Fin ((finFunctionFinEquiv.symm j : Fin n → Fin D) i).val =>
      Formula.var i

theorem exponentBox_poly {R : Type} (c : R → K) (one : R) (hc : c one = 1)
    (D : ℕ) (j : Fin (D^n)) :
    (exponentBox one n D j).poly c =
      ∏ i, MvPolynomial.X i ^ ((finFunctionFinEquiv.symm j : Fin n → Fin D) i).val := by
  simp [exponentBox, prod_poly _ _ hc, Formula.poly]

theorem box_span {R : Type} (c : R → K) (one : R) (hc : c one = 1) (D : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
    (p : Fin n → K[X]) (monic : ∀ i, (p i).Monic)
    (root : ∀ i, aeval (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) (p i) = 0)  (bd : ∀ i, (p i).natDegree ≤ D) :
    Submodule.span K (Set.range fun j : Fin (D^n) =>
      Ideal.Quotient.mkₐ K I ((exponentBox one n D j).poly c)) = ⊤ := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let x := fun i => q (MvPolynomial.X i)
  let powers := fun i => Set.range (fun j : Fin (p i).natDegree => x i ^ j.val)
  apply top_unique
  have inc : (∏ i, powers i) ⊆ Set.range (fun j : Fin (D^n) =>
      Ideal.Quotient.mkₐ K I ((exponentBox one n D j).poly c)) := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetProd _ _ _).mp ha
    have h : ∀ i, ∃ j : Fin (p i).natDegree, x i ^ j.val = g i :=
      fun i => hg (Finset.mem_univ i)
    choose e he using h
    let ex : Fin n → Fin D := fun i => (e i).castLE (bd i)
    refine ⟨finFunctionFinEquiv ex, ?_⟩
    dsimp only
    rw [exponentBox_poly c one hc, Equiv.symm_apply_apply, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow]
    exact he i
  refine le_trans ?_ (Submodule.span_mono inc)
  rw [← Submodule.prod_span]
  intro a ha; clear ha
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | monomial u c =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      map_mul, map_prod]
    change algebraMap K _ c * (∏ i, q (MvPolynomial.X i ^ u i)) ∈ _
    rw [← Algebra.smul_def]
    apply Submodule.smul_mem
    suffices ∀ s : Finset (Fin n), (∏ i ∈ s, q (MvPolynomial.X i ^ u i)) ∈
        ∏ i ∈ s, Submodule.span K (powers i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp; exact ⟨1,map_one _⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      refine Submodule.mul_mem_mul ?_ ih
      rw [map_pow]
      apply (PowerBasis.mem_span_pow' (R := K) (x := x i) (d := (p i).natDegree)).mpr
      refine ⟨((Polynomial.X : K[X]) ^ u i) %ₘ p i, (degree_modByMonic_lt _ (monic i)).trans_le degree_le_natDegree, ?_⟩
      have hr : aeval (x i) (p i) = 0 := root i
      have h := congrArg (aeval (x i)) (modByMonic_add_div (Polynomial.X ^ u i) (p i))
      simpa [hr] using h.symm
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
