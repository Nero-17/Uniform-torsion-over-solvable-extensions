import Q473Plus.Effect.FiniteRelations
import Mathlib.RingTheory.Ideal.Operations
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

namespace SparseCertificate
abbrev Term (K : Type) (n : ℕ) := (Fin n → ℕ) × K

def mulTerms (l r : List (Term K n)) : List (Term K n) :=
  l.flatMap fun a => r.map fun b => (a.1 + b.1, a.2 * b.2)

def expand : Formula K (Fin n) → List (Term K n)
  | .coeff a => [(0,a)]
  | .var i => [(Pi.single i 1,1)]
  | .add a b => expand a ++ expand b
  | .sub a b => expand a ++ (expand b).map fun u => (u.1,-u.2)
  | .mul a b => mulTerms (expand a) (expand b)

noncomputable def mono (a : Term K n) : MvPolynomial (Fin n) K :=
  monomial (Finsupp.equivFunOnFinite.symm a.1) a.2

noncomputable def value (l : List (Term K n)) := (l.map mono).sum

theorem mono_mul (a b : Term K n) :
    mono (a.1 + b.1, a.2 * b.2) = mono a * mono b := by
  unfold mono
  rw [monomial_mul_monomial]
  congr 2
  ext
  rfl

theorem value_mul (l r : List (Term K n)) : value (mulTerms l r) = value l * value r := by
  induction l with
  | nil => simp [mulTerms,value]
  | cons a l ih =>
    change value ((r.map fun b => (a.1 + b.1, a.2 * b.2)) ++ mulTerms l r) = _
    simp only [value,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      mono_mul,List.sum_map_mul_left,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih]

theorem value_expand (p : Formula K (Fin n)) : value (expand p) = p.poly id := by
  induction p with
  | coeff a =>
    simp only [expand,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Formula.poly]
    unfold mono
    rw [show Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 by ext; rfl]
    rfl
  | var i =>
    simp only [expand,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Formula.poly,
      mono,Finsupp.equivFunOnFinite_symm_single]
    rfl
  | add a b ha hb => simp [expand,value,Formula.poly,← ha,← hb]
  | sub a b ha hb =>
    rw [expand,Formula.poly,← ha,← hb]
    simp [value,Function.comp_def,mono,sub_eq_add_neg]
    change ((expand b).map (fun x => -mono x)).sum = _
    generalize expand b = l
    clear ha hb
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_comm]
  | mul a b ha hb => rw [expand,Formula.poly,value_mul,ha,hb]

def atExp (l : List (Term K n)) (d : Fin n → ℕ) : K :=
  (l.map fun a => if a.1 = d then a.2 else 0).sum

theorem atExp_eq (l : List (Term K n)) (d : Fin n → ℕ) :
    atExp l d = (value l).coeff (Finsupp.equivFunOnFinite.symm d) := by
  induction l with
  | nil => simp [atExp,value]
  | cons a l ih =>
    simp only [atExp,value,List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mono,coeff_monomial,
      EmbeddingLike.apply_eq_iff_eq] at *
    rw [ih]

def zero [DecidableEq K] (l : List (Term K n)) : Bool :=
  l.all fun a => decide (atExp l a.1 = 0)

theorem off_list (l : List (Term K n)) (d : Fin n → ℕ)
    (h : ∀ a ∈ l, a.1 ≠ d) : atExp l d = 0 := by
  induction l with
  | nil => simp [atExp]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [atExp,ha] at hr ⊢
    exact hr

theorem zero_spec [DecidableEq K] (l : List (Term K n)) :
    zero l = true ↔ value l = 0 := by
  simp only [zero,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    ext d
    obtain ⟨s,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective d
    rw [← atExp_eq, AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    by_cases he : ∃ a ∈ l, a.1 = s
    · obtain ⟨a,ha,rfl⟩ := he
      exact h a ha
    · exact off_list l s (fun a ha hs => he ⟨a,ha,hs⟩)
  · intro h a _
    rw [atExp_eq,h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

end SparseCertificate
open SparseCertificate

def sumFormula : List (Formula K (Fin n)) → Formula K (Fin n)
  | [] => .coeff 0
  | p :: ps => .add p (sumFormula ps)

theorem sumFormula_poly (l : List (Formula K (Fin n))) :
    (sumFormula l).poly id = (l.map (Formula.poly id)).sum := by
  induction l <;> simp_all [sumFormula,Formula.poly]

def zeroCheck [DecidableEq K] (E : List (Formula K (Fin n))) (p : Formula K (Fin n))
    (c : Fin E.length → Formula K (Fin n)) : Bool :=
  SparseCertificate.zero (expand (.sub
    (sumFormula (List.ofFn fun i => .mul (c i) (E.get i))) p))

theorem zeroCheck_spec [DecidableEq K] (E : List (Formula K (Fin n))) (p : Formula K (Fin n)) :
    (∃ c, zeroCheck E p c = true) ↔ p.poly id ∈
      Ideal.span ((fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E}) := by
  have e : Set.range (fun j : Fin E.length => (E.get j).poly id) =
      (fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E} := by
    ext q
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨E.get j,List.get_mem _ _,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,rfl⟩
  rw [← e,Ideal.mem_span_range_iff_exists_fun]
  simp only [zeroCheck,zero_spec,value_expand,Formula.poly,sumFormula_poly,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,sub_eq_zero]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun i => (c i).poly id,h⟩
  · rintro ⟨c,h⟩
    choose d hd using fun i => formula_surj (c i)
    exact ⟨d,by simpa only [hd] using h⟩
end Q473Plus.Effect.Payload
