import Q473Plus.Effect.QuotientDivisor
import Q473Plus.Effect.FieldFractionTest
namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query MvPolynomial
open scoped Pointwise
variable {K : Type} [Field K] {s : ℕ}

def divisorProducts (G : List (Formula K (Fin s))) : ℕ → List (Formula K (Fin s))
  | 0 => [.coeff 1]
  | n+1 => G.flatMap fun a => (divisorProducts G n).map (Formula.mul a)

noncomputable def divisorIdeal (G : List (Formula K (Fin s))) : Ideal (MvPolynomial (Fin s) K) :=
  Ideal.span ((fun u : Formula K (Fin s) => u.poly id) '' {u | u ∈ G})

theorem divisorIdeal_append (G E : List (Formula K (Fin s))) :
    divisorIdeal (G ++ E) = divisorIdeal G ⊔ divisorIdeal E := by
  unfold divisorIdeal
  simp only [List.mem_append,Set.ofPred_or,Set.image_union,Ideal.span_union]

theorem divisorIdeal_power (G : List (Formula K (Fin s))) (n : ℕ) :
    divisorIdeal (divisorProducts G n) = (divisorIdeal G)^n := by
  induction n with
  | zero => simp [divisorProducts,divisorIdeal,Formula.poly]
  | succ n ih =>
    rw [pow_succ',← ih]
    unfold divisorIdeal
    rw [Ideal.span_mul_span]
    congr 1
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simp only [divisorProducts,Set.mem_ofPred_eq,List.mem_flatMap,List.mem_map] at hq
      obtain ⟨a,ha,b,hb,rfl⟩ := hq
      exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      refine ⟨.mul a b,?_,rfl⟩
      rw [divisorProducts]
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def divisorTest (test : List (Formula K (Fin s)) → Formula K (Fin s) → Bool)
    (E G : List (Formula K (Fin s))) (f : Formula K (Fin s)) (n : ℕ) : Bool :=
  let L := divisorProducts G n
  L.all (test (f :: E)) && test (L ++ E) f

theorem divisorTest_spec (test : List (Formula K (Fin s)) → Formula K (Fin s) → Bool)
    (E G : List (Formula K (Fin s))) (f : Formula K (Fin s)) (n : ℕ)
    (left : IdealTestCorrect (f :: E) (test (f :: E)))
    (right : IdealTestCorrect (divisorProducts G n ++ E) (test (divisorProducts G n ++ E))) :
    divisorTest test E G f n = true ↔
      ((divisorIdeal G).map (Ideal.Quotient.mk (divisorIdeal E))) ^ n =
        Ideal.span {Ideal.Quotient.mk (divisorIdeal E) (f.poly id)} := by
  have cons : divisorIdeal (f :: E) = Ideal.span {f.poly id} ⊔ divisorIdeal E := by
    rw [← List.singleton_append,divisorIdeal_append]
    simp [divisorIdeal]
  rw [quotient_divisor,← divisorIdeal_power,divisorTest,Bool.and_eq_true,List.all_eq_true]
  unfold IdealTestCorrect at left right
  simp only [left,right]
  change ((∀ p ∈ divisorProducts G n, p.poly id ∈ divisorIdeal (f :: E)) ∧
    f.poly id ∈ divisorIdeal (divisorProducts G n ++ E)) ↔ _
  rw [cons,divisorIdeal_append,le_antisymm_iff,sup_le_iff,sup_le_iff]
  simp only [le_sup_right,and_true,divisorIdeal,Ideal.span_le,Set.image_subset_iff,
    Set.singleton_subset_iff,SetLike.mem_coe]
  rfl
end Q473Plus.Effect.Payload
