import SearchPresentedAtlas
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas MvPolynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def tableSum : (n : ℕ) → (Fin n → Formula K (Fin m)) → Formula K (Fin m)
  | 0, _ => .coeff 0
  | n+1, f => .add (f 0) (tableSum n (fun i => f i.succ))

theorem tableSum_spec (n : ℕ) (f : Fin n → Formula K (Fin m)) :
    (tableSum n f).poly id = ∑ i, (f i).poly id := by
  induction n with
  | zero => simp [tableSum,Formula.poly]
  | succ n ih => rw [tableSum,Formula.poly,ih,Fin.sum_univ_succ]

def tableWord (v : Fin m → K) : Formula K (Fin m) :=
  tableSum m (fun i => .mul (.coeff (v i)) (.var i))

noncomputable def tableLift (b : Module.Basis (Fin m) K L) :
    L →ₗ[K] MvPolynomial (Fin m) K := b.constr K (fun i => X i)

theorem tableLift_basis (b : Module.Basis (Fin m) K L) (i : Fin m) :
    tableLift b (b i) = X i := by simp [tableLift]

theorem tableWord_spec (b : Module.Basis (Fin m) K L) (v : Fin m → K) (y : L)
    (h : ∀ i, v i = b.repr y i) : (tableWord v).poly id = tableLift b y := by
  rw [tableWord,tableSum_spec]
  have eq := congrArg (tableLift b) (b.sum_repr y)
  rw [← eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,tableLift_basis,h]
  simp [Formula.poly,Algebra.smul_def]

theorem tableLift_eval (b : Module.Basis (Fin m) K L) (y : L) :
    aeval b (tableLift b y) = y := by
  have eq : (aeval (R := K) b).toLinearMap.comp (tableLift b) = LinearMap.id := by
    apply b.ext
    intro i
    change aeval b (tableLift b (b i)) = b i
    rw [tableLift_basis,aeval_X]
  exact DFunLike.congr_fun eq y

def tableEquations (unit : Fin m → K) (prod : Fin m → Fin m → Fin m → K) :
    List (Formula K (Fin m)) :=
  .sub (.coeff 1) (tableWord unit) ::
    (List.finRange m).flatMap (fun i => (List.finRange m).map
      (fun j => .sub (.mul (.var i) (.var j)) (tableWord (prod i j))))

theorem tableEquations_mem (unit : Fin m → K) (prod : Fin m → Fin m → Fin m → K)
    (p : Formula K (Fin m)) : p ∈ tableEquations unit prod ↔
      p = .sub (.coeff 1) (tableWord unit) ∨
      ∃ i j, p = .sub (.mul (.var i) (.var j)) (tableWord (prod i j)) := by
  simp [tableEquations,eq_comm]
end Q473Plus.Effect.FiniteProof
