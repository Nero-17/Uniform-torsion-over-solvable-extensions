import Q473Plus.Effect.StdGotzmann
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {Ω : Type} [Field Ω] {r d : ℕ}

noncomputable def macExp (r d : ℕ) (i : Fin (chartCount r d)) :=
  (chartExpMap r d (chartExpEnum r d i)).val

theorem mac_next (j : Fin r) (b : Fin (chartCount r (d+1))) (i : Fin (chartCount r d)) :
    nextMonomial r d j b i = true ↔
    macExp r (d+1) b = Finsupp.single (0,j) 1 + macExp r d i := by
  rw [nextMonomial,decide_eq_true_eq]
  have eq (a : Fin r) : (Finsupp.single ((0:Fin 1),j) (1:ℕ) : Fin 1 × Fin r →₀ ℕ) (0,a) =
      if a = j then 1 else 0 := by simp [Finsupp.single_apply,eq_comm]
  constructor
  · intro h
    ext ⟨u,a⟩
    have e : u = 0 := Subsingleton.elim _ _
    subst u
    rw [Finsupp.add_apply,eq,add_comm (if a = j then 1 else 0)]
    exact h a
  · intro h a
    have e := DFunLike.congr_fun h (0,a)
    rw [Finsupp.add_apply,eq,add_comm (if a = j then 1 else 0)] at e
    exact e

noncomputable def macRelation (r d : ℕ) (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω)
    (i : Fin (chartCount r d)) : MvPolynomial (Fin 1 × Fin r) Ω :=
  monomial (macExp r d i) 1 - ∑ j, v (i,j) • monomial (macExp r d j) 1

noncomputable def macProducts (r d : ℕ) (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω)
    (i : Fin (chartCount r d * r)) : MvPolynomial (Fin 1 × Fin r) Ω :=
  let a := (finProdFinEquiv.symm i : Fin (chartCount r d) × Fin r)
  X (0,a.2) * macRelation r d v a.1

noncomputable def macCoeff (r d : ℕ) :
    MvPolynomial (Fin 1 × Fin r) Ω →ₗ[Ω] (Fin 1 × Fin (chartCount r d) → Ω) where
  toFun p b := p.coeff (macExp r d b.2)
  map_add' := by intro p q; funext b; simp
  map_smul' := by intro a p; funext b; simp

theorem macRow_coeff (r d : ℕ) (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω) :
    macRows r d v = (macCoeff r (d+1)) ∘ macProducts r d v := by
  have aux (i : Fin (chartCount r d)) (j : Fin r) (b : Fin (chartCount r (d+1))) :
      (X (0,j) * monomial (macExp r d i) (1:Ω)).coeff (macExp r (d+1) b) =
      if nextMonomial r d j b i then 1 else 0 := by
    simp only [X,monomial_mul,coeff_monomial,mac_next]
    simp [eq_comm]
  funext i b
  simp only [macRows,Function.comp_apply,macProducts,macRelation,mul_sub,Finset.mul_sum,
    mul_smul_comm, map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [macCoeff,LinearMap.coe_mk,AddHom.coe_mk,aux,mul_ite,mul_one,mul_zero]
end Q473Plus.Effect.RankTables.StandardChart


