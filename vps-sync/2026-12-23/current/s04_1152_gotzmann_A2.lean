import Mathlib
namespace Q473.CE74.Gotzmann1152.Standard
open MvPolynomial
noncomputable section

variable {n : ℕ} {B C R : Type} [Fintype B] [Fintype C] [CommRing R]
  (b : B → Fin n →₀ ℕ) (c : C → Fin n →₀ ℕ) (a : C → B → R)

def row (i : C) : MvPolynomial (Fin n) R :=
  monomial (c i) 1 - ∑ j, monomial (b j) (a i j)

def reduce (v : MvPolynomial (Fin n) R) (j : B) : R :=
  v.coeff (b j) + ∑ i, v.coeff (c i) * a i j

def adjacentRows {d : ℕ} (h : ℕ → ℕ)
    (bs : ∀ e : Fin 2, Fin (h (d + e.val)) → Fin n →₀ ℕ)
    (cs : ∀ e : Fin 2, Fin (Nat.choose (n + (d + e.val) - 1) (d + e.val) - h (d + e.val)) → Fin n →₀ ℕ)
    (params : ∀ e : Fin 2, Fin (Nat.choose (n + (d + e.val) - 1) (d + e.val) - h (d + e.val)) → Fin (h (d + e.val)) → R)
    (e : Fin 2) := row (bs e) (cs e) (params e)

theorem homogeneous (t : ℕ) (hb : ∀ j, (b j).degree = t)
    (hc : ∀ i, (c i).degree = t) (i : C) : (row b c a i).IsHomogeneous t := by
  exact (isHomogeneous_monomial (1 : R) (hc i)).sub
    (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (hb j))

theorem row_map {S : Type} [CommRing S] (f : R →+* S) (i : C) :
    MvPolynomial.map f (row b c a i) = row b c (fun x y => f (a x y)) i := by
  simp only [row, map_sub, map_sum, map_monomial, map_one]

theorem reduce_map {S : Type} [CommRing S] (f : R →+* S) (v : MvPolynomial (Fin n) R) (j : B) :
    f (reduce b c a v j) = reduce b c (fun x y => f (a x y)) (MvPolynomial.map f v) j := by
  simp only [reduce, map_add, map_sum, map_mul, coeff_map]

def projection : ((B → R) × (C → R)) →ₗ[R] (B → R) where
  toFun v j := v.1 j + ∑ i, v.2 i * a i j
  map_add' x y := by
    funext j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    funext j
    simp [mul_add, Finset.mul_sum, mul_assoc]

theorem reduce_eq (v : MvPolynomial (Fin n) R) :
    reduce b c a v = projection a (fun j => v.coeff (b j), fun i => v.coeff (c i)) := rfl

variable [DecidableEq C]

def vector (i : C) : (B → R) × (C → R) :=
  (fun j => -a i j, fun l => if i = l then 1 else 0)

theorem coordinates (hb : Function.Injective b) (hc : Function.Injective c)
    (disj : ∀ j i, b j ≠ c i) (i : C) :
    ((fun j => (row b c a i).coeff (b j)), fun l => (row b c a i).coeff (c l)) =
      vector a i := by
  classical
  apply Prod.ext
  · funext j
    simp [row, vector, coeff_sum, hb.eq_iff, Ne.symm (disj j i)]
  · funext l
    simp [row, vector, coeff_sum, hc.eq_iff, disj]

theorem kernel :
    LinearMap.ker (projection a) = Submodule.span R (Set.range (vector a)) := by
  apply le_antisymm
  · intro v hv
    have h := LinearMap.mem_ker.mp hv
    have e : v = ∑ i, v.2 i • vector a i := by
      apply Prod.ext
      · funext j
        have hj : v.1 j + ∑ i, v.2 i * a i j = 0 := congrFun h j
        simpa [Prod.fst_sum, Finset.sum_apply, vector, Finset.sum_neg_distrib] using
          (eq_neg_of_add_eq_zero_left hj)
      · funext l
        simp [Prod.snd_sum, Finset.sum_apply, vector, mul_ite]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    simp [projection, vector, ite_mul]

def quotient :
    (((B → R) × (C → R)) ⧸ Submodule.span R (Set.range (vector a))) ≃ₗ[R] (B → R) :=
  (Submodule.quotEquivOfEq _ _ (kernel a).symm).trans
    ((projection a).quotKerEquivOfSurjective (by
      intro y
      exact ⟨(y,0), by ext j; simp [projection]⟩))

def quotientBasis [DecidableEq B] :=
  (Pi.basisFun R B).map (quotient a).symm

end
end Q473.CE74.Gotzmann1152.Standard