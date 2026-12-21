import Q473StrataWordSpaceNative64
import Q473StrataNormalizationRankNative58
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K ι A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem wordFiniteNative64 [Finite ι] (K : Type*) [Field K] [Algebra K A]
    (x : ι → A) (d : ℕ) :
    FiniteDimensional K ↥(wordSpaceNative64 K x d) := by
  classical
  let T := fun n : ℕ =>
    {a : A | ∃ w : List ι, w.length ≤ n ∧ (w.map x).prod = a}
  have hf : ∀ n, (T n).Finite := by
    intro n
    induction n with
    | zero =>
      apply (Set.finite_singleton (1 : A)).subset
      rintro a ⟨w,hw,rfl⟩
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [he]
    | succ n ih =>
      apply ((ih.image2 (fun a i => a * x i)
        (Set.finite_univ : (Set.univ : Set ι).Finite)).insert 1).subset
      rintro a ⟨w,hw,rfl⟩
      cases w with
      | nil => simp
      | cons i w =>
        right
        refine ⟨(w.map x).prod,⟨w,?_,rfl⟩,i,Set.mem_univ i,?_⟩
        · exact Nat.le_of_succ_le_succ hw
        · simp [mul_comm]
  exact FiniteDimensional.span_of_finite K (hf d)

theorem wordListNative64 {n : ℕ} (m : Fin n →₀ ℕ) :
    ∃ w : List (Fin n), w.length = m.sum (fun _ n => n) ∧
      (w.map (MvPolynomial.X (R := K))).prod = monomial m 1 := by
  classical
  induction m using Finsupp.induction with
  | zero => exact ⟨[],by simp,by simp⟩
  | single_add i n m hi hn ih =>
    obtain ⟨w,hw,hp⟩ := ih
    refine ⟨List.replicate n i ++ w,?_,?_⟩
    · rw [List.length_append,List.length_replicate,hw,
        Finsupp.sum_add_index (by simp) (by intros; rfl)]
      simp
    · rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,hp,
        MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul]
      simp

theorem wordLowerNative64 [Finite ι] {n : ℕ} (x : ι → A)
    (g : MvPolynomial (Fin n) K →ₐ[K] A) (hi : Function.Injective g)
    (D : ℕ) (hD : ∀ i, g (X i) ∈ wordSpaceNative64 K x D) (d : ℕ) :
    (d+1)^n ≤ Module.finrank K ↥(wordSpaceNative64 K x (D*n*d)) := by
  classical
  letI := wordFiniteNative64 K x (D*n*d)
  apply normalizationLowerNative58 d g hi
  intro e
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  obtain ⟨w,hw,hp⟩ := wordListNative64 (K := K) m
  have hlen : w.length ≤ n*d := by
    rw [hw]
    unfold Finsupp.sum
    calc
      ∑ i ∈ m.support, m i ≤ ∑ _i ∈ m.support, d :=
        Finset.sum_le_sum fun i _ => by simpa [m] using Nat.le_of_lt_succ (e i).isLt
      _ = m.support.card*d := by simp
      _ ≤ n*d := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ m.support)
  have step (l : List (Fin n)) : g ((l.map X).prod) ∈ wordSpaceNative64 K x (D*l.length) := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.prod_nil,map_one,List.length_nil,mul_zero]
      exact Submodule.subset_span ⟨[],by simp,by simp⟩
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,map_mul,List.length_cons,Nat.mul_succ,add_comm]
      exact wordMulNative64 x (hD i) ih
  change g (monomial m 1) ∈ _
  rw [← hp]
  exact wordMonoNative64 x (by rw [mul_assoc]; exact Nat.mul_le_mul_left D hlen) (step w)

#print axioms wordLowerNative64
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
