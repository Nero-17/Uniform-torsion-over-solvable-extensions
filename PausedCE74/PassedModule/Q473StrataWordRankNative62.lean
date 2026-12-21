import Q473StrataFiniteWordNative62
import Q473StrataUpperBoxNative62
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem wordRankNative62 {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype ι] {n : ℕ} (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hf : g.Finite) (x : ι → A) :
    ∃ t D : ℕ, ∀ d : ℕ, Module.finrank K
      ↥(Submodule.span K {a : A | ∃ w : List ι, w.length ≤ d ∧ (w.map x).prod = a}) ≤
      t * (D*d+1)^n := by
  classical
  obtain ⟨t,D,u,h⟩ := finiteWordNative62 g hf x
  refine ⟨Fintype.card (Fin (t+1)),D,?_⟩
  intro d
  apply upperBoxNative62 (D*d) g u
  rintro ⟨w,hw⟩
  change ∃ c : Fin (t+1) → MvPolynomial (Fin n) K, w = ∑ i, g (c i) * u i ∧ ∀ i, (c i).totalDegree ≤ D*d
  induction hw using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    obtain ⟨c,hc,hd⟩ := h l
    exact ⟨c,hc,fun i => (hd i).trans (Nat.mul_le_mul_left D hl)⟩
  | zero =>
    exact ⟨fun _ => 0,by simp,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc,hd⟩ := ha
    obtain ⟨e,he,hf'⟩ := hb
    refine ⟨fun i => c i + e i,?_,fun i =>
      (totalDegree_add _ _).trans (max_le (hd i) (hf' i))⟩
    simp only [map_add,add_mul,Finset.sum_add_distrib,hc,he]
  | smul r a _ ha =>
    obtain ⟨c,hc,hd⟩ := ha
    refine ⟨fun i => C r * c i,?_,?_⟩
    · rw [hc,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,mul_assoc,Algebra.smul_def]
      exact congrArg (fun z => z * (g (c i) * u i)) (g.commutes r).symm
    · intro i
      exact (totalDegree_mul _ _).trans (by simpa using hd i)

#print axioms wordRankNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

