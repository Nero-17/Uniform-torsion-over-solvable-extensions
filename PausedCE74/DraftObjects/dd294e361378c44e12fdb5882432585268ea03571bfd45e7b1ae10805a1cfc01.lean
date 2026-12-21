import Q473StrataNormalizationWordNative58
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem finiteFamilyWithOneNative62 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] :
    ∃ n : ℕ, ∃ u : Fin (n + 1) → A, u 0 = 1 ∧
      ∀ a : A, ∃ c : Fin (n + 1) → R, a = ∑ i, c i • u i := by
  classical
  obtain ⟨n,v,hv⟩ := (Module.Finite.exists_fin : ∃ n : ℕ, ∃ s : Fin n → A, Submodule.span R (Set.range s) = ⊤)
  let u : Fin (n + 1) → A := Fin.cons 1 v
  refine ⟨n,u,by simp [u],?_⟩
  intro a
  have ha : a ∈ Submodule.span R (Set.range v) := by
    rw [hv]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_range_iff_exists_fun.mp ha
  refine ⟨Fin.cons 0 c,?_⟩
  rw [Fin.sum_univ_succ]
  simpa [u] using hc.symm

theorem finiteWordNative62 {n : ℕ} {K A ι : Type*}
    [Field K] [CommRing A] [Algebra K A] [Fintype ι]
    (g : MvPolynomial (Fin n) K →ₐ[K] A) (hf : g.Finite) (x : ι → A) :
    ∃ (t D : ℕ) (u : Fin (t+1) → A), ∀ w : List ι,
      ∃ c : Fin (t+1) → MvPolynomial (Fin n) K,
        (w.map x).prod = ∑ k, g (c k) * u k ∧
        ∀ k, (c k).totalDegree ≤ D * w.length := by
  classical
  letI := g.toRingHom.toAlgebra
  letI : Module.Finite (MvPolynomial (Fin n) K) A := hf
  obtain ⟨t,u,hu,rep⟩ := finiteFamilyWithOneNative62 (MvPolynomial (Fin n) K) A
  choose M hM using fun i j => rep (x i * u j)
  let D := Finset.univ.sup (fun p : ι × Fin (t+1) × Fin (t+1) =>
    (M p.1 p.2.1 p.2.2).totalDegree)
  have deg (i j k) : (M i j k).totalDegree ≤ D :=
    Finset.le_sup (f := fun p : ι × Fin (t+1) × Fin (t+1) =>
      (M p.1 p.2.1 p.2.2).totalDegree) (Finset.mem_univ (i,j,k))
  refine ⟨t,D,u,?_⟩
  intro w
  obtain ⟨c,hc,hd⟩ := normalizationPolynomialNative58 g.toRingHom x u M D deg
    (fun i j => by
      have H := hM i j
      simp only [Algebra.smul_def] at H
      exact H) w 0
  rw [hu,mul_one] at hc
  exact ⟨c,hc,hd⟩

#print axioms finiteWordNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

