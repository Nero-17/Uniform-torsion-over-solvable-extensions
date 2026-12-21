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
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨fun j => if j = i.succ then 1 else 0,?_⟩
    simp [ite_smul,u]
  | zero =>
    exact ⟨fun _ => 0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨e,he⟩ := hb
    refine ⟨fun i => c i + e i,?_⟩
    rw [hc,he]
    simp only [add_smul,Finset.sum_add_distrib]
  | smul r a _ ha =>
    obtain ⟨c,hc⟩ := ha
    refine ⟨fun i => r * c i,?_⟩
    rw [hc,Finset.smul_sum]
    simp only [mul_smul]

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


