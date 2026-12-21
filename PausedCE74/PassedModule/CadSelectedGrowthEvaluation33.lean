import CadSelectedGrowthCoordinates32
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 4600000 in
theorem FramedSpectrum.selected_growth_evaluation33 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] (ch : FramedSpectrum p I cfg pt E τ e t K)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : Algebra k R) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (Δ : Subgroup G) (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
      (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ N : ℕ → Subgroup G, (∀ j, IsOpen (N j : Set G)) →
        Tendsto (fun j => (((ρ x).range ⊔ N j).comap Δ.subtype).index) atTop atTop →
        ∀ l : ℕ, ∃ j : ℕ, l ≤ j ∧
        ∃ (R₀ D : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
          (_ : CommRing D) (_ : Algebra R₀ D) (_ : Module.Finite R₀ D)
          (_ : Algebra K D) (_ : IsScalarTower K R₀ D)
          (q₀ : k ⊗[K] R₀ ≃ₐ[k] R) (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (ψ : D →ₐ[K] A)
          (u : A →ₐ[K] K) (z : D →ₐ[K] K)
          (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
          (n b : ℕ) (a : Fin n → D) (Q : MvPolynomial (Fin n) k →+* S) (v : S →+* k)
          (ev : (Fin n → k) → S →+* k),
          (∀ w ∈ zeroLocus k (RingHom.ker Q), ∀ P, ev w (Q P) = eval w P) ∧
          ev (fun i => (z (a i) : k)) = v ∧
          Ideal.comap (algebraMap R S) (RingHom.ker v) = RingHom.ker (base x).toRingHom ∧
          (∀ r : R, ∃ P, Q P = algebraMap R S r ∧
            eval (fun i => (z (a i) : k)) P = base x r ∧
            (∀ w ∈ zeroLocus k (RingHom.ker Q), eval w P = ev w (algebraMap R S r))) ∧
          Function.Surjective Q ∧ n ≤ b ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ b ∧
          CutOutInWeight b (zeroLocus k (RingHom.ker Q)) ∧
          (∃ e, Dominates e (zeroLocus k (RingHom.ker Q))) ∧
          (fun i => (z (a i) : k)) ∈ points (K : Set k) (zeroLocus k (RingHom.ker Q)) ∧
          (∀ P, v (Q P) = eval (fun i => (z (a i) : k)) P) ∧
          (∀ r, v (algebraMap R S r) = base x r) ∧
          (∀ g : G, g ∈ (ρ x).range ⊔ N j ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) ∧
          (∀ b, (u b : k) = y b) ∧ z = u.comp ψ ∧
          (∀ b, (z b : k) = y (ψ b)) ∧
          (∀ a, (z (algebraMap R₀ D a) : k) = base x (q₀ (1 ⊗ₜ[K] a))) := by
  classical
  obtain ⟨U,R,ring,kr,G,Δ,ρ,base,ho,hn,hc,lifts⟩ :=
    ch.selected_growth_coordinates32 d hk Z hz
  refine ⟨U,R,ring,kr,G,Δ,ρ,base,ho,hn,hc,?_⟩
  intro x
  obtain ⟨χ,eq,levels⟩ := lifts x
  refine ⟨χ,eq,?_⟩
  intro N op grow l
  obtain ⟨j,hl,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,q₀,A,cr,ka,act,y,ψ,u,z,
    S,sr,dom,alg,finite,n,b,a,Q,v,onto,hb,rank,cut,target,point,evals,pull,rest⟩ :=
    levels N op grow l
  let ev := fun w : Fin n → k =>
    if hw : w ∈ zeroLocus k (RingHom.ker Q) then
      Q.liftOfSurjective onto ⟨eval w, fun P hP => hw P hP⟩
    else v
  have he : ∀ w ∈ zeroLocus k (RingHom.ker Q), ∀ P, ev w (Q P) = eval w P := by
    intro w hw P
    unfold ev
    rw [dif_pos hw]
    exact RingHom.liftOfSurjective_comp_apply Q onto ⟨eval w, fun T hT => hw T hT⟩ P
  refine ⟨j,hl,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,q₀,A,cr,ka,act,y,ψ,u,z,
    S,sr,dom,alg,finite,n,b,a,Q,v,ev,he,?_,?_,?_,onto,hb,rank,cut,target,point,evals,pull,rest⟩
  · apply DFunLike.ext
    intro s
    obtain ⟨P,rfl⟩ := onto s
    exact (he _ point.1 P).trans (evals P).symm
  · ext r
    change v (algebraMap R S r) = 0 ↔ base x r = 0
    rw [pull]
  · intro r
    obtain ⟨P,hP⟩ := onto (algebraMap R S r)
    refine ⟨P,hP,?_,?_⟩
    · rw [← evals,hP,pull]
    · intro w hw
      rw [← he w hw,hP]

end Q473Plus.Cad
