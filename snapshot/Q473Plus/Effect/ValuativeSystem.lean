import Q473Plus.Effect.LinearSystemSections
open UniformBombieriLang.BirationalTypes
namespace Q473Plus.Effect.Atlas
open Module Q473Plus.Effect.Payload
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n r s m : ℕ}

theorem general_of_system [CharZero k] (fg : (⊤ : IntermediateField k K).FG) (hn : Algebra.trdeg k K = n)
    (hm : 0 < m) (S : Set K) (d : K) (hd : d ∈ S) (hne : d ≠ 0)
    (big : Algebra.trdeg k (IntermediateField.adjoin k (pluriRatios S d)) = n)
    (b₀ : Basis (Fin n) K (KaehlerDifferential k K))
    (localForms : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ t : Fin n → O, ∀ a ∈ S, ∃ w : O,
        a = (w : K) * (b₀.det (fun h => KaehlerDifferential.D k K (t h))) ^ m) :
    GeneralType k K := by
  obtain ⟨a,ha,hs,hz⟩ := ratio_basis hn S d hd hne big
  obtain ⟨b,hb⟩ := differential_basis hz
  let scale := (b.det b₀)^m
  have nz : scale ≠ 0 := pow_ne_zero _ (b.isUnit_det b₀).ne_zero
  refine general_of_forms fg _ hz b hb hm (fun l => a l * scale) (mul_ne_zero ha nz)
    (fun i => (mul_div_mul_right _ _ nz).symm) ?_
  intro O hO hc
  obtain ⟨t,h⟩ := localForms O hO hc
  choose w he using fun l => h (a l) (hs l)
  refine ⟨t,w,?_⟩
  intro l
  let dt := fun h => KaehlerDifferential.D k K (t h)
  have e : b.det b₀ * b₀.det dt = b.det dt := by
    simp only [Basis.det_apply,← Matrix.det_mul,Basis.toMatrix_mul_toMatrix]
  change a l * (b.det b₀)^m = (w l : K) * (b.det dt)^m
  rw [he,← e,mul_pow]
  unfold dt
  ring
end Q473Plus.Effect.Atlas
