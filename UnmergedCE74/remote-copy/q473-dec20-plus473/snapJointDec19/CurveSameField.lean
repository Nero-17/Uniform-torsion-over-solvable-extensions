import Q473Plus.Surface.AdelicFour

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology
open scoped commutatorElement

local instance curve_same_field_compact (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

theorem four_curve_same_field {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
    (polar : ∀ (l : ℕ) [Fact l.Prime],
      (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])
    {I : Type*} [Fintype I] (q a L : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (image : (fourRepresentation A C polar).range.index = 2)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SurfaceBCH p) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) →
        ∃ V : ∀ i, Subgroup (fourFactor (p i)),
          (∀ i, IsOpen (V i : Set (fourFactor (p i)))) ∧
          (∀ i (x : V i), ∃ y : V i, y^2 = x) ∧
          ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
            (∀ i, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor (p i)).comp
              (fourRepresentation A C polar)) = V i) ∧
            (∀ l ∉ Set.range p, ∀ x y : fourFactor l, ∃ g : E.fixingSubgroup,
              fourRepresentation A C polar g.val l = ⁅x,y⁆) ∧
            ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)), ∀ h : ℕ,
              Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
                ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0)) := by
  let ρ := fourRepresentation A C polar
  obtain ⟨p,inj,good,realize⟩ := simultaneousField q hq ρ (four_continuous A C polar) image
  refine ⟨p,inj,good,?_⟩
  letI prime (i : I) : Fact (p i).Prime := ⟨(good i).2.1⟩
  have H (i : I) := selected_place A ((Pi.evalMonoidHom fourFactor (p i)).comp ρ)
    (four_place A C polar (p i)) analytic (bch _ (good i).1) (good i) (hq i) (a i) (L i)
  obtain ⟨bound,hbound⟩ := eventually_atTop.1 (eventually_all.mpr H)
  refine ⟨bound,?_⟩
  intro r hr
  choose V hV using fun i => hbound (r i) (hr i) i
  obtain ⟨E,fin,images,away⟩ := realize V (fun i => (hV i).1) (fun i => (hV i).2.1)
  letI : NumberField ↥E := NumberField.of_module_finite K E
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap E)
  refine ⟨V,fun i => (hV i).1,fun i => (hV i).2.1,E,fin,images,away,inferInstance,B,?_⟩
  intro h
  apply product_card B.variety p inj (fun i => (good i).2.1) _ h
    (fun i => 4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0))
  · intro i
    exact (hV i).2.2 E B (images i) h
  · intro l hl out
    letI : Fact l.Prime := ⟨hl⟩
    exact no_other_prime ρ E B (residual_of_standard ρ (four_place A C polar l)) (away l out)

end Q473Plus.Surface

