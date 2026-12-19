import Q473Plus.Effect.GenericPluriRatios
import Q473Plus.Effect.AllPluriRatios
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Atlas Module
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [CharZero k]
    (π : X ⟶ Spec (CommRingCat.of k)) (D : X.Modules) {n : ℕ}

theorem projective_of_ratio_dimension (V : X.Opens) [Nonempty V] (hv : genericPoint X ∈ V)
    (g : SheafOfModules.over D V ≅ SheafOfModules.unit _) (hn : 0 < n)
    (big : ratioDimension π D = n) :
    letI := baseField π
    ∀ (_ : Algebra.trdeg k X.functionField = n)
      (e : ∀ m, stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
      (b : Basis (Fin n) X.functionField (KaehlerDifferential k X.functionField))
      {r s : ℕ} (x : Fin r → X.functionField) (_ : ∃ i, x i ≠ 0)
      (u v : Fin r → Fin s → X.functionField)
      (_ : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
      (_ : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
        v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i)),
      (∀ i j, x i ≠ 0 → v i j ≠ 0 →
        ∃ t : Fin n → X.functionField,
          (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
          ∀ m, 0 < m → ∀ a : Γ(linePower D m,⊤),
            ∃ w ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)),
              e m (genericValue (linePower D m) a) =
                w * (b.det (fun h => KaehlerDifferential.D k X.functionField (t h))) ^ m) →
      ProjectiveSections k X.functionField := by
  letI := baseField π
  intro tr e b r s x hx u v cover reg localForms
  obtain ⟨m,hm,hd⟩ := full_of_sup π D hn big
  obtain ⟨d,mem,ne,eq⟩ := full_pluri_ratios (linePower D m) (e m) π V hv
    (powerTriv D V g m) hn hd
  refine projective_of_linear_system tr hm _ d mem ne eq b x hx u v cover reg ?_
  intro i j hi hj
  obtain ⟨t,ht,hw⟩ := localForms i j hi hj
  refine ⟨t,ht,?_⟩
  rintro _ ⟨a,rfl⟩
  exact hw m hm a
end Q473Plus.Effect.Payload
