import Q473.Main.ColemanBounds
namespace Q473Plus.Lie.Primes
open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety Q473.DepthBridge Q473.Rank Q473.GroupTheory
theorem full_stablePointGroup_invariant {g d : ℕ} {H : Member g d → Type}
    [∀ i, AddCommGroup (H i)]
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (V : Subgroup ((⊤ : Subgroup (Gal i.K))))
    (F : IntermediateField i.K (AlgebraicClosure i.K))
    (hF : F.fixingSubgroup = V.map ((⊤ : Subgroup (Gal i.K))).subtype) (r : ℕ) :
    letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
    ∀ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
    (∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
    (∀ z ∈ V, Set.MapsTo (familyRepresentation (fun i => (⊤ : Subgroup (Gal i.K))) E i p c z • ·) S S) →
    ∀ z ∈ F.fixingSubgroup, Set.MapsTo
      (fun (x : Fin r → i.variety.Points) j => (show Gal i.K from z) • x j)
      (stablePointGroup (E i p c) k W : Set (Fin r → i.variety.Points))
      (stablePointGroup (E i p c) k W : Set (Fin r → i.variety.Points)) := by
  letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  intro k hk S W hS hstable z hz x hx
  rw [hF] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ W, powerPoint (E i p c) k w = x := hx
  obtain ⟨v, rfl⟩ := padicReduction_surjective p (Fin r × Fin (2*g)) k w
  let τ := familyRepresentation (fun i => (⊤ : Subgroup (Gal i.K))) E i p c u
  refine ⟨padicReduction p (Fin r × Fin (2*g)) k (τ • v),
    (hS _).mpr (hstable u hu ((hS v).mp hw)), ?_⟩
  funext j
  change layerPoint (E i p c) k (padicReduction p (Fin (2*g)) k
    (τ • padicBlock p (Fin (2*g)) v j)) =
    u.val • layerPoint (E i p c) k (padicReduction p (Fin (2*g)) k
      (padicBlock p (Fin (2*g)) v j))
  rw [glReduction_apply]
  exact layerPoint_representation_action (Gal i.K) (E i p c) k hk u.val _

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]

  (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      (⊤ : Subgroup (Gal i.K)) →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])

/-- Only one product with the quotient over its own field occurs here.
The subgroup, power, and level carry no uniform upper bounds. -/
def FullIndividualQuotients : Prop :=
  ∀ (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)),
  ∀ V : Subgroup ((⊤ : Subgroup (Gal i.K))), IsOpen (V : Set ((⊤ : Subgroup (Gal i.K)))) → 0 < V.index →
  ∀ F : IntermediateField i.K (AlgebraicClosure i.K), FiniteDimensional i.K F →
    F.fixingSubgroup = V.map ((⊤ : Subgroup (Gal i.K))).subtype →

  ∀ r : ℕ, 0 < r →
  letI := padicBlockAction p (Fin (2*g))
    (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
    (∃ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
      ∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
    (∀ z ∈ V, Set.MapsTo (τ i p c z • ·) S S) →
    ∃ A : AbelianVariety ↥F, A.dim = 2 * (r*g) ∧ ActualQuotient A (ρ i) c S k (r*g)


variable (data : ∀ i, TorusAction i (ρ i))

private theorem source_torsion (i : Member g d) (n : ℕ) (hn : 0 < n)
    (t : TorusAction i (ρ i)) :
    {x : i.variety.Points | n • x = 0}.Finite ∧
      {x : i.variety.Points | n • x = 0}.ncard ≤ n ^ (2 * g) := by
  obtain ⟨hf, hc⟩ := i.variety.division_card_eq t.embedding t.torus n hn
  rw [i.dimension] at hc
  refine ⟨Set.finite_coe_iff.mp hf, ?_⟩
  rw [Set.ncard_def]
  exact hc.le

theorem full_individual_of_products
    (geometry : ProductGeometry) (quotients : HasFiniteQuotients)
    (comparison : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      ∃ ι : AlgebraicClosure K →+* ℂ,
        Nonempty (A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))) :
    FullIndividualQuotients ρ
      (familyRepresentation (fun i => (⊤ : Subgroup (Gal i.K))) (torusFamily ρ data)) := by
  intro i p hp c V _ _ F hF hfix r hr k hk S hS hstable
  obtain ⟨W, hW⟩ := hS
  let C := torusFamily ρ data i p c
  let L := stablePointGroup C k W
  have hsv := full_stablePointGroup_invariant (torusFamily ρ data) i p c V F hfix r k hk S W hW hstable
  obtain ⟨hfin, hann⟩ := stablePointGroup_finite C k W
  let : FiniteDimensional i.K F := hF
  let : NumberField F := NumberField.of_module_finite i.K F
  obtain ⟨X⟩ := geometry.base i.variety F hF
  obtain ⟨P⟩ := geometry.power X.variety r hr
  have hP : P.variety.dim = r * g := by rw [P.dim, X.dim, i.dimension]
  obtain ⟨B, f, u, hB, hf, hker, hu⟩ :=
    quotient_factors quotients P.variety (powerEquiv X P) L hfin
      (powerEquiv_stable X P L hsv) (p^k) hann
  obtain ⟨D⟩ := geometry.prod P.variety B
  obtain ⟨e, q, q', hcorner, he, hq⟩ := real_corners X P D f u hf (p^k) hu
  let E := splitEquiv X P D
  obtain ⟨ι, ⟨torus⟩⟩ := comparison B
  have hcard : Fintype.card (Fin r × Fin (2*g)) = 2 * B.dim := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hB, hP]
    ac_rfl
  obtain ⟨U⟩ := nonempty_layer_coordinates B ι torus p (Fin r × Fin (2*g)) hcard
  let T := fixedEndRing D.variety ⊥
  obtain ⟨act, hproj, hact⟩ := pair_representation T E C U e he
  refine ⟨D.variety, ?_, e, q, q', act, pairLayers E C U, hcorner, hproj,
    pairLayers_injective E C U, hact, ?_, ?_, ?_⟩
  · rw [D.dim, hB, hP, two_mul]
  · intro n hn
    obtain ⟨h1, h2⟩ := source_torsion ρ i n hn (data i)
    exact projected_torsion_bound E e.val he n hn h1 h2
  · apply pair_kernel E C U k S W hW q.val
    intro z
    rw [hq, hker, AddEquiv.apply_symm_apply]
  · exact layer_blocks E C U T (ρ i) c (fun f => f.val)
      (torusFamily_action ρ data i p c) act hact (point_blocks X P D)


section
variable {g d B : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
  [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
  [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
  (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      (⊤ : Subgroup (Gal i.K)) →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
  (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))

theorem full_member_stable
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : FullIndividualQuotients ρ τ) (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g)),
      BoundedCorners (productOrder j) B)
    (i : Member g d) (p : ℕ) [Fact p.Prime] :
    StableQuotients (S := fun _ : Unit => Fin (Module.finrank ℤ (MemberOrder i)))
      (fun _ => basisMatrices ρ b i) (B^(2*(2*g*g))) (modAction (τ i p (b i))) := by
  let J := ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g))
  apply stableQuotients_of_corners ρ b (fun j : J => productOrder j)
    (fun _ : Unit => i) i () (b i) _ hB hcorner
  · apply stableCorners_of_open ρ (fun j : J => productOrder j) i (b i)
      (τ i p (b i)) (hτ i p (b i))
    intro V ho hpos hindex r hr hr'
    intro W hW
    obtain ⟨F, hF, _, hdeg, hfix⟩ :=
      end_relative_field (⊤ : Subgroup (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)) (by simp) (C := 1) (by simp) V ho hindex
    let : FiniteDimensional i.K F := hF
    let : NumberField F := NumberField.of_module_finite i.K F
    obtain ⟨A, hA, hqA⟩ := hq i p (b i) V ho hpos F hF hfix r hr 1
      Nat.zero_lt_one (firstLevel W) (exists_firstLevelKernel W) hW
    let j : J := {
      K := ↥F
      variety := A
      dimension := hA.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g hr'))
      degree := by rw [one_mul] at hdeg; exact hdeg.trans (Nat.mul_le_mul_right _ i.degree) }
    exact ⟨j, hqA.toTateQuotient.toCornerQuotient⟩
  · intro x
    obtain ⟨z, hz⟩ := finBasis_generates (MemberOrder i) x
    exact ⟨z, linComb_of_integral_coefficients ℤ_[p] (matrixAction (ρ i) (b i))
      (Module.finBasis ℤ (MemberOrder i)) x z hz⟩


end
theorem geometric_full_member_stable {g d B : ℕ}
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g)),
      BoundedCorners (productOrder j) B)
    (i : Member g d) (p : ℕ) [Fact p.Prime] :
    let ρ := chosenHomology comparison (g := g) (d := d)
    let T := chosenTorus comparison (g := g) (d := d)
    let b := fun j => homologyCoordinates (T j).rank
    let E := torusFamily ρ T
    StableQuotients (S := fun _ : Unit => Fin (Module.finrank ℤ (MemberOrder i)))
      (fun _ => basisMatrices ρ b i) (B^(2*(2*g*g)))
      (modAction (familyRepresentation (fun j => (⊤ : Subgroup (Gal j.K))) E i p (b i))) := by
  intro ρ T b E
  have c : IntegralComparison := comparison.integral
  exact full_member_stable ρ (familyRepresentation (fun j => (⊤ : Subgroup (Gal j.K))) E) b

    (familyRepresentation_continuous (fun j => (⊤ : Subgroup (Gal j.K))) E)
    (full_individual_of_products ρ T (products_of_comparison c) quotients (fun A => c.complex A))
    hB hcorner i p
end Q473Plus.Lie.Primes
