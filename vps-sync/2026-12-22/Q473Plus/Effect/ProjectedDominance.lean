import Q473Plus.Effect.GenericDominance
import Q473Plus.Effect.AffineEdge
import Q473Plus.Effect.LiftUnit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial Cardinal
variable {A R K Ω : Type} [CommRing A] [IsDomain A] [CommRing R] [Field K]
  [Algebra K A] [Algebra K R] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {d m : ℕ}

def projectedChart (F : List (Formula K (Fin m))) (g : Fin d → Formula K (Fin m)) :
    Query K (Fin d) :=
  .some m (.both (Query.rename Sum.inl (patchBase F)) (Query.eachQuery 1 fun i =>
    .atom (.zero (.sub ((g i).relabel Sum.inl) (.var (.inr i))))))

omit [IsAlgClosed Ω] in
theorem projectedChart_spec (F : List (Formula K (Fin m))) (g : Fin d → Formula K (Fin m))
    (y : Fin d → Ω) :
    Atlas.Query.holds id (projectedChart F g) y ↔
      ∃ w : Fin m → Ω, Atlas.Query.holds id (patchBase F) w ∧ ∀ i, chartExpression w (g i) = y i := by
  simp only [projectedChart,Atlas.Query.holds,Query.holds_rename,Query.eachQuery_spec,Test.holds,
    Formula.poly,map_sub,Formula.eval_relabel,aeval_X,Sum.elim_inr,sub_eq_zero,expression_aeval]
  rfl

omit [IsDomain A] in
set_option maxHeartbeats 900000 in
theorem projectedChart_range (large : ℵ₀ < #Ω)
    (small : ∀ w : PrimeSpectrum R, Countable ((Spec (CommRingCat.of R)).residueField w))
    (σ : A →ₐ[K] R) (x : Fin d → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (r : Fin m → R) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (F : List (Formula K (Fin m))) (rel : relations r F)
    (g : Fin d → Formula K (Fin m)) (hg : ∀ i, chartExpression r (g i) = σ (x i))
    (y : Fin d → Ω) (z : PrimeSpectrum A) (hy : affineRef (K := K) x y z) :
    Atlas.Query.holds id (projectedChart F g) y ↔ z ∈ Set.range (PrimeSpectrum.comap σ.toRingHom) := by
  obtain ⟨v,hv,rfl⟩ := hy
  rw [projectedChart_spec]
  constructor
  · rintro ⟨w,hw,eq⟩
    obtain ⟨u,hu⟩ := (patch_points r span F rel w).mp ((patchBase_spec _ _).mp hw)
    have same : (u.comp σ).comp (aeval x) = v.comp (aeval x) := by
      ext i
      simp only [AlgHom.comp_apply,aeval_X]
      rw [← hg,expression_map,show (fun k => u (r k)) = w from funext hu,hv,eq]
    have onto : Function.Surjective (aeval (R := K) x) := by
      rw [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval,full]
    have e : u.comp σ = v := by
      ext t
      obtain ⟨p,rfl⟩ := onto t
      exact DFunLike.congr_fun same p
    subst v
    exact ⟨Spec.map (CommRingCat.ofHom u.toRingHom) (IsLocalRing.closedPoint Ω),rfl⟩
  · rintro ⟨w,hw⟩
    let : Countable ((Spec (CommRingCat.of R)).residueField w) := small w
    obtain ⟨u,hu,_⟩ := Query.lift_geometric (Spec.map (CommRingCat.ofHom σ.toRingHom)) large
      (Spec.map (CommRingCat.ofHom v.toRingHom)) w hw
    have e : CommRingCat.ofHom σ.toRingHom ≫ Spec.preimage u = CommRingCat.ofHom v.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage,hu]
    have evalσ (t : A) : (Spec.preimage u).hom (σ t) = v t :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t
    let ρ : R →ₐ[K] Ω := ⟨(Spec.preimage u).hom,fun k => by
      change (Spec.preimage u).hom (algebraMap K R k) = _
      rw [← σ.commutes k,evalσ,v.commutes]⟩
    refine ⟨fun i => ρ (r i),(patchBase_spec _ _).mpr ((patch_points r span F rel _).mpr
      ⟨ρ,fun _ => rfl⟩),?_⟩
    intro i
    rw [← expression_map ρ r,hg,← hv]
    exact evalσ _
theorem generated_finiteType (x : Fin m → R) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    Algebra.FiniteType K R := by
  classical
  exact ⟨⟨(Set.finite_range x).toFinset,by simpa using full⟩⟩

theorem generated_ft (x : Fin m → R) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (generated_finiteType x full))

set_option maxHeartbeats 900000 in
theorem projectedTest_spec [Countable K] (large : ℵ₀ < #Ω)
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (σ : A →ₐ[K] R) (x : Fin d → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin d))) (source : relations x E)
    (r : Fin m → R) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (F : List (Formula K (Fin m))) (rel : relations r F)
    (g : Fin d → Formula K (Fin m)) (hg : ∀ i, chartExpression r (g i) = σ (x i)) :
    ∀ b q, genericTest solve E (projectedChart F g) (b,q) = true ↔
      chartExpression x q ≠ 0 ∧ (PrimeSpectrum.basicOpen (chartExpression x q) : Set (PrimeSpectrum A)) ⊆
      signedImage (Set.range (PrimeSpectrum.comap σ.toRingHom)) b := by
  let π := Spec.map (CommRingCat.ofHom (algebraMap K A))
  let : LocallyOfFiniteType π := generated_ft x full
  let : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := generated_ft r span
  refine genericTest_spec x _ solve correct E _ (affineRef (K := K) x) ?_ ?_ ?_
    (projectedChart_range large (fun w => Query.residue_countable
      (Spec.map (CommRingCat.ofHom (algebraMap K R))) w) σ x full r span F rel g hg)
  · intro z
    let : Countable ((Spec (CommRingCat.of A)).residueField z) := Query.residue_countable π z
    obtain ⟨y,hy,hz⟩ := Query.lift_geometric π large
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) z (Subsingleton.elim _ _)
    obtain ⟨u,hu,_⟩ := patch_factor π (𝟙 _) (Category.id_comp _) y hy 1
      ⟨_,by simp; exact Set.mem_univ _,rfl⟩
    refine ⟨fun i => u (x i),(patchBase_spec _ _).mpr
      ((patch_points x full E source _).mpr ⟨u,fun _ => rfl⟩),u,fun _ => rfl,?_⟩
    rw [Category.comp_id] at hu
    rw [hu,hz]
  · intro y hy
    obtain ⟨u,hu⟩ := (patch_points x full E source _).mp ((patchBase_spec _ _).mp hy)
    exact ⟨_,u,hu,rfl⟩
  · rintro y z ⟨u,hu,rfl⟩ q
    refine Iff.trans ?_ (basic_value u (chartExpression x q)).symm
    rw [expression_aeval,expression_map,show (fun i => u (x i)) = y from funext hu]

omit [IsDomain A] in
theorem generated_presentation (σ : A →ₐ[K] R)
    (x : Fin d → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (r : Fin m → R) (span : Algebra.adjoin K (Set.range r) = ⊤) :
    σ.toRingHom.FinitePresentation := by
  let : Algebra.FiniteType K A := generated_finiteType x full
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have h : σ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show σ.toRingHom.comp (algebraMap K A) = algebraMap K R from RingHom.ext σ.commutes]
    exact RingHom.finiteType_algebraMap.mpr (generated_finiteType r span)
  let := σ.toRingHom.toAlgebra
  exact Algebra.FinitePresentation.of_finiteType.mp (show Algebra.FiniteType A R from h)

def projectedDominance [Encodable K] [Countable K] (large : ℵ₀ < #Ω)
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T]
    (k : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion k]
    (σ : A →ₐ[K] R) (x : Fin d → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin d))) (source : relations x E)
    (r : Fin m → R) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (F : List (Formula K (Fin m))) (rel : relations r F)
    (g : Fin d → Formula K (Fin m)) (hg : ∀ i, chartExpression r (g i) = σ (x i)) :
    {b : Bool // b = true ↔ IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)} :=
  let h := projectedTest_spec large solve correct σ x full E source r span F rel g hg
  let fp := generated_presentation σ x full r span
  ⟨(decideDominance x σ.toRingHom fp full _ h).val,
    decideDominance_spec x k σ.toRingHom fp full _ h⟩

theorem exists_projectedChart_iff [Countable K] (large : ℵ₀ < #Ω)
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (σ : A →ₐ[K] R) (x : Fin d → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin d))) (source : relations x E)
    (r : Fin m → R) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (F : List (Formula K (Fin m))) (rel : relations r F)
    (g : Fin d → Formula K (Fin m)) (hg : ∀ i, chartExpression r (g i) = σ (x i)) :
    (∃ q, genericTest solve E (projectedChart F g) (true,q) = true) ↔ Function.Injective σ := by
  have ok := projectedTest_spec large solve correct σ x full E source r span F rel g hg
  change _ ↔ Function.Injective σ.toRingHom
  rw [← generic_image_iff]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hn,hs⟩ := (ok true q).mp hq
    exact hs (show zeroPrime A ∈ PrimeSpectrum.basicOpen (chartExpression x q) from hn)
  · intro h
    obtain ⟨t,ht,hs⟩ := generic_basic
      (PrimeSpectrum.isConstructible_range_comap (generated_presentation σ x full r span)) h
    have onto : Function.Surjective (aeval (R := K) x) := by
      rwa [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨p,hp⟩ := onto t
    obtain ⟨q,hq⟩ := formula_surj p
    refine ⟨q,(ok true q).mpr ?_⟩
    rw [← expression_aeval,hq,hp]
    exact ⟨ht,hs⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
