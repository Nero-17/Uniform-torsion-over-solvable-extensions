import Q473Plus.Effect.ScanCorrect
import Q473Plus.Effect.ProjectiveTableGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxSize 4500 in
theorem projective_table_scan {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω] [DecidableEq I]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (enum : Fin q ≃ I) (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
     (d : Fin l ≃ live g)
    (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
    (charts : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)))
    (a : Transitions (fun j : Σ i, Fin (r i) => X.basicOpen (s j.1 j.2)))
    (c : (Σ i, Fin (r i)) → (Σ i, Fin (r i)) → X.functionField)
    (hc : ∀ i j : Σ i, Fin (r i), letI : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)) := hs
                 letI : Nonempty (X.basicOpen (s i.1 i.2) ⊓ X.basicOpen (s j.1 j.2) : X.Opens) :=
                   affine_meet_nonempty
                 X.germToFunctionField _ (a.val i j) = c i j)
    [IsProper π] [Smooth π] (refs : SchemeCitations) {dim : ℕ}
    (dimension : topologicalKrullDim X = dim) (hd : 0 < dim) (general : ratioDimension π a.line = dim)
    [Fintype (live g)] [Encodable (Σ i, Fin (r i))] [DecidableEq (Σ i, Fin (r i))]
    (i : Σ j, Fin (r j)) (applySolver : onEmptyPatch π a.line g solver)
    (f : ℕ → X.functionField) (onto : Function.Surjective f)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    let J := Σ i, Fin (r i)
    let U := fun j : J => X.basicOpen (s j.1 j.2)
    letI : ∀ j, Nonempty (U j) := hs
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    let A := fun j => imageRing π (U j)
    let h := fun j : J => pivots g j.1
    ∀ (t : J → X.functionFieldˣ) (H : Fin l → X.functionField × (∀ j, A j))
      (y : ∀ j, Fin (l+1) → A j) (E : List (Formula L (Fin (l+1))))
      (_ : ∀ j, (t j : X.functionField) = c i j)
      (_ : ∀ j, (y j 0 : X.functionField) = (X.germToFunctionField _ (s j.1 j.2))⁻¹)
      (_ : ∀ j q, (y j (Fin.succ q) : X.functionField) =
        (pivots g j.1 : X.functionField) / (pivots g (d q) : X.functionField))
      (_ : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (_ : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹)
      (full : Algebra.adjoin L (Set.range (y i)) = ⊤) (_ : relations (y i) E),
    let u := padCoordinates _ (liveLookup enum (fun q => (d q).val)) (fun q => (H q).2 i)
    letI := (seed_tensor_reduced (L:=L) C).2
    let generate := scanPrincipal C A H i (y i) full E α field hf u M f
      (fun j => chartEnum (K:=L) (y j)) h t solve w hw F hF
   
    (∀ v req, generate v = some req → planValid C Ω solver req) ∧
    (∀ (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
      (_ : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
      [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
      {Y : Scheme.{0}} [Nonempty Y]
      (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
      (p : Y ⟶ X) [IsDominant p], p ≫ π = j ≫ pullback.snd _ e →
      ∃ v req, generate v = some req) := by
  let := baseField π
  intro J U
  let : ∀ j, Nonempty (U j) := hs
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  intro A h t H y E ht hy0 hys mem he full rel u
  let aff : ∀ j : J, IsAffineOpen (U j) := fun j => (projective_affine g π j.1).basicOpen _
  obtain ⟨hp,t₀,H₀,y₀,E₀,ht₀,hy₀,hys₀,norm,mem₀,he₀,pivot,gen,rel₀,ontoA,gate⟩ :=
    projective_table_gate π g d r s charts hs a c hc refs dimension hd general f onto solve large correct i
  have teq : t₀ = t := funext fun j => Units.ext ((ht₀ j).trans (ht j).symm)
  subst t₀
  have yeq : y₀ = y := by
    funext j k
    apply Subtype.ext
    exact Fin.cases ((hy₀ j).trans (hy0 j).symm) (fun q => (hys₀ j q).trans (hys j q).symm) k
  subst y₀
  have Heq : H₀ = H := by
    funext q
    have eq := (he₀ q).trans (he q).symm
    obtain ⟨a,ha⟩ := mem₀ q
    obtain ⟨b,hb⟩ := mem q
    rw [← ha,← hb] at eq ⊢
    exact congrArg _ (Subtype.ext (show a.val = b.val from eq))
  subst H₀
  have cover : iSup U = ⊤ := by
    unfold U
    rw [iSup_sigma]
    simp only [charts,projective_cover]
  let := (seed_tensor_reduced (L:=L) C).2
  let enumA := fun j => chartEnum (K:=L) (y j)
  intro generate
  constructor
  · exact scanPrincipal_valid C basis M table large base w hw F hF π U aff solver ext g Sigma.fst
      (fun j => X.basicOpen_le _) t i enum d α a.line a.triv applySolver field hf cover hp norm
      H mem he pivot (y i) (gen i) E rel f enumA onto ontoA solve correct
  · intro e hbase _ Y _ j _ p _ compat
    obtain ⟨P,σ,_,dom,_⟩ := formula_seed_dominant C base e hbase w hw j p π compat
      (atlasMap π U aff i) (atlas_base π U aff i)
    let b := chartExpression (tensorGenerators (K:=K) C.x w) P
    let := awayRightAlgebra b
    let : DecidableEq (Localization.Away b) := Classical.decEq _
    have facts := dual_principal C.x w C.full hw C.E F C.rel hF P b rfl
    let R := principalTuple b (tensorGenerators (K:=K) C.x w)
    let V := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
    let emit := emitRequest C A H i (y i) (gen i) E α field hf u M (awayLeftMap b) R facts.1
      (refineEquations (tensorEquations C.E F) P) V
    obtain ⟨code₀,req,hreq₀⟩ := gate V _ facts.2.2.1 facts.2.2.2.1 σ emit
    have got := (gateRequest_iff A f enumA h t H solve E₀ V _ emit onto ontoA large correct
      i (atlasMap π U aff i) (y i) full rel₀ facts.2.2.1 facts.2.2.2.1 req).mp ⟨code₀,hreq₀⟩
    obtain ⟨code,hreq⟩ := (gateRequest_iff A f enumA h t H solve E V _ emit onto ontoA large correct
      i (atlasMap π U aff i) (y i) full rel facts.2.2.1 facts.2.2.2.1 req).mpr got
    obtain ⟨v,hv⟩ := (scanPrincipal_iff C A H i (y i) (gen i) E α field hf u M f enumA h t solve
      w hw F hF req).mpr ⟨P,code,by rw [principalGate_eq]; exact hreq⟩
    exact ⟨v,req,hv⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
