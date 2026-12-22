import AtlasSection29Rel25PivotRaw
import AtlasSection27Geo
import AtlasSection27Kernel
import AtlasSection25PivotRaw
import AtlasSection25Raw
import AtlasSection25PivotQuery
import AtlasSection25Coords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
variable {b c r p m : ℕ}
def CrossCode22.GeoRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (U' V' : Fin r → Formula K (Fin p ⊕ Fin c))
    (t : Transition27 K r p c) : Prop :=
    ∃ (k : Fin b) (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r) (_ : i = code.i)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (dim : topologicalKrullDim (equationTarget H) = m)
    (av : ∀ j, IsAffineOpen (U j))
    (aw : ∀ j l, IsAffineOpen (U j ⊓ U l))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (_ : e = code.e) (he : 0 < e)
    ,
    letI := ne
    letI := baseField (equationBase H)
    letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
    letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => affine_base_tower (equationBase H)
    letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
    ∃ (x : ∀ j, Fin p → Γ(equationTarget H,U j)),
      (∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤) ∧
      (∀ j, relations (x j) ((test.E j).map (specializeGraphParameter z))) ∧
      let h := fun j => pivots (equationCoordinates H) (idx j) / pivots (equationCoordinates H) (idx i)
      let a := fun v => algebraMap Γ(equationTarget H,U i) (equationTarget H).functionField
        (chartExpression (x i) (specializeGraphParameter (K := K) z v))
      S = (fun j l => A j (test.f j l)) ∧ N = (fun j _ => B j) ∧
      (∀ j l, a (t.Y j l) ≠ 0) ∧
      (∀ j l, algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (x j l) * a (t.Y j l) = a (t.X j l)) ∧
      (∀ j, a (t.W j) ≠ 0) ∧
      (∀ j, (h j : (equationTarget H).functionField) * a (t.W j) = a (t.Z j))

theorem CrossCode22.toPivotRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (U' V' : Fin r → Formula K (Fin p ⊕ Fin c))
    (t : Transition27 K r p c) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : ∀ j, Query.holds id (t.ask (test.E code.i) A B U' V' j) (algebraMap L Ω ∘ z))
    (source : code.GeoRelative29 test S N H z A B U' V' t) :
    code.PivotRelative29 test S N H z A B U' V' := by
  obtain ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,data⟩ := source
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,rfl,rfl,hB,hA,nz,hv⟩ := data
  subst i
  let F := (equationTarget H).functionField
  let R := Γ(equationTarget H,U code.i)
  let h := fun j => ((pivots (equationCoordinates H) (idx j) / pivots (equationCoordinates H) (idx code.i)) : Fˣ).val
  let a := fun v => algebraMap R F (chartExpression (x code.i) (specializeGraphParameter (K := K) z v))
  let w := fun j t => algebraMap Γ(equationTarget H,U j) F (x j t)
  have out := (t.read (Ω := Ω) z (test.E code.i) A B U' V' (x code.i) (full code.i)
    (rel code.i) (algebraMap R F) (IsFractionRing.injective R F) w h hB hA nz hv).mp pass
  exact ⟨k,U,ne,idx,sub,code.i,rfl,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,x,full,rel,rfl,rfl,out⟩
#print axioms CrossCode22.toPivotRelative29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


