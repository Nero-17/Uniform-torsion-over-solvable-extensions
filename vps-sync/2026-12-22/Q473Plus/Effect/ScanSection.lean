import Q473Plus.Effect.ScanPrincipal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L S R J : Type} [Field L]
    [Encodable L] [DecidableEq L] [Field S] [Algebra L S] [DecidableEq S]
    [Fintype J] [Encodable J] [CommRing R] [Algebra L R] [IsReduced R] {d p l : ℕ}
    (A : J → Subalgebra L S) (f : ℕ → S) (g : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool)
    (E : List (Formula L (Fin d))) (r : Fin p → R) (F : List (Formula L (Fin p)))
    (rel : relations r F)
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)


theorem presentedGateRequest_section (code : ℕ) (req : RawRequest)
    (hc : presentedGateRequest A f g h t H solve E r F rel emit code = some req) :
    ∃ e : ℕ, 0 < e ∧ ∃ s ∈ tupleSpace A h t (-1,e), s ≠ 0 := by
  cases he : Encodable.decode (α := PlanDigits L d p) code with
  | none => simp [presentedGateRequest,he] at hc
  | some pair =>
    obtain ⟨v,G,q⟩ := pair
    cases hw : sectionDecode A f g l v with
    | none => simp [presentedGateRequest,he,hw] at hc
    | some w =>
      have ok : witnessGate A h t H w = true := by
        by_contra bad
        simp [presentedGateRequest,he,hw,bad] at hc
      obtain ⟨e,b,c,s,W,inv,V⟩ := w
      obtain ⟨pos,mem,nz,_⟩ := (sectionGate_iff A h t H e b c s W V).mp ⟨inv,ok⟩
      exact ⟨e,pos,s,mem,nz⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z : ℕ} (C : SeedAtlas a n)
  (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
  (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (enumS : ℕ → S) (enumA : ∀ j, ℕ → A j) (h t : J → Sˣ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
  [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 2000000

theorem scanPrincipal_section (code : ℕ) (req : RawRequest)
    (hc : scanPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF code =
      some req) :
    ∃ e : ℕ, 0 < e ∧ ∃ s ∈ tupleSpace A h t (-1,e), s ≠ 0 := by
  obtain ⟨P,v,hv⟩ := (scanPrincipal_iff C A H i x span eqs α field hf u M enumS enumA h t
    solve y hy F hF req).mp ⟨code,hc⟩
  let := awayRightAlgebra (chartExpression (tensorGenerators (K:=K) C.x y) P)
  unfold principalGate at hv
  exact presentedGateRequest_section A enumS enumA h t H solve eqs _ _ _ _ v req hv
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
