import Q473Plus.Effect.SyntaxPrincipal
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

def scanPrincipal (v : ℕ) : Option RawRequest := do
  let (P,code) ← Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) v
  syntaxPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P
      (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl code

theorem scanPrincipal_iff (req : RawRequest) :
    (∃ v, scanPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF v =
       some req) ↔
     ∃ P code, principalGate C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P
      (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl code = some req := by
  constructor
  · rintro ⟨v,hv⟩
    unfold scanPrincipal at hv
    cases hd : Encodable.decode (α := Formula K (Fin (C.m+m)) × ℕ) v with
    | none => rw [hd] at hv; contradiction
    | some pair =>
      obtain ⟨P,code⟩ := pair
      refine ⟨P,code,?_⟩
      rw [hd] at hv
      simp only [Option.bind_some,Option.bind_eq_bind,syntaxPrincipal_eq] at hv
      exact hv
  · rintro ⟨P,code,hcode⟩
    refine ⟨Encodable.encode (P,code),?_⟩
    unfold scanPrincipal
    rw [Encodable.encodek]
    simp only [Option.bind_some,Option.bind_eq_bind,syntaxPrincipal_eq]
    exact hcode
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
