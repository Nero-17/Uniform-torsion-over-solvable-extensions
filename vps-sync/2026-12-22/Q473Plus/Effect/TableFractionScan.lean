import Q473Plus.Effect.FractionScan
import Q473Plus.Effect.PadCode
import Q473Plus.Effect.TableGeneratorCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m l q z r : ℕ} (C : SeedAtlas a n)
  (test : Formula L (Fin r) → Bool) (idx : J → Fin l)
  (P : Fin l → FractionPair L r) (D T : J → FractionPair L r)
  (lookup : Fin q → Option (Fin l)) (i : J)
  (eqs : List (Formula L (Fin (l+1)))) (α : L) (field : Coeff) (hf : Represents field α)
  (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
  [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 3300000

theorem tableFractionScan_eq
    (v : Fin r → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra L S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (x : ∀ j, Fin (l+1) → A j) (span : Algebra.adjoin L (Set.range (x i)) = ⊤)
    (p : Fin l → S) (g : J → S)
    (hp : ∀ q, representsFraction v (P q) (p q))
    (hd : ∀ j, representsFraction v (D j) (g j))
    (ht : ∀ j, representsFraction v (T j) (t j : S))
    (hh : ∀ j, p (idx j) = (h j : S))
    (he : ∀ k, (H k).1 = (p k)⁻¹)
    (mem : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (hy0 : ∀ j, (x j 0 : S) = (g j)⁻¹)
    (hys : ∀ j q, (x j q.succ : S) = p (idx j) / p q) :
    let X := tableFirstCode test P
    let B := P ∘ idx
    let G := tableGeneratorCode test idx P D
    let Xloc := localHCode X B i
    let U := padCode X B i lookup
    let u := padCoordinates (A i) lookup (fun k => (H k).2 i)
    ∃ hit : fractionDigitHit test G Xloc U i,
      fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit =
        scanPrincipal C A H i (x i) span eqs α field hf u M (targetFractionEnum v test)
          (fun j => chartEnum (K:=L) (x j)) h t solve y hy F hF := by
  intro X B G Xloc U u
  have hx := tableFirstCode_correct test P v hz A p hp H he
  have hb (j) : representsFraction v (B j) (h j : S) := (hh j) ▸ hp (idx j)
  have hg := tableGeneratorCode_correct test idx P D v hz A p g hp hd x hy0 hys
  have hl := localHCode_correct X B v A h t H mem hx hb i
  have hu := padCode_correct X B v A h t H mem hx hb i lookup
  have hit := fractionDigitHit_of_coordinates test G Xloc U i v hz A H x span u (hg i) hl hu
  exact ⟨hit,fractionScan_eq C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit
    v hz A h t H x span u hb ht hx hg hl hu⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
