import Q473Plus.Effect.ScaleScanPrincipal
import Q473Plus.Effect.TableFractionScan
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

theorem scaledTableScan
    (v : Fin r → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra L S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (x : ∀ j, Fin (l+1) → A j) (span : Algebra.adjoin L (Set.range (x i)) = ⊤)
    (p : Fin l → S) (g : J → S)
    (a₀ : Sˣ)
    (onto : Function.Surjective (targetFractionEnum v test))
    (ontoA : ∀ j, Function.Surjective (chartEnum (K:=L) (x j)))
    (hp : ∀ q, representsFraction v (P q) (p q / (a₀:S)))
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
      ∀ req, (∃ k, fractionScan C test B T X Xloc G U i eqs α field hf M solve y hy F hF hit k =
        some req) ↔ ∃ k, scanPrincipal C A H i (x i) span eqs α field hf u M (targetFractionEnum v test)
          (fun j => chartEnum (K:=L) (x j)) h t solve y hy F hF k = some req := by
  intro X B G Xloc U u
  let H' := fun j => ((H j).1 * (a₀:S),(H j).2)
  let h' := fun j => h j / a₀
  let p' := fun k => p k / (a₀:S)
  have hh' (j) : p' (idx j) = (h' j : S) := by
    unfold p' h'
    rw [hh]
    simp [div_eq_mul_inv]
  have he' (j) : (H' j).1 = (p' j)⁻¹ := by
    change (H j).1 * (a₀:S) = (p j / (a₀:S))⁻¹
    rw [he,inv_div,div_eq_mul_inv,mul_comm]
  have mem' (j) : H' j ∈ tupleSpace A h' t (1,0) := by
    simpa only [zpow_one] using scaleTuple A h t a₀ (1,0) (H j) (mem j)
  have hys' (j : J) (k : Fin l) : (x j k.succ : S) = p' (idx j) / p' k := by
    rw [hys]
    exact (div_div_div_cancel_right₀ a₀.ne_zero _ _).symm
  obtain ⟨hit,eq⟩ := tableFractionScan_eq C test idx P D T lookup i eqs α field hf M solve y hy F hF
    v hz A h' t H' x span p' g hp hd ht hh' he' mem' hy0 hys'
  refine ⟨hit,fun req => ?_⟩
  rw [eq]
  exact scaleScanPrincipal C A H i (x i) span eqs α field hf u M (targetFractionEnum v test)
    (fun j => chartEnum (K:=L) (x j)) h t solve y hy F hF a₀ onto ontoA req
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
