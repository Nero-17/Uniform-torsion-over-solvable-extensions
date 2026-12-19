import Q473Plus.Effect.SectionChecks
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))

variable [DecidableEq S]

def pairScan (check : ℕ × ℕ → Bool) (hit : ∃ p, check p = true) :=
  (certificate Nat.unpair (fun ⟨a,k⟩ => ⟨Nat.pair a k,Nat.unpair_pair a k⟩) check hit).val

variable (onto : ∀ j, Function.Surjective (enum j))
open Filter

include hz hg hf in
set_option maxHeartbeats 800000 in
theorem twistCheck_agrees (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j)) :
    ∃ hit : ∃ p, twistCheck test G F j₀ p = true,
      let p := pairScan (twistCheck test G F j₀) hit
      (twistScan A h t enum j₀ onto units).1 = p.1 ∧
      ∀ j, ((twistScan A h t enum j₀ onto units).2.val j).val =
        (sectionEnum A h t enum j₀ (p.1,-1) (twistIndex (J := J) p.2 j).1).val := by
  let code := fun k => (Encodable.decode (α := J → ℕ × ℕ) k).getD 0
  let w := fun (b k : ℕ) j => sectionEnum A h t enum j₀ (b,-1) (code k j).1
  let check := fun p : ℕ × ℕ => decide (∀ j,
    (w p.1 p.2 j).val.2 j * enum j (code p.2 j).2 = 1)
  have hit : ∃ p, check p = true := by
    obtain ⟨b,hb⟩ := units.exists
    have each (j) : ∃ z : ℕ × ℕ,
        (sectionEnum A h t enum j₀ (b,-1) z.1).val.2 j * enum j z.2 = 1 := by
      obtain ⟨v,hv,u,hu⟩ := hb j
      obtain ⟨k,hk⟩ := sectionEnum_onto A h t enum j₀ onto (b,-1) ⟨v,hv⟩
      obtain ⟨l,hl⟩ := onto j (↑(u⁻¹))
      refine ⟨(k,l),?_⟩
      dsimp only
      rw [hk,hl]
      change v.2 j * _ = _
      rw [← hu,Units.mul_inv]
    choose c hc using each
    refine ⟨(b,Encodable.encode c),?_⟩
    simp only [check,w,code,Encodable.encodek,Option.getD_some,decide_eq_true_eq]
    exact hc
  have eq : twistCheck test G F j₀ = check := funext (twistCheck_eq test G F j₀ v hz A h t enum hg hf)
  rw [eq]
  exact ⟨hit,rfl,fun _ => rfl⟩

include hz hg hf in
set_option maxHeartbeats 800000 in
theorem auxCheck_agrees (existsSection : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    ∃ hit : ∃ p, auxCheck test G F j₀ p = true,
      let p := pairScan (auxCheck test G F j₀) hit
      (auxiliaryScan A h t enum onto j₀ existsSection).val.1 = p.1 ∧
      (auxiliaryScan A h t enum onto j₀ existsSection).val.2.1 =
        (localCandidate A h t enum j₀ (-1,p.1) p.2).1 := by
  let sections := fun k => (Encodable.decode (α := J → ℕ) k).getD 0
  let val := fun k j => enum j (sections k j)
  let generic := fun a : ℕ => fun k => (val k j₀ : S) / chartFactor h t (-1,a) j₀
  let valid := fun p : ℕ × ℕ => 0 < p.1 ∧ generic p.1 p.2 ≠ 0 ∧
    ∀ j, generic p.1 p.2 * chartFactor h t (-1,p.1) j = (val p.2 j : S)
  let check := fun p => decide (valid p)
  have hit : ∃ p, check p = true := by
    obtain ⟨a,ha,s,hs,hn⟩ := existsSection
    choose code eq using fun j => onto j ⟨_,hs j⟩
    let k := Encodable.encode code
    have values (j) : (val k j : S) = s * chartFactor h t (-1,a) j := by
      simp only [val,sections,k,Encodable.encodek,Option.getD_some,eq]
    have ge : generic a k = s := by
      unfold generic
      rw [values,mul_div_cancel_right₀ _ (show chartFactor h t (-1,a) j₀ ≠ 0 from Units.ne_zero _)]
    refine ⟨(a,k),decide_eq_true ?_⟩
    change 0 < a ∧ generic a k ≠ 0 ∧ ∀ j, generic a k * _ = _
    rw [ge]
    exact ⟨ha,hn,fun j => (values j).symm⟩
  have eq : auxCheck test G F j₀ = check := funext (auxCheck_eq test G F j₀ v hz A h t enum hg hf)
  rw [eq]
  exact ⟨hit,rfl,rfl⟩
end Q473Plus.Effect.Payload
