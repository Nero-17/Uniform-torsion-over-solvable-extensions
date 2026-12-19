import Q473Plus.Effect.SectionEnum
namespace Q473Plus.Effect
open Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] [DecidableEq S]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (enum : ∀ j, ℕ → A j) (j₀ : J)

def twistScan (onto : ∀ j, Function.Surjective (enum j))
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j)) :
    Σ b : ℕ, {w : J → tupleSpace A h t (b,-1) // ∀ j, IsUnit ((w j).val.2 j)} := by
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
  let sol := certificate Nat.unpair (fun ⟨a,k⟩ => ⟨Nat.pair a k,Nat.unpair_pair a k⟩) check hit
  refine ⟨sol.val.1,w sol.val.1 sol.val.2,fun j => ?_⟩
  exact IsUnit.of_mul_eq_one _ (of_decide_eq_true sol.property j)
end Q473Plus.Effect
