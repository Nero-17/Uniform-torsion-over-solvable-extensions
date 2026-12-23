import s03_574_restriction
import s03_574_symplecticblock
import s03_574_residualact
import s03_574_integrallayers

noncomputable section
namespace Q473.GaloisBlocks574

open Matrix SymplecticBlock574 IntegralLayers574 FixedField574
open scoped commutatorElement

variable {n ℓ : ℕ} [Fact ℓ.Prime]

private theorem sandwich (U V : Big n ℓ) :
    (U * V)ᵀ * J n ℓ * (U * V) = Vᵀ * (Uᵀ * J n ℓ * U) * V := by
  simp only [transpose_mul, mul_assoc]

def GSp (n ℓ : ℕ) [Fact ℓ.Prime] : Subgroup (Big n ℓ)ˣ where
  carrier := {U | ∃ c : (PadicInt ℓ)ˣ, U.valᵀ * J n ℓ * U.val = c.val • J n ℓ}
  one_mem' := by
    refine ⟨1, ?_⟩
    change (1 : Big n ℓ)ᵀ * J n ℓ * 1 = (1 : PadicInt ℓ) • J n ℓ
    simp
  mul_mem' := by
    rintro U V ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c*d, ?_⟩
    change (U.val * V.val)ᵀ * J n ℓ * (U.val * V.val) = (c.val * d.val) • J n ℓ
    rw [sandwich, hc, Matrix.mul_smul, Matrix.smul_mul, hd, mul_smul]
  inv_mem' := by
    rintro U ⟨c,hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h := sandwich U.val (U⁻¹).val
    rw [Units.mul_inv, transpose_one, one_mul, mul_one, hc, Matrix.mul_smul,
      Matrix.smul_mul] at h
    exact (show (c⁻¹).val • J n ℓ = (U⁻¹).valᵀ * J n ℓ * (U⁻¹).val by
      calc
        _ = (c⁻¹).val • (c.val • ((U⁻¹).valᵀ * J n ℓ * (U⁻¹).val)) :=
          congrArg (fun M : Big n ℓ => (c⁻¹).val • M) h
        _ = _ := by rw [← mul_smul, Units.inv_mul, one_smul]).symm

def blocks (n ℓ : ℕ) [Fact ℓ.Prime] : (Small n ℓ)ˣ →* (Big n ℓ)ˣ where
  toFun := blockUnit
  map_one' := Units.ext B_one
  map_mul' A C := Units.ext (B_mul A C)

theorem block_mem (A : (Small n ℓ)ˣ) : blockUnit A ∈ GSp n ℓ := by
  refine ⟨1, ?_⟩
  change (B A)ᵀ * J n ℓ * B A = (1 : PadicInt ℓ) • J n ℓ
  rw [preserves, one_smul]

variable {G : Type*} [Group G]

def Covers (ρ : G →* (Big n ℓ)ˣ) (H : Subgroup G) : Prop :=
  ∀ (i j : Fin n) (ij : i ≠ j) (a : PadicInt ℓ), blockUnit (elem ij a) ∈ H.map ρ

theorem lift_layers [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* (Big n ℓ)ˣ) (hn : 2 < n) (base : Covers ρ ⊤) (h : ℕ) :
    Covers ρ (D ⊤ h) := by
  induction h with
  | zero => exact base
  | succ h ih =>
    intro i j ij a
    obtain ⟨k, ki, kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    obtain ⟨u, hu, eu⟩ := ih i k ki.symm a
    obtain ⟨v, hv, ev⟩ := ih k j kj 1
    refine ⟨⁅u,v⁆, Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator hu hv), ?_⟩
    rw [map_commutatorElement, eu, ev]
    change ⁅blocks n ℓ (elem ki.symm a), blocks n ℓ (elem kj 1)⁆ =
      blocks n ℓ (elem ij a)
    rw [← map_commutatorElement, elem_comm ij ki.symm kj, mul_one]

theorem fixed_zero (ρ : G →* (Big n ℓ)ˣ) (H : Subgroup G) (hn : 2 < n)
    (cover : Covers ρ H) (z : Idx n → ZMod ℓ)
    (hz : ∀ σ ∈ H, ((ρ σ).val.map (PadicInt.toZMod (p := ℓ))).mulVec z = z) :
    z = 0 := by
  let S := (H.map ρ).comap (blocks n ℓ)
  have has : X574.Has (Residual574.act n ℓ) S := by
    intro i j ij
    refine ⟨Transvection574.transvection ℓ i j ij, ?_, fun v => ?_⟩
    · exact cover i j ij 1
    · apply Prod.ext
      · exact funext fun t => (Transvection574.shear ℓ i j ij v.1 v.2 t).1
      · exact funext fun t => (Transvection574.shear ℓ i j ij v.1 v.2 t).2
  let v : X574.V n ℓ := (fun i => z (.inl i), fun i => z (.inr i))
  have split : Sum.elim v.1 v.2 = z := by funext i; cases i <;> rfl
  have zero : v = 0 := by
    apply X574.fixed hn has
    intro A hA
    obtain ⟨σ, hσ, e⟩ := (show blockUnit A ∈ H.map ρ from hA)
    have he := hz σ hσ
    rw [e, ← split] at he
    change ((B A).map (PadicInt.toZMod (p := ℓ))).mulVec (Sum.elim v.1 v.2) =
      Sum.elim v.1 v.2 at he
    rw [reduced_action] at he
    change Residual574.run A v = v
    apply Prod.ext
    · exact funext fun i => congrFun he (.inl i)
    · exact funext fun i => congrFun he (.inr i)
  rw [← split, zero]
  funext i
  cases i <;> rfl

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)] [∀ i, TopologicalSpace (P i)]
  [∀ i, IsTopologicalGroup (P i)]

theorem galois_blocks (f : (E ≃ₐ[F] E) →* (∀ i, P i)) (hf : Continuous f)
    (hs : Function.Surjective f) (p q : ι) (hq : q ≠ p) (U : OpenSubgroup (P p))
    (iso : P q ≃* GSp n ℓ) (hn : 2 < n) :
    let fp : (E ≃ₐ[F] E) →* P p := (Pi.evalMonoidHom P p).comp f
    let K := IntermediateField.fixedField (U.toSubgroup.comap fp)
    let ρ : (E ≃ₐ[K] E) →* (Big n ℓ)ˣ :=
      (GSp n ℓ).subtype.comp (iso.toMonoidHom.comp
        ((Pi.evalMonoidHom P q).comp (f.comp (restrictHom K))))
    ∀ h : ℕ, Covers ρ (D ⊤ h) ∧
      ∀ z : Idx n → ZMod ℓ, (∀ σ ∈ D ⊤ h,
        ((ρ σ).val.map (PadicInt.toZMod (p := ℓ))).mulVec z = z) → z = 0 := by
  intro fp K ρ
  have base : Covers ρ ⊤ := by
    intro i j ij a
    let b : GSp n ℓ := ⟨blockUnit (elem ij a), block_mem _⟩
    obtain ⟨τ, _, eq, _⟩ := (restriction f hf hs p U).2 q hq 1 (iso.symm b)
    refine ⟨τ, Subgroup.mem_top _, ?_⟩
    change (iso (f (restrictHom K τ) q)).val = b.val
    change f (restrictHom K τ) q = iso.symm b at eq
    rw [eq, iso.apply_symm_apply]
  intro h
  have cover := lift_layers ρ hn base h
  exact ⟨cover, fixed_zero ρ _ hn cover⟩

#print axioms galois_blocks
end Q473.GaloisBlocks574
