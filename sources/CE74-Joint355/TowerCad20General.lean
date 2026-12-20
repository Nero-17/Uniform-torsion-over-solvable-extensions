import TowerCad20Centres
import TowerCad20Forms

namespace Q473Plus.Cad
open MvPolynomial

variable (k : Type) {F ι : Type} [Field k] [Field F] [Algebra k F] [Finite ι]

def cadAffineRing (x : ι → F) (b : ι) : Subring F :=
  Subring.closure (Set.range (algebraMap k F) ∪ Set.range (fun i => x i / x b))

noncomputable def cadLocalTensor (R : Subring F) (n m : ℕ)
    (z : Fin m → Fin n → R) : CadForm k F n m :=
  cadPure k (fun u j => (z u j).val)

/-- The local span condition is required only on the standard affine charts.
The centre for each valuation and the number of summands are constructed. -/
theorem cad_general_from_affine_spans
    {n m : ℕ} (x : ι → F) (hx : x ≠ 0)
    (t : Fin n → F) (ht : IsTranscendenceBasis k t)
    (v : CadForm k F n m) (hv : v ≠ 0)
    (c : Fin (n+1) → F) (hc : c 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun j : Fin n => c j.succ / c 0))
    (hs : ∀ b, x b ≠ 0 → ∀ j,
      c j • v ∈ Submodule.span (cadAffineRing k x b)
        (Set.range (cadLocalTensor k (cadAffineRing k x b) n m))) :
    (∃ s : Fin n → F, IsTranscendenceBasis k s) ∧
    ∃ (r : ℕ) (ω : Fin (n+1) → CadForm k F n r),
      (ω 0 ≠ 0 ∧ ∃ g : Fin n → F, AlgebraicIndependent k g ∧
        ∀ j, ω j.succ = g j • ω 0) ∧
      ∀ j (O : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ O) →
        ∃ (l : ℕ) (d : Fin l → F) (z : Fin l → Fin r → Fin n → F),
          (∀ u, d u ∈ O) ∧ (∀ u e i, z u e i ∈ O) ∧
          ω j = ∑ u, d u • cadPure k (z u) := by
  refine ⟨⟨t, ht⟩, m, fun j => c j • v, cad_independent_of_frame k v hv c hc ha, ?_⟩
  intro j O ho
  obtain ⟨b, hb, hb'⟩ := cad_normalizing_coordinate O x hx
  have hle : cadAffineRing k x b ≤ O.toSubring := by
    apply Subring.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ho a
    · exact hb' a
  obtain ⟨l,d,z,h⟩ := cad_span_range_sum (R := ↥(cadAffineRing k x b))
    (M := CadForm k F n m) (cadLocalTensor k (cadAffineRing k x b) n m)
    (c j • v) (hs b hb j)
  exact cad_regular_at_valuation k (c j • v) O (cadAffineRing k x b)
    (fun _ hy => hle hy) l d z h

end Q473Plus.Cad
