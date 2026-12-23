import s05_table_enumerate
import s05_table_pair_b

namespace Q473.Table1506
open Matrix Q473.CE74.Table1506

abbrev RationalTable (n : ℕ) := Fin n → Fin n → Fin n → ℚ

noncomputable def recoverTable {n : ℕ} (p : Gram n × Triple n) : RationalTable n :=
  fun i j => ((Int.castRingHom ℚ).mapMatrix (Matrix.of p.1))⁻¹ *ᵥ
    (fun k => (p.2 i j k : ℚ))

noncomputable def candidates (n : ℕ) (R S : ℤ) : Finset (RationalTable n) := by
  classical
  exact (tables n R S).image recoverTable

theorem mem_candidates {n : ℕ} {A : Type*} [Ring A] [Algebra ℚ A]
    (R S : ℤ) (b : Module.Basis (Fin n) ℚ A) (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ)
    (G : Gram n) (T : Triple n)
    (hG : ∀ i j, (G i j : ℚ) = B (b i) (b j))
    (hT : ∀ i j k, (T i j k : ℚ) = B (b k) (b i * b j))
    (hR : ∀ i j, |G i j| ≤ R) (hS : ∀ i j k, |T i j k| ≤ S)
    (hd : (Matrix.of G).det ≠ 0) :
    (fun i j => b.equivFun (b i * b j)) ∈ candidates n R S := by
  classical
  have eqG : (Int.castRingHom ℚ).mapMatrix (Matrix.of G) = gram b B := by
    ext i j
    exact hG i j
  have unitG : IsUnit (gram b B).det := by
    rw [← eqG, ← RingHom.map_det, isUnit_iff_ne_zero]
    change ((Matrix.of G).det : ℚ) ≠ 0
    exact_mod_cast hd
  unfold candidates
  refine Finset.mem_image.mpr ⟨(G,T), (mem_tables R S G T).mpr ⟨⟨hR, hd⟩, hS⟩, ?_⟩
  funext i j
  have eqT : (fun k => (T i j k : ℚ)) = triple b B i j := funext (hT i j)
  change ((Int.castRingHom ℚ).mapMatrix (Matrix.of G))⁻¹ *ᵥ
    (fun k => (T i j k : ℚ)) = b.equivFun (b i * b j)
  rw [eqG, eqT, columns b B unitG i j]

#print axioms mem_candidates
end Q473.Table1506
