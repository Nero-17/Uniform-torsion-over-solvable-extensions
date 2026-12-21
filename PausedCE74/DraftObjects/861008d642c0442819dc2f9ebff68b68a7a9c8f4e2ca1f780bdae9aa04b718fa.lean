import Tate98L8

namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields Effect.RankTables
variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
  (A : AbelianVariety K) (P : PullbackModel A (base77 E))
  (D : A.Points → A.Points → AlgebraicClosure K)
  (c : AlgebraicClosure K → ZMod 3) (χ : Gal K → (ZMod 3)ˣ)
  (hd : ∀ (g : Gal K) (y z : A.Points), (3 : ℕ) • y = 0 → (3 : ℕ) • z = 0 →
    D (g • y) z = g (D y (g⁻¹ • z)))
  (hr : ∀ x y : A.Points, (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 → D y x ^ 3 = 1)
  (hc : ∀ (g : Gal K) (z : AlgebraicClosure K), z ^ 3 = 1 → c (g z) = (χ g).val * c z)
  {V : Type} [AddCommGroup V] (m : V ≃+ ↥(division P.variety.Points 3))

include hd hr hc in
theorem pairAction106P8 (s : Gal E) (x y : V) :
    c (D (points77 E A P (m (geo7Perm P.variety m s y)).val)
      (points77 E A P (m (geo7Perm P.variety m s x)).val)) =
    (χ (restriction26 E s).val).val *
      c (D (points77 E A P (m y).val) (points77 E A P (m x).val)) := by
  refine geoPair98L8 E A P (fun a b => c (D b a)) χ ?_ m s x y
  intro g a b ha hb
  have hga : (3 : ℕ) • (g • a) = 0 := by rw [smul_comm, ha, smul_zero]
  change c (D (g • b) (g • a)) = (χ g).val * c (D b a)
  rw [hd g b (g • a) hb hga, inv_smul_smul]
  exact hc g _ (hr a b ha hb)

include hd hr hc in
theorem pairInverse106P8 (s : Gal E) (x y : V) :
    c (D (points77 E A P (m (geo7Perm P.variety m s⁻¹ y)).val)
      (points77 E A P (m (geo7Perm P.variety m s⁻¹ x)).val)) =
    (χ ((restriction26 E s).val)⁻¹).val *
      c (D (points77 E A P (m y).val) (points77 E A P (m x).val)) := by
  have h := pairAction106P8 E A P D c χ hd hr hc m s⁻¹ x y
  rw [map_inv] at h
  exact h

end Q473Plus
