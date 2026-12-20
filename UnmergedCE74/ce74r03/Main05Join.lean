import WordsProduct27
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem main05_single_dimension
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition)
    (p : ℕ) [Fact p.Prime]

    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) :
    ∃ u n : ℕ, Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      block w 0 q * n = (2 ^ q - 1) * u ∧
    ((3 ≤ n → ∃ A : AbelianVariety ℚ, A.dim = n ∧
      ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          ∀ l : {i : ℕ // i.Prime}, primeBlock27 n l,
        Continuous ρ ∧ Function.Surjective ρ ∧
        ∀ (l : ℕ) [h : Fact l.Prime], ∃ C : LayerCoordinates l (Fin (2*n)) A.Points,
          ∀ σ, wordEmbed ℤ_[l] n (ρ σ ⟨l,h.out⟩) =
            LayerCoordinates.representation (Gal ℚ) C σ) →
    ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ ∃ t : GroundMap B P.variety, (∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) ∧
        Nat.card (B.fieldTorsion (solvableLayer ↥E h)) * p ^ (2*n-2) =
          Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) * p ^ w h ∧
        (w h = 0 ↔ Nat.card (B.fieldTorsion (solvableLayer ↥E h)) * p ^ (2*n-2) =
          Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)))) := by
  let a := block w 0 q
  let b := 2 ^ q - 1
  have hb : 0 < b := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hq.ne')
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_right a hb
  have ha := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hn : 0 < b / a.gcd b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hd
    exact hb.ne' hd.symm
  have hf : a * (b / a.gcd b) = b * (a / a.gcd b) := by
    calc
      _ = (a / a.gcd b * a.gcd b) * (b / a.gcd b) := by rw [ha]
      _ = (b / a.gcd b * a.gcd b) * (a / a.gcd b) := by ac_rfl
      _ = _ := by rw [hd]
  have hc : Nat.Coprime (a / a.gcd b) (b / a.gcd b) :=
    Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨hu, hun⟩ := reduced_bounds bits period hq changes hn hf
  refine ⟨_, _, hc, hu, hun, hf, ?_⟩
  intro full
  let n := b / a.gcd b
  obtain ⟨_, hdim⟩ := denominator hq hu hun hc hf
  obtain ⟨A, dim, ρ, cont, surj, places⟩ := full hdim
  let F := fun i : ℕ => ∀ h : PLift i.Prime, primeBlock27 n ⟨i,h.down⟩
  letI : ∀ i, Group (F i) := fun i => by unfold F; infer_instance
  letI : ∀ i, TopologicalSpace (F i) := fun i => by unfold F; infer_instance
  let σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ∀ i, F i :=
    { toFun := fun g i h => ρ g ⟨i,h.down⟩
      map_one' := by funext i h; exact congrFun (map_one ρ) ⟨i,h.down⟩
      map_mul' := by intro x y; funext i h; exact congrFun (map_mul ρ x y) ⟨i,h.down⟩ }
  have hcont : Continuous σ := continuous_pi fun i => continuous_pi fun h =>
      (continuous_apply (⟨i,h.down⟩ : {i : ℕ // i.Prime})).comp cont
  have hsur : Function.Surjective σ := by
    intro x
    obtain ⟨g,hg⟩ := surj (fun l => x l.val ⟨l.property⟩)
    refine ⟨g, ?_⟩
    funext i h
    cases h
    exact congrFun hg ⟨i,by assumption⟩
  refine ⟨A, dim, ?_⟩
  intro r large hr
  obtain ⟨E, fin, run⟩ := leading_fields_symplectic (p := p) analytic bits period hq hc hu hun hr hf large
    quotients A dim poincare σ hcont hsur (by
    intro l hl
    obtain ⟨C,hC⟩ := places l
    let b : F l →* blockGSp ℤ_[l] n :=
      { toFun := fun x => x ⟨hl.out⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨C, b, ?_, ?_, ?_⟩
    · exact fun x => ⟨fun _ => x, rfl⟩
    · exact continuous_apply (⟨hl.out⟩ : PLift l.Prime)
    · exact MonoidHom.ext hC)
  letI nf : NumberField ↥E := NumberField.of_module_finite ℚ E
  obtain ⟨P, B, f, dp, db, en, simple, ker, card, sur, ⟨t, ht⟩, orders⟩ := run
  refine ⟨E, fin, nf, P, B, f, dp, db, en, simple, ker, card, sur, t, ht, ?_⟩
  intro h
  obtain ⟨hb, hpull⟩ := orders h
  refine ⟨hb, hpull, ?_⟩
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hmul : 2*r ≤ 2*r*2^h := Nat.le_mul_of_pos_right _ (by positivity)
  have he : 2*r*2^h - (2*n-2) + w h + (2*n-2) = 2*r*2^h + w h := by omega
  rw [hb, hpull, ← pow_add, ← pow_add, he]
  refine ⟨rfl, ?_⟩
  constructor
  · intro hw
    rw [hw, add_zero]
  · intro eq
    have same := (pow_right_strictMono₀ hp).injective eq
    omega

end Q473Plus


