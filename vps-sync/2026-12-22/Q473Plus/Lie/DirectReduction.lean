import Q473Plus.Lie.IntrinsicSwap
namespace Q473Plus.Lie.Primes
open Q473.Rank Q473Plus.Effect.Swap

theorem traceModel_of_swap_gram
    {N R K L σ : Type} [Fintype N] [DecidableEq N]
    [CommRing R] [Field K] [Field L] [Fintype σ]
    {p D r : ℕ} [CharP L p]
    (A : σ → Matrix N N ℤ) (g : ℕ)
    (embed : R →+* K) (inj : Function.Injective embed) (reduce : R →+* L)
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
    (B : Matrix (Fin r) (Fin r) R) (hB : B * (Int.castRingHom R).mapMatrix M = 1)
    (hz : swapPoly (embed.mapMatrix (integralTensor e B)) (2*g) = 0)
    (E : Subalgebra L (Matrix N N L))
    (he : ∀ t, (Int.castRingHom L).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : Fin r → L, a = ∑ t, c t • (Int.castRingHom L).mapMatrix (e t))
    (hg : ∀ i j, M i j = (e i * e j).trace)
    (hmem : ∀ y : σ → L, linComb A y ∈ E) : TraceModel A g L := by
  have hu := gram_det_unit (K := L) M hM hd hp
  have hmap : reduce.mapMatrix ((Int.castRingHom R).mapMatrix M) =
      (Int.castRingHom L).mapMatrix M := by
    ext i j
    change reduce (M i j : R) = (M i j : L)
    rw [map_intCast]
  have hinv : reduce.mapMatrix B = ((Int.castRingHom L).mapMatrix M)⁻¹ := by
    have h := congrArg reduce.mapMatrix hB
    rw [map_mul, hmap, map_one] at h
    calc
      _ = reduce.mapMatrix B * (((Int.castRingHom L).mapMatrix M) *
          ((Int.castRingHom L).mapMatrix M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  refine traceModel_of_integral_gram A g E _ he hspan M hM hd hp ?_
    (reduce.mapMatrix (integralTensor e B)) ?_ (reduce_identity embed inj reduce _ _ hz) hmem
  · intro i j
    rw [hg, ← map_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum]
    rfl
  · intro i j a b
    rw [← hinv]
    change reduce (∑ t, (e t i a : R) * (∑ k, B t k * (e k j b : R))) = _
    simp only [map_sum, map_mul, map_intCast, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl

end Q473Plus.Lie.Primes

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes

theorem traceModel_of_excluded_order
    {N L σ : Type} [Fintype N] [DecidableEq N]
    [Field L] [Fintype σ]
    {p D r : ℕ} [CharP L p]
    (A : σ → Matrix N N ℤ) (g : ℕ) (hcard : Fintype.card N = 2*g)
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
    (exclude : ∀ y : Fin r → ℂ, ¬ Q473.Rank.hasRankOne (Q473.Rank.linComb e y))
    (hunit : ∃ c : Fin r → ℤ, (1 : Matrix N N ℤ) = ∑ t, c t • e t)
    (hmul : ∀ i j, ∃ c : Fin r → ℤ, e i * e j = ∑ t, c t • e t)
    (hsub : ∀ s, ∃ c : Fin r → ℤ, A s = ∑ t, c t • e t)
    (hg : ∀ i j, M i j = (e i * e j).trace) :
    TraceModel A g L := by
  obtain ⟨embed, reduce, B, inj, hB⟩ :=
    gram_localize (K := ℂ) (L := L) M hM (hd.trans_lt hp)
  obtain ⟨E, he, hspan, hmem⟩ := reduced_order L e A hunit hmul hsub
  refine traceModel_of_swap_gram A g embed inj reduce e M hM hd hp B hB
    ?_ E he hspan hg hmem
  · have hu : IsUnit ((Int.castRingHom ℂ).mapMatrix M).det := by
      rw [← RingHom.map_det, isUnit_iff_ne_zero]
      change (M.det : ℂ) ≠ 0
      exact_mod_cast hM
    have hmap : embed.mapMatrix ((Int.castRingHom (Localization.Away M.det)).mapMatrix M) =
        (Int.castRingHom ℂ).mapMatrix M := by
      ext i j
      change embed (M i j : Localization.Away M.det) = (M i j : ℂ)
      rw [map_intCast]
    have hb : embed.mapMatrix B = ((Int.castRingHom ℂ).mapMatrix M)⁻¹ := by
      have hh := congrArg embed.mapMatrix hB
      rw [map_mul, hmap, map_one] at hh
      calc
        _ = embed.mapMatrix B * (((Int.castRingHom ℂ).mapMatrix M) *
            ((Int.castRingHom ℂ).mapMatrix M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    have ht : embed.mapMatrix (integralTensor e B) = integralTensor e (embed.mapMatrix B) := by
      ext ⟨i,j⟩ ⟨a,b⟩
      change embed (∑ t, (e t i a : Localization.Away M.det) *
        (∑ k, B t k * (e k j b : Localization.Away M.det))) = _
      simp only [map_sum, map_mul, map_intCast]
      rfl
    rw [ht, hb]
    obtain ⟨F,hf,hgen,_⟩ := reduced_order ℂ e e hunit hmul
      (fun t => ⟨fun s => if s = t then 1 else 0,by simp⟩)
    have hgram (i j : Fin r) : ((Int.castRingHom ℂ).mapMatrix M) i j =
        ((Int.castRingHom ℂ).mapMatrix (e i) * (Int.castRingHom ℂ).mapMatrix (e j)).trace := by
      rw [← map_mul]
      change (M i j : ℂ) = _
      rw [hg]
      simp only [Matrix.trace, Matrix.diag_apply,Int.cast_sum]
      rfl
    have hbases := traceBases_of_inverse F _ hf hgen _ _ hgram
      (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)
    have hex (X : Matrix N N ℂ) (hx : X ∈ F) : ¬ Q473.Rank.hasRankOne X := by
      obtain ⟨c,rfl⟩ := hgen X hx
      have eq : Q473.Rank.linComb e c = ∑ t, c t • (Int.castRingHom ℂ).mapMatrix (e t) := by
        ext i j
        simp only [Q473.Rank.linComb_apply, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
        rfl
      rw [← eq]
      exact exclude c
    have hz := intrinsic_swap hbases hex
    rw [hcard] at hz
    convert hz using 2
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [casimir,integralTensor,pairMatrix, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rfl

end Q473Plus.Effect.Swap

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

theorem direct_member_model {L : Type}
    [Field L] {p D : ℕ} [CharP L p]
    (M : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) (Fin (Module.finrank ℤ (MemberOrder i))) ℤ)
    (hg : ∀ s t, M s t = (basisMatrices ρ b i s * basisMatrices ρ b i t).trace)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
    (geom : PoincareData i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a)) :
    TraceModel (basisMatrices ρ b i) g L := by
  have expand (r : MemberOrder i) : ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ,
      matrixAction (ρ i) (b i) r = ∑ t, c t • basisMatrices ρ b i t := by
    obtain ⟨c,hc⟩ := finBasis_generates (MemberOrder i) r
    refine ⟨c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_zsmul, basisMatrices]
  have reg : RegularGenerators (basisMatrices ρ b i) :=
    (geom.split.regular i.nonCM).reindex (Module.finBasis ℤ (MemberOrder i))
  have exclude := Q473.Rank.no_rankOne_of_split_model (basisMatrices ρ b i)
    (fun L _ _ _ y => reg.hasRepeatedBlocks L y) ℂ
  refine traceModel_of_excluded_order _ g (Fintype.card_fin _) (basisMatrices ρ b i)
    M hM hd hp exclude ?_ ?_ (fun t => expand (Module.finBasis ℤ _ t)) hg
  · have one : matrixAction (ρ i) (b i) 1 = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, matrixAction_mulVec, map_one, Matrix.one_mulVec]
      rfl
    rw [← one]
    exact expand 1
  · intro s t
    let e := Module.finBasis ℤ (MemberOrder i)
    have mul : matrixAction (ρ i) (b i) (e s * e t) =
        basisMatrices ρ b i s * basisMatrices ρ b i t := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, ← Matrix.mulVec_mulVec]
      simp only [basisMatrices, matrixAction_mulVec, map_mul]
      rfl
    rw [← mul]
    exact expand _


end Q473Plus.Effect.Swap
