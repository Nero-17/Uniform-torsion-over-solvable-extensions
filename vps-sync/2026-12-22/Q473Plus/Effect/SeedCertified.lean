import Q473Plus.Effect.SeedIntegralHit
import Q473Plus.Effect.Divide
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial Q473Plus.Dominance
set_option maxHeartbeats 2200000
variable (K : Type) [Field K] [Encodable K] [DecidableEq K]
def seedInteger (i : ℕ) : ℤ[X] :=
  AddMonoidAlgebra.ofCoeff ((Encodable.decode (α := ℕ →₀ ℤ) i).getD 0)
theorem seedInteger_hit (P : ℤ[X]) : seedInteger (Encodable.encode P.coeff) = P := by
  unfold seedInteger
  rw [Encodable.encodek]
  rfl
def seedVerify (d : ℕ) (p q : K[X]) (P : ℤ[X]) : Bool :=
  decide (0 < convDegree p ∧ convDegree P = d * convDegree p) &&
    checkSeedQuotient p q P && seedPrimeTest P
theorem seedVerify_iff (d : ℕ) (p q : K[X]) (P : ℤ[X]) :
    seedVerify K d p q P = true ↔ (0 < p.natDegree ∧ P.natDegree = d * p.natDegree) ∧
      p * q = P.map (algebraMap ℤ K) ∧ seedPrimeTest P = true := by
  simp only [seedVerify,Bool.and_eq_true,decide_eq_true_eq,convDegree_eq,
    checkSeedQuotient_iff,and_assoc]
def seedCertified (d i : ℕ) : Option (K[X] × ℤ[X]) := do
  let (a,b,c) ← Encodable.decode (α := ℕ × ℕ × ℕ) i
  let p := seedPolynomial K a
  let P := seedInteger c
  if seedVerify K d p (seedPolynomial K b) P then some (p,P) else none
variable [NumberField K]
theorem seedCertified_sound (d i : ℕ) (hd : d = Module.finrank ℚ K)
    (p : K[X]) (P : ℤ[X]) (h : seedCertified K d i = some (p,P)) :
    0 < p.natDegree ∧ seedPrimeTest P = true ∧ p ∣ P.map (algebraMap ℤ K) ∧
    P.natDegree = Module.finrank ℚ K * p.natDegree ∧ Irreducible p := by
  subst d
  unfold seedCertified at h
  obtain ⟨⟨a,b,c⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next hv =>
    obtain ⟨⟨hp,deg⟩,eq,good⟩ := (seedVerify_iff _ _ _ _ _).mp hv
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hp,good,⟨_,eq.symm⟩,deg,seedIntegral_sound K _ _ hp good ⟨_,eq.symm⟩ deg⟩
  next => contradiction
theorem seedCertified_hit (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (d : ℕ) (hd : d = Module.finrank ℚ K) :
    ∃ (i : ℕ) (p : K[X]) (P : ℤ[X]), seedCertified K d i = some (p,P) ∧
      Nonempty (AdjoinRoot p ≃ₐ[K] L) := by
  obtain ⟨p,P,hp,good,⟨q,hq⟩,deg,iso⟩ := seedIntegral_hit K L
  refine ⟨Encodable.encode (Encodable.encode p.coeff,Encodable.encode q.coeff,
    Encodable.encode P.coeff),p,P,?_,iso⟩
  have yes := (seedVerify_iff K d p q P).mpr ⟨⟨hp,hd ▸ deg⟩,hq.symm,good⟩
  simp [seedCertified,Encodable.encodek,seedPolynomial_hit,seedInteger_hit,yes]
#print axioms seedCertified_sound
#print axioms seedCertified_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
