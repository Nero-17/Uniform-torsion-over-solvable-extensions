import NumericCompare
import NumericIdentity
import Q473Plus.Effect.ScalarSearch
namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query PrimeSpectrum
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
  (c : ℕ → K) (solve : Query K Empty → Bool) (target : Query K (Fin n))

def numericSystemPair (n : ℕ) (a : ℕ × ℕ) : NumericSystem K n :=
  ⟨a.1,fun i => numericCoeffs c (numericMultiCode n (numericIndices _ a.2 i))⟩

def numericSystemCode (n a : ℕ) : NumericSystem K n :=
  numericSystemPair c n a.unpair

def numericSystemTest (a : ℕ) : Bool :=
  numericCompare solve target (numericSystemCode c n a)

def numericSystemFind (hit : ∃ a, numericSystemTest c solve target a = true) : NumericSystem K n :=
  numericSystemCode c n (scalarSearch _ hit 0 (Nat.zero_le _)).val

theorem numericSystemComplete (hc : Function.Surjective c)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (onto : Function.Surjective (numericKernel (K := K) (Ω := Ω) (n := n)))
    (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) K))) (cl : IsClosed Z)
    (spec : ∀ y : Fin n → Ω, Atlas.Query.holds id target y ↔ numericKernel (K := K) y ∈ Z) :
    ∃ hit : ∃ a, numericSystemTest c solve target a = true,
      zeroLocus (Query.equations id (numericSystemFind c solve target hit).2 :
        Set (MvPolynomial (Fin n) K)) = Z := by
  classical
  obtain ⟨J,hJ⟩ := (isClosed_iff_zeroLocus_ideal _).mp cl
  obtain ⟨m,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  choose v hv using fun i => numericMulti_onto c hc n (b i)
  have hit : ∃ a, numericSystemTest c solve target a = true := by
    refine ⟨Nat.pair m (Encodable.encode v),?_⟩
    apply (numericCompare_spec solve correct onto target Z spec _).mpr
    have h : Query.equations id (numericSystemCode c n (Nat.pair m (Encodable.encode v))).2 = J := by
      rw [numericSystemCode,Nat.unpair_pair]
      simp only [numericSystemPair,numericIndices,Encodable.encodek,
        Option.getD_some,Query.equations,numericCoeffs_poly]
      change Ideal.span (Set.range fun i => numericMulti c n (v i)) = J
      rw [show (fun i => numericMulti c n (v i)) = b from funext hv]
      exact hb
    rw [h,hJ]
  refine ⟨hit,(numericCompare_spec solve correct onto target Z spec _).mp ?_⟩
  exact (scalarSearch _ hit 0 (Nat.zero_le _)).property
end Q473Plus.Effect.Payload

