import Mathlib

namespace Q473.MvEmbed2727

open MvPolynomial
open scoped Classical

variable {I K : Type*} [Fintype I] [Field K]

noncomputable def encode (x : I → K) : MvPolynomial I K :=
  ∑ i, C (x i) * X i

noncomputable def recover (p : MvPolynomial I K) (i : I) : K :=
  eval (fun j => if j = i then (1 : K) else 0) p

@[simp] theorem recover_encode (x : I → K) : recover (encode x) = x := by
  funext i
  simp [recover, encode, map_sum, mul_ite]

theorem encode_injective : Function.Injective (encode (I := I) (K := K)) :=
  Function.LeftInverse.injective recover_encode

theorem recover_multiset {s t : Multiset (I → K)}
    (h : s.map encode = t.map encode) : s = t := by
  have e : (recover (I := I) (K := K)) ∘ encode = id := funext recover_encode
  simpa only [Multiset.map_map, e, Multiset.map_id] using
    congrArg (Multiset.map (recover (I := I) (K := K))) h

end Q473.MvEmbed2727
