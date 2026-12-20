import HilbertConeLegal
import HilbertReal24Mark

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {n r m N : ℕ} [NeZero N] {x : Fin n → L}
    {P : Query K (Fin r)} {G : Query K (Fin 3 × Fin r)}
    {origin : Fin r → Fin n} {mark : Fin (m+m) → Fin r → Fin n}
    {z : Fin (m+m) → Fin (m+m) → K} {A : Fin (m+m) → Fin r → Fin r → Fin n}
    {rest : Query K (Fin n)}

def HilbertConeMark.readInput (d : HilbertConeMark P G origin mark z A N x)
    (odd : Odd N) (primitive : IsPrimitiveRoot d.ζ N)
    (card : letI := d.ag; Nat.card (torsionPoints N d.S) = N ^ (m+m))
    (nz : ∀ i j, d.U j * d.U i ≠ 0)
    (ok : Query.holds (id : K → K) (hilbertMarkValid 1 rest P G N origin mark z A) x) :
    HilbertMarkInput K x r m N := by
  letI := d.ag
  refine { P := P, G := G, origin := origin, mark := mark, S := d.S, ag := d.ag,
           points := d.points, graph := d.graph, odd := odd, ζ := d.ζ,
           primitive := primitive, w := d.w, card := card, z := z, std := d.std,
           A := A, U := d.U, entries := d.entries, nz := nz, comm := ?_, tests := ?_ }
  · intro b hb
    have h : b = d.b := by
      funext i
      exact Subtype.ext (Subtype.ext ((hb i).symm.trans (d.coords i)))
    subst b
    exact d.comm
  · simp only [hilbertMarkValid, Query.holds, eachQuery_spec] at ok
    exact ok.2

theorem HilbertConeMark.readUniqueBasis (d : HilbertConeMark P G origin mark z A N x)
    (odd : Odd N) (primitive : IsPrimitiveRoot d.ζ N)
    (card : letI := d.ag; Nat.card (torsionPoints N d.S) = N ^ (m+m))
    (nz : ∀ i j, d.U j * d.U i ≠ 0)
    (ok : Query.holds (id : K → K) (hilbertMarkValid 1 rest P G N origin mark z A) x) :
    letI := d.ag
    ∃! e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N d.S,
      (∀ i, x ∘ mark i = (e (Pi.single i 1)).val.val) ∧
      ∀ u v, d.w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j) :=
  (d.readInput odd primitive card nz ok).uniqueBasis

end Q473Plus.Effect.Payload
