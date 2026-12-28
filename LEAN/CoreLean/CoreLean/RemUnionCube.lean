module

public import CoreLean.RemIndex
public import CoreLean.ParamZUniv

@[expose] public section

/-! # The cube of the domain in the union of a gauge-fixing or Jacobian term (F599)

`lem:remainder-local`(ii) with F599: the gauge-fixing and Jacobian terms are assigned to the union of the cubes of
`π_n` which meet the open ball of the radius `½Ma_n` about the point, and admissibility on this union must give the
smallness of `lem:unit-objects` at the point. For the first end `x` of a bond of `𝖻(𝒪)` there is a cube `□ ∈ 𝒟` with
`x ∈ □̃⁰` (`exists_inD_enl0`); it has the index `n` (`index_eq_of_enl`), and every site of `□̃⁹` lies within
`11M_wa_n` of `x` (the centre within `M_wa_n`, the enlargement of the radius `10M_wa_n`), which is less than `½Ma_n`
for `22M_w < M`; so `□̃⁹` lies in every set which contains the sites within `½Ma_n` of `x` (`cube_of_ball`).
* `cube_of_ball`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {S : SeqDom} {n : ℕ}
variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **A cube of the index `n` at the first end of a bond of `𝖻(𝒪)`, inside the ball of the radius `½Ma_n`.** -/
theorem cube_of_ball (hn : n < S.k) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (hR3 : 3 ≤ S.R)
    (h22 : 22 * S.L ^ mw < S.L ^ S.mM) (c : LBond (oldSeq S n)) (hc : FromBO S n c)
    (Ys : Set (Site (SequenceAverages.N0 T)))
    (hYs : ∀ y : Site (SequenceAverages.N0 T),
      dist ((T).ef y) ((T).ef (LayerBump.initialFine (oldSeq S n) c)) <
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → y ∈ Ys) :
    ∃ q : Cube T hM hR, (toDomainsDirichlet _ hM hR hD).InD q ∧ (q.1 : ℕ) = n ∧
      LayerBump.initialFine (oldSeq S n) c ∈ enl (S := T) q 0 ∧ enl (S := T) q 9 ⊆ Ys := by
  -- the first end lies in `Ω_D`
  have hxD : (T).ef (LayerBump.initialFine (oldSeq S n) c) ∈ ΩD := by
    have h1 := (retained_of_fromBO (hmw := hmw) (hC := hC) hn (stepIn_walk (ΩD := ΩD) hmw hC hn hR) hc).1
    have e : (T).ef (LayerBump.initialFine (oldSeq S n) c) = c.1.2.1 := LayerBump.ef_initialFine (oldSeq S n) c
    rw [e]; exact h1
  obtain ⟨q, hq, hx⟩ := exists_inD_enl0 hD (LayerBump.initialFine (oldSeq S n) c) hxD
  have hqn := index_eq_of_enl S hn mw hmw hC hD 0 (by omega) q hq c hc hx
  refine ⟨q, hq, hqn, hx, fun y hy => hYs y ?_⟩
  have hd0 : dist ((T).ef (LayerBump.initialFine (oldSeq S n) c)) (cubeC hM hR (q := q)) ≤
      (((0 : ℕ) : ℝ) + 1) * sM T q.1 := hx
  have hd9 : dist ((T).ef y) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM T q.1 := hy
  have htri := dist_triangle ((T).ef y) (cubeC hM hR (q := q)) ((T).ef (LayerBump.initialFine (oldSeq S n) c))
  rw [dist_comm (cubeC hM hR (q := q))] at htri
  have hsM : sM T q.1 = ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n := by
    unfold sM; rw [hqn]; rfl
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have h22' : 22 * ((S.L ^ mw : ℕ) : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast h22
  have h1 : 22 * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    have := mul_lt_mul_of_pos_right h22' hsp
    linarith only [this]
  push_cast at hd0 hd9
  rw [hsM] at hd0 hd9
  linarith only [htri, hd0, hd9, h1]

end WalkFamilies
end CoreLean
