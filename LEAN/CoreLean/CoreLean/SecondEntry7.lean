module

public import CoreLean.VW4g4a
public import CoreLean.ParamLocR
public import CoreLean.SecondEntry2
public import CoreLean.SecondEntry6

@[expose] public section

/-! # `lem:second-entry`, SE7: the bonds near a cube are interior, and the vertex family of the step

A bond `(μ, x)` with `x` or `x + e_μ` in `□̃^r` has its six plaquettes in `□̃^{r+2}` (`six_of_near`): their corners
are within `|·|_∞ ≤ 2` of `x`, and `x` within `1` of `□̃^r`. For a walk `ω` with the cube `(□, 0)`, `□̃²` lies in
`X(ω)`; so the second entries of two quadruples which agree at the interior bonds of `X(ω)` agree at the bonds of
`VxRelLoc` for `□̃⁰` (`JAgree.near`). With `vw_ii_local` this gives the last statement of `lem:vertex-walks`(ii) for
the family of the step (`vwTIIK_fSource`): the `1`-forms of a term at two quadruples with the same configuration in
`G^c`, antisymmetric `2`-forms, and second entries equal at the interior bonds of the set of its walk, are equal.
-/

open Set Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet GridMaps LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)

lemma dinf_two_of {x a b : Fine} (ha : Blocks.dinf a x ≤ 1) (hb : Blocks.dinf b a ≤ 1) : Blocks.dinf b x ≤ 2 :=
  (Blocks.dinf_triangle b a x).trans (by omega)

/-- **The six plaquettes of a bond near `□̃^r` lie in `□̃^{r+2}`.** -/
lemma six_of_near {q : Cube S hM hR} {r : ℕ} {μ : Fin 4} {x : Fine} (hx : x ∈ enl q r ∨ x + unit _ μ ∈ enl q r) :
    SupportCont.Six (PlaqIn (enl q (r + 2))) μ x := by
  have hx1 : x ∈ enl q (r + 1) := by
    rcases hx with hx | hx
    · exact enl_mono q (Nat.le_succ r) hx
    · refine enl_of_dinf hx ?_
      rw [Blocks.dinf_comm]
      exact (dinf_add_unit x μ).trans (by norm_num)
  have h2 : ∀ z : Fine, Blocks.dinf z x ≤ 2 → z ∈ enl q (r + 2) := fun z hz =>
    enl_of_dinf hx1 (hz.trans (by norm_num))
  have hu : ∀ (y : Fine) (ν : Fin 4), Blocks.dinf (y + unit _ ν) y ≤ 1 := fun y ν => dinf_add_unit y ν
  have hs : ∀ (y : Fine) (ν : Fin 4), Blocks.dinf (y - unit _ ν) y ≤ 1 := fun y ν => dinf_sub_unit_le y ν
  have h0 : Blocks.dinf x x ≤ 1 := dinf_self_le_one x
  intro ν _
  refine ⟨⟨h2 _ (h0.trans (by norm_num)), h2 _ ((hu x ν).trans (by norm_num)),
    h2 _ ((hu x μ).trans (by norm_num)), h2 _ (dinf_two_of (hu x ν) (hu _ μ))⟩,
    ⟨h2 _ ((hs x ν).trans (by norm_num)), ?_, h2 _ (dinf_two_of (hs x ν) (hu _ μ)), ?_⟩⟩
  · rw [sub_add_cancel]; exact h2 _ (h0.trans (by norm_num))
  · rw [sub_add_cancel]; exact h2 _ ((hu x μ).trans (by norm_num))

variable {N : ℕ} [NeZero N]

/-- **Agreement at the interior bonds of a set containing `□̃^{r+2}`** gives the agreement at the bonds near `□̃^r`. -/
lemma JAgree.near {Y : Set Fine} {q : Cube S hM hR} {r : ℕ} (hY : enl q (r + 2) ⊆ Y) {Φ Φ' : Quad S N}
    (h : JAgree Y Φ Φ') {μ : Fin 4} {x : Fine} (hx : x ∈ enl q r ∨ x + unit _ μ ∈ enl q r) :
    Φ'.J μ x = Φ.J μ x :=
  (h.mono hY) μ x (six_of_near hx)

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

omit [NeZero N] in
/-- The set of the walk `(□)` of radius `0` is `□̃⁹`. -/
lemma walkZ_X (q : DCube hD) : (walkZ hD RW q).X = enl q.1 9 := by
  unfold RWalk.X
  rw [walkZ_cubes]
  simp

omit [NeZero N] in
lemma Quad.reset_congr {Φ Φ₂ : Quad S N} (hU : Φ.U = Φ₂.U) : Φ.reset = Φ₂.reset := by
  simp only [Quad.reset, hU]

variable {G : GaugeGroup N} (hG : G.LieInput) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The last statement of `lem:vertex-walks`(ii) for the family of the step**, in the core's local form. -/
theorem vwTIIK_fSource (hRW : 2 ≤ RW) (ι : vwTIII hD RW hRW) (Φ Φ₂ : Quad S N) (hU : Φ.U = Φ₂.U)
    (hc : ∀ μ x, Φ.U μ x ∈ G.complexified) (hK : ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x)
    (hK₂ : ∀ μ ν x, Φ₂.K ν μ x = -Φ₂.K μ ν x) (hJ : JAgree (vwTIIW hD RW hRW ι).X Φ Φ₂)
    (A : Form1 N (SequenceAverages.N0 S)) :
    fSource Φ.U (vwTIIK hG hme heM hD RW hRW ι Φ A) = fSource Φ.U (vwTIIK hG hme heM hD RW hRW ι Φ₂ A) := by
  have hRel : ∀ q, (walkZ hD RW q).X ⊆ (vwgW (vwTLW hD RW hRW) (walkZ hD RW) (supWalkRev hD RW) (vwTPW hD RW hRW) ι).X →
      VxRelLoc G (enl q.1 0) Φ Φ₂ := fun q hq => by
    refine ⟨hU, fun μ x hx => (JAgree.near (r := 0) ?_ hJ hx).symm, hK, hK₂, hc⟩
    rw [walkZ_X q] at hq
    exact (enl_mono q.1 (by norm_num)).trans hq
  have key := vw_ii_local hG (ωΛ := vwTLW hD RW hRW) (ωQ := walkZ hD RW) (ωT := supWalkRev hD RW)
    (ωP := vwTPW hD RW hRW) (fun ι Φ => vwTLK hG hme heM hD RW hRW ι Φ.reset)
    (fun ι Φ Φ₂ hU => by rw [Quad.reset_congr hU]) (vwTWT hme heM hD)
    (fun ι Φ => vwTPK hG hme heM hD RW hRW ι Φ.reset)
    (fun ι Φ Φ₂ hU => by rw [Quad.reset_congr hU]) ι Φ Φ₂ hU hRel A
  with_reducible exact key

end WalkFamilies
end CoreLean
