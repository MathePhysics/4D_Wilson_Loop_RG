module

public import CoreLean.SBW40
public import CoreLean.WalkCalculusOne

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: families of the terms of one cube

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "By Lemma `walk-calculus`(i),
with the radius `0` for the first three and `2` for the last two, the five operators form families of walk terms on
`𝔔_w` with these constants." `one_cube_family` reduces `walk_calculus_i` for `𝔔_w = Qw c_w` to the properties of an
operator of one cube at the configurations small on `□̃⁹` with `α + α₁ < c_w` (`adm_qsmall`: admissibility on `□̃^{r+9}`
contains the domain `□̃⁹` of the cube with the radius `0`): locality on the bonds of `□̃⁵`, holomorphy along the moves,
covariance, and the block bound in `□̃^{r+4}`; off `𝒟` the term is `0`.
* `oneCubeT`, `adm_qsmall`, `one_cube_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The term of one cube as a continuous linear map, `0` off `𝒟`. -/
def oneCubeT (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
    Config N (SequenceAverages.N0 S) → Module.End ℂ (Fine → Mat)) (q : Cube S hM hR) (Φ : Quad S N) :
    (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  if hq : (toDomainsDirichlet S hM hR hD).InD q then LinearMap.toContinuousLinearMap (op q hq Φ.U) else 0

omit [NeZero N] in
/-- **Admissibility for `𝔔_w` on `□̃^{r+9}` gives the smallness on `□̃⁹`.** -/
lemma adm_qsmall {G : GaugeGroup N} {cw : ℝ} {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (r : ℕ) {Φ : Quad S N} (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) (enl q (r + 9)) Φ) :
    Φ ∈ QSmall G cw 9 q := by
  have hQ := hΦ q 0 hq (Nat.zero_le _) (tcube_mono S q.1 _ (by omega : 0 + 9 ≤ r + 9))
  simp only [Qw, if_pos rfl] at hQ
  exact hQ

/-- **The terms of one cube form a family of walk terms on `𝔔_w`** with the walks `((□, r))`, an expansion of their sum,
given locality on the bonds of `□̃⁵`, holomorphy along the moves, covariance and the block bound in `□̃^{r+4}` at the
configurations small on `□̃⁹` with `α + α₁ < c_w`. -/
theorem one_cube_family (G : GaugeGroup N) (r : ℕ) (hr : r ≤ RW)
    (κ₁ κ₂ : ObjKind (N := N) (S := S) (Fine → Mat)) (cw b : ℝ) (p : ℤ) (δ : ℝ) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hact₁ : ∀ u f, κ₁.act u f = fun x => Ad (u x) (f x)) (hact₂ : ∀ u f, κ₂.act u f = fun x => Ad (u x) (f x))
    (h0 : ∀ U X, HasBlockBound κ₁ κ₂ U ((0 : (Fine → Mat) →L[ℂ] (Fine → Mat)) : (Fine → Mat) → (Fine → Mat)) X b p δ)
    (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      Config N (SequenceAverages.N0 S) → Module.End ℂ (Fine → Mat))
    (hloc : ∀ q hq (U U' : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) → op q hq U = op q hq U')
    (hholo : ∀ q hq (U : Config N (SequenceAverages.N0 S)) v, Quad.move U v ∈ QSmall G cw 9 q →
      ∀ f, AnalyticAt ℂ (fun v' => op q hq (Quad.move U v').U f) v)
    (hcov : ∀ q hq (Φ : Quad S N) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
      Φ ∈ QSmall G cw 9 q → Φ.gauge u ∈ QSmall G cw 9 q →
      ∀ f, op q hq (Φ.U.gauge u) (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (op q hq Φ.U f x))
    (hbb : ∀ q hq (Φ : Quad S N), Φ ∈ QSmall G cw 9 q →
      HasBlockBound κ₁ κ₂ Φ.U (op q hq Φ.U) (enl q (r + 4)) b p δ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) op q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) op q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), oneCubeT (hD := hD) op q Φ) := by
  refine walk_calculus_i G r hr κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ (oneCubeT (hD := hD) op) hb hδ
    hn ?_ ?_ ?_ ?_
  · -- locality
    intro q Φ Φ' h
    unfold oneCubeT
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · rw [dif_pos hq, dif_pos hq]
      have h5 : enl q 5 ⊆ enl q (r + 9) := tcube_mono S q.1 _ (by omega)
      rw [hloc q hq Φ.U Φ'.U fun μ x hx hx' => (h.2.1 μ x (h5 hx) (h5 hx')).1]
    · rw [dif_neg hq, dif_neg hq]
  · -- holomorphy
    intro q U v hΦ
    unfold oneCubeT
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq]
      exact WalkLocal.triple_linear_family_analyticAt (F := fun v' => op q hq (Quad.move U v').U)
        (hholo q hq U v (adm_qsmall hq r hΦ))
    · simp only [dif_neg hq]
      exact analyticAt_const
  · -- covariance
    intro q Φ u hu hΦ hΦ' f
    unfold oneCubeT
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      rw [hact₁, hact₂]
      exact hcov q hq Φ u hu (adm_qsmall hq r hΦ) (adm_qsmall hq r hΦ') f
    · simp only [dif_neg hq, ContinuousLinearMap.zero_apply]
      rw [hact₂]
      funext x
      simp [Ad]
  · -- the block bound
    intro q Φ hΦ
    unfold oneCubeT
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      exact hbb q hq Φ (adm_qsmall hq r hΦ)
    · simp only [dif_neg hq]
      exact h0 Φ.U _

end WalkFamilies
end CoreLean

end
