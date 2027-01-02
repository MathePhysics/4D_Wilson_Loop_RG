module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
public import CoreLean.WilsonLoop.Proof.NewInsertionDeviation
public import CoreLean.WilsonLoop.Proof.OneCarried

/-!
# Schwarz bounds of the insertions on two tori — [WL] `prop:torus-consistency`(iii)

The deviation bound of a new group (`prop:new-deviation`) and the Schwarz step for a carried group
(`prop:one-carried`), for the norm `N(y, y') = max(‖y‖, ‖y'‖) + ρ ‖y - y'‖` of a pair
(`pairNorm`, [WL] `eq:pair-norm`). Each is the estimate on one torus applied to the two functions
and to their difference, as in `lem:pair-norm`(iii). No constant is lost: the bound `S` of one
function becomes `S + ρ δ`, with `S` a bound of both functions and `δ` one of their difference.

## Main statements

* `InsertionGroup.pairNorm_le_mul_insertionDeviation`: `eq:new-per-insertion` for a pair.
* `PairOn.HolomorphicOn.pairNorm_sub_le_of_carried`: the change of a pair of functions between the
  real background and a carried pair.
* `PairOn.HolomorphicOn.pairNorm_le_of_carried`: the bound of the pair of values after the gauge
  reduction.

## Implementation notes

The insertions on the two tori are two functions on the same disc or on pairs on the same set of
sites. We assume that the embedding identifies their arguments (expected from the proof of [WL]
`prop:torus-consistency`(iii), where the localised field, transports and maps of arguments agree
on the corresponding blocks).

The tail bound `eq:new-tail` for pairs is not stated here. `StepGroup.tsum_newDeviationCoeff_le` and
`StepGroup.tsum_newDeviationCoeff_le_of_subset` allow any sizes `S_𝒢 ≤ 3 e^{ν σ(𝒢)} B_𝒢`, for any
products `B` with the cube estimate `StepGroup.SizeBound`, which
`StepGroup.exists_sizeBound_of_vertexTotals` gives for arbitrary activities. For the sizes `S + ρ δ`
the bound by `B` is assumed (expected from `cor:production-bound` for the pairs).

## References

[WL] `prop:new-deviation`, `eq:new-per-insertion`, `eq:new-tail`, `prop:one-carried`,
`lem:gauge-reduction`, `lem:pair-norm`(iii), `prop:torus-consistency`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The deviation bound of a new insertion on two tori** ([WL] `prop:torus-consistency`(iii), from
`eq:new-per-insertion` and `lem:pair-norm`(iii)). This is
`InsertionGroup.norm_le_mul_insertionDeviation` for two vectors `y`, `y'` of norm at most `S` with
`‖y - y'‖ ≤ δ`. When the local size `x` is less than `R`, we assume here two functions which vanish
at `0`, have at `1` the norms of `y`, `y'` and, for their difference, of `y - y'`, and are complex
differentiable with the same three bounds at the points `z` with `|z| x < R` (expected from
`lem:background-gauge`, `lem:new-insertions` and the proof of `prop:torus-consistency`(iii)).
Then `S + ρ δ` takes the place of `S` in the bound of the norm `N` of the pair.

For the coefficients of this bound `eq:new-tail` is the case `S + ρ δ` of
`StepGroup.tsum_newDeviationCoeff_le`, which allows any sizes `S_𝒢 ≤ 3 e^{ν σ(𝒢)} B_𝒢`; for
`S + ρ δ` this is assumed (expected from `cor:production-bound` for the pairs). -/
theorem InsertionGroup.pairNorm_le_mul_insertionDeviation {N n M s : ℕ} [NeZero n] {g : CubeGrid n}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)} {G : GaugeGroup N}
    (W : InsertionGroup g γ) (p : κ × ℕ) (U : GField G n)
    (Q : Finset (Site n)) (d : ℕ) (H R S δ : ℝ) (ρ : ℝ≥0) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (y y' : V) (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (hp : p ∈ W.traversals M) (hQ : Q ⊆ W.comparisonRegion M (boxConstant * M) p)
    (hd : d ≤ 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M)
    (hH : 0 ≤ H) (hR : 0 < R) (hy : ‖y‖ ≤ S) (hy' : ‖y'‖ ≤ S) (hδ : ‖y - y'‖ ≤ δ)
    (hf : H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) < R →
      ∃ f f' : ℂ → V, f 0 = 0 ∧ f' 0 = 0 ∧ ‖f 1‖ = ‖y‖ ∧ ‖f' 1‖ = ‖y'‖ ∧
        ‖f 1 - f' 1‖ = ‖y - y'‖ ∧
        ∀ z : ℂ, ‖z‖ * (H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q))) < R →
          DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ f' z ∧ ‖f z‖ ≤ S ∧ ‖f' z‖ ≤ S ∧
            ‖f z - f' z‖ ≤ δ) :
    pairNorm ℂ ρ (y, y') ≤ H * (4 * (boxConstant : ℝ) + 3) * M / R * (S + ρ * δ) *
      W.insertionDeviation M (boxConstant * M) p U := by
  have key (S : ℝ) (y : V) := W.norm_le_mul_insertionDeviation p U Q d H R S y hg hW hp hQ hd hH hR
  have h₁ := key S y hy fun h ↦ by
    obtain ⟨f, f', h0, -, h1, -, -, h⟩ := hf h
    exact ⟨f, h0, h1, fun z hz ↦ ⟨(h z hz).1, (h z hz).2.2.1⟩⟩
  have h₂ := key S y' hy' fun h ↦ by
    obtain ⟨f, f', -, h0, -, h1, -, h⟩ := hf h
    exact ⟨f', h0, h1, fun z hz ↦ ⟨(h z hz).2.1, (h z hz).2.2.2.1⟩⟩
  have h₃ := key δ (y - y') hδ fun h ↦ by
    obtain ⟨f, f', h0, h0', -, -, h1, h⟩ := hf h
    exact ⟨f - f', by simp [h0, h0'], h1, fun z hz ↦ ⟨(h z hz).1.sub (h z hz).2.1,
      (h z hz).2.2.2.2⟩⟩
  exact (pairNorm_le_add_mul ρ h₁ h₂ h₃).trans_eq (by ring)

section Carried

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {S : Scales} {j : ℕ} {X : Finset (Site S.size)} {V : GField G S.size} {p q : PairOn N X}
  {A : Form1 N S.size} {a β cF cG r s η : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f f' : PairOn N X → E} {M δ : ℝ}

/-- **The Schwarz step for a carried insertion on two tori** ([WL] `prop:one-carried` with
`lem:pair-norm`(iii)): between the real background `p` and the pair `q`, the pair `(f, f')` changes
by at most `2 η (M + ρ δ)` in the norm `N`, if both functions are at most `M` and their difference
is at most `δ` on the neighbourhood of the step. The tests on `η` are those of
`PairOn.HolomorphicOn.enorm_sub_le_of_carried`. -/
theorem PairOn.HolomorphicOn.pairNorm_sub_le_of_carried (ρ : ℝ≥0) (hG : G.LieInput)
    (hf : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f)
    (hf' : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f')
    (hb : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖f y‖ ≤ M ∧ ‖f' y‖ ≤ M ∧ ‖f y - f' y‖ ≤ δ)
    (ha : 0 < a) (hcG : 0 ≤ cG) (hcF : 0 ≤ cF)
    (hcurv : HasCarriedCurvature S j X V.toConfig a cF cG)
    (hp : p ∈ stepNbhd G S β cF j a V.toConfig X) (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hpJ : HasDivergenceSize G S V.toConfig X j β (s * a) p.J)
    (hq : CarriedStepBounds G S β cF j (r * a) (s * a) V.toConfig q A)
    (hr : r ≤ 1) (hη : 0 < η) (hrη : r ≤ η) (hsη : 3 * s ≤ η) (hdη : 4 * cG * s ≤ cF * η) :
    pairNorm ℂ ρ (f q - f p, f' q - f' p) ≤ 2 * η * (M + ρ * δ) := by
  have key {h : PairOn N X → E} {B : ℝ}
      (hh : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) h)
      (hB : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖h y‖ ≤ B) : ‖h q - h p‖ ≤ 2 * η * B :=
    hh.norm_sub_le_of_carried hG hB ha hcG hcF hcurv hp hpU hpJ hq hr hη hrη hsη hdη
  have h₃ := key (hf.sub hf') fun y hy ↦ (hb y hy).2.2
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm] at h₃
  exact (pairNorm_le_add_mul ρ (key hf fun y hy ↦ (hb y hy).1)
    (key hf' fun y hy ↦ (hb y hy).2.1) h₃).trans_eq (by ring)

/-- **A carried insertion on two tori after the gauge reduction**
([WL] `prop:torus-consistency`(iii), from `prop:one-carried` and `lem:pair-norm`(iii)). The pair
`q'` is the carried datum and `q` the reduced one; `FullDressedLoopForm.HasReducedPair` has the two
letters the other way round. We assume here that the two values at `q'` and their difference are at
most `c` times those at `q` (expected from `lem:gauge-reduction` and `eq:covariance-law`, with
`c = 2`, since the same complex gauge transformation acts on the two tori). Then the norm `N` of the
values at `q'` is at most `c` times the sum of the norm `N` of the values at the real background `p`
and the Schwarz term `2 η (M + ρ δ)`. -/
theorem PairOn.HolomorphicOn.pairNorm_le_of_carried {c : ℝ} (ρ : ℝ≥0) (hG : G.LieInput)
    (hf : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f)
    (hf' : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f')
    (hb : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖f y‖ ≤ M ∧ ‖f' y‖ ≤ M ∧ ‖f y - f' y‖ ≤ δ)
    (ha : 0 < a) (hcG : 0 ≤ cG) (hcF : 0 ≤ cF)
    (hcurv : HasCarriedCurvature S j X V.toConfig a cF cG)
    (hp : p ∈ stepNbhd G S β cF j a V.toConfig X) (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hpJ : HasDivergenceSize G S V.toConfig X j β (s * a) p.J)
    (hq : CarriedStepBounds G S β cF j (r * a) (s * a) V.toConfig q A)
    (hr : r ≤ 1) (hη : 0 < η) (hrη : r ≤ η) (hsη : 3 * s ≤ η) (hdη : 4 * cG * s ≤ cF * η)
    {q' : PairOn N X} (hc : 0 ≤ c) (hq₁ : ‖f q'‖ ≤ c * ‖f q‖) (hq₂ : ‖f' q'‖ ≤ c * ‖f' q‖)
    (hq₃ : ‖f q' - f' q'‖ ≤ c * ‖f q - f' q‖) :
    pairNorm ℂ ρ (f q', f' q') ≤ c * (pairNorm ℂ ρ (f p, f' p) + 2 * η * (M + ρ * δ)) := by
  have hN : pairNorm ℂ ρ (f q', f' q') ≤ c * pairNorm ℂ ρ (f q, f' q) := by
    refine (pairNorm_le_add_mul ρ
      (hq₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ ‖f' q‖) hc))
      (hq₂.trans (mul_le_mul_of_nonneg_left (le_max_right ‖f q‖ _) hc)) hq₃).trans_eq ?_
    rw [pairNorm_apply]
    ring
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h := map_add_le_add (pairNorm ℂ ρ) (f p, f' p) (f q - f p, f' q - f' p)
  rw [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (hf.pairNorm_sub_le_of_carried ρ hG hf' hb ha hcG hcF hcurv hp
    hpU hpJ hq hr hη hrη hsη hdη))

end Carried

end CoreLean.WilsonLoop
