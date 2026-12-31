module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzDisc
public import CoreLean.WilsonLoop.Proof.GroupExtent

/-!
# The deviation bound of a new insertion — [WL] `prop:new-deviation`, `eq:local-field-size`

[WL] `prop:new-deviation` bounds an insertion `Y^d_𝒢` of a group made at the step `k + 1` by the
deviation of the background at the group (`eq:new-per-insertion`):
`‖Y^d_𝒢(U, J)‖ ≤ C_g / (c_an ᾱ) · S_𝒢 · Dev_𝔫(𝒢; U)`, `C_g = c_h B₃ (4 C_box + 3) M`
(`eq:cauchy-constants`).  The proof has a geometric part, which compares the local size
`x = c_h s B₃ E` of the field on the gauge box with the deviation (`eq:local-field-size`), and an
analytic part, the lemma of Schwarz at `z = 1` for the gauged insertion on the disc
`|z| x < c_an ᾱ`.  This file proves both parts and their composition, for an abstract holomorphic
function on that disc; the construction of the gauge (`lem:background-gauge`) and of the function
at the actual insertion are separate.

## Main statements

* `InsertionGroup.reachIndex_le_card_domain`: `t_𝔫(W) ≤ ℓ_W` for a connected domain (the proof of
  `prop:new-deviation`, "the region": `R_t ≤ 2 C_box M ℓ_W`).
* `InsertionGroup.two_mul_reach_add_le`: the bound `2 R_t + 1 + 2M` of the side of the gauge box
  is at most `(4 C_box + 3) M ℓ_W`.
* `InsertionGroup.mul_maxPlaqDev_le_mul_insertionDeviation`: **[WL] `eq:local-field-size`**,
  `x ≤ C_g Dev_𝔫(𝒢; U)`, for the plaquettes meeting any set of sites in the comparison region.
* `InsertionGroup.norm_le_mul_insertionDeviation`: **[WL] `eq:new-per-insertion`**, the bound of a
  vector which, when `x` is less than the radius `R`, is the value at `1` of a function vanishing
  at `0`, holomorphic and bounded by `S` on the disc `|z| x < R`.

## Implementation notes

* **Units.**  As in `Proof/ComparisonRegion.lean`, the group `W` lives on the grid of side `M s`
  (`s = L^{k+1}` fine bonds per bond of the scale), the box side `d` is measured in the units of
  the scale, and the fine plaquette deviation is converted by the factor `s²` (`ξ^{-2}`), so that
  `E = s² max_p |U(∂p) - 1|` over the plaquettes meeting the sites `Q` of the enlarged box `𝒬⁺`.
  The constant `H` stands for `c_h B₃`; the local size is `x = H d E`.
* **The box.**  The statement takes the sites `Q` of `𝒬⁺` with `Q` in the comparison region, and
  the side `d ≤ 2 R_t + 1 + 2M` of `𝒬`, as hypotheses: they are the geometric facts of the first
  paragraph of the proof of `prop:new-deviation`, which hold for the smallest box of `π_{k+1}`
  containing `B_∞(𝔫, R_t)` when the group embeds; their construction is separate.
* **The case `x = 0`.**  For a flat background on the box the disc is the whole plane, and the
  function is zero by Liouville's theorem
  (`Complex.norm_le_div_mul_mul_norm_of_forall_norm_mul_lt`).

## References

* [WL] `eq:insertion-deviation`, `eq:cauchy-constants`, `prop:new-deviation`,
  `eq:new-per-insertion`, `eq:local-field-size`, `lem:background-gauge`, `lem:group-covering`(iv).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace InsertionGroup

variable {N n M s : ℕ} [NeZero n] {g : CubeGrid n} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond n)} {W : InsertionGroup g γ} {p : κ × ℕ}

/-- **The reach of a connected group is at most the number of its cubes** ([WL]
`prop:new-deviation`, the proof: `R_t ≤ max(2 C_box M, M ℓ_W + 1 + C_box M) ≤ 2 C_box M ℓ_W`):
`t_𝔫(W) ≤ ℓ_W` at a traversal of the step in an interval, from
`t_𝔫(W) ≤ ℓ_W / C_box + 1` (`reachIndex_le_div_add_one`). -/
theorem reachIndex_le_card_domain (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (hp : p ∈ W.traversals M) : W.reachIndex M (boxConstant * M) p ≤ #W.domain := by
  have hl := W.domain_nonempty.card_pos
  refine (reachIndex_le_div_add_one hg hW hp).trans ?_
  unfold boxConstant
  omega

/-- **The side of the gauge box** ([WL] `prop:new-deviation`, the proof:
`s ≤ 2 R_t + 1 + 2M ≤ (4 C_box + 3) M ℓ_W`, where [WL]'s `s` is the side of the box `𝒬`, called
`d` below), with `R_t = C_box M (t + 1)` in the units of the scale. -/
theorem two_mul_reach_add_le (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (hp : p ∈ W.traversals M) :
    2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ≤
      (4 * boxConstant + 3) * M * #W.domain := by
  have ht := reachIndex_le_card_domain hg hW hp
  have hl := W.domain_nonempty.card_pos
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hg ▸ g.side_pos : 0 < M * s)
  have h1 : 1 + 2 * M ≤ 3 * M * #W.domain := by nlinarith
  calc 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M
      ≤ 2 * (boxConstant * M * (#W.domain + #W.domain)) + (1 + 2 * M) := by
        rw [add_assoc]; gcongr; omega
    _ ≤ 2 * (boxConstant * M * (#W.domain + #W.domain)) + 3 * M * #W.domain := by gcongr
    _ = (4 * boxConstant + 3) * M * #W.domain := by ring

variable {G : GaugeGroup N}

/-- **[WL] `eq:local-field-size`**: the local size `x = H d s² max_p |U(∂p) - 1|` of the field on a
box of side `d ≤ 2 R_t + 1 + 2M` (in the units of the scale), the maximum over the plaquettes
meeting a set `Q` of sites of the comparison region, is at most `H (4 C_box + 3) M Dev_𝔫(W; U)`;
with `H = c_h B₃` the right side is `C_g Dev_𝔫(W; U)` (`eq:cauchy-constants`). -/
theorem mul_maxPlaqDev_le_mul_insertionDeviation (hg : g.side = M * s)
    (hW : Cubes.IsTouchConn W.domain) (hp : p ∈ W.traversals M) (U : GField G n)
    {Q : Finset (Site n)} (hQ : Q ⊆ W.comparisonRegion M (boxConstant * M) p) {d : ℕ}
    (hd : d ≤ 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M)
    {H : ℝ} (hH : 0 ≤ H) :
    H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) ≤
      H * (4 * (boxConstant : ℝ) + 3) * M * W.insertionDeviation M (boxConstant * M) p U := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hg ▸ g.side_pos : 0 < M * s)
  have hs : g.side / M = s := by rw [hg, Nat.mul_div_cancel_left _ hM]
  have hd' : (d : ℝ) ≤ (4 * boxConstant + 3) * M * #W.domain := by
    exact_mod_cast hd.trans (two_mul_reach_add_le hg hW hp)
  have hE : maxPlaqDev U (plaquettesMeeting Q) ≤
      maxPlaqDev U (plaquettesMeeting (W.comparisonRegion M (boxConstant * M) p)) :=
    maxPlaqDev_mono U (plaquettesMeeting_mono hQ)
  rw [insertionDeviation, hs]
  calc H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q))
      ≤ H * ((4 * boxConstant + 3) * M * #W.domain) * ((s : ℝ) ^ 2 *
          maxPlaqDev U (plaquettesMeeting (W.comparisonRegion M (boxConstant * M) p))) := by
        gcongr
        exact mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _)
    _ = _ := by ring

/-- **The deviation bound of a new insertion** ([WL] `prop:new-deviation`,
`eq:new-per-insertion`), for an abstract holomorphic function on the disc of the proof.  Let `W`
be a group with a connected domain on the grid of side `M s`, `p` a traversal of its step in an
interval, `Q` a set of sites of the comparison region of `W` at `p` (the enlarged gauge box `𝒬⁺`),
`d ≤ 2 R_t + 1 + 2M` (the side of the box `𝒬`), `H ≥ 0` (for `c_h B₃`), `R > 0` (for
`c_an ᾱ_{k+1}`), and `x = H d s² max_p |U(∂p) - 1|` over the plaquettes meeting `Q`.  If the vector
`y` (for the insertion) has `‖y‖ ≤ S`, and for `x < R` there is a function `f` with `f 0 = 0` and
`‖f 1‖ = ‖y‖` (the gauged insertion, with the unitary covariance at `z = 1`) which is complex
differentiable and bounded by `S` at the points `z` with `|z| x < R`, then
`‖y‖ ≤ H (4 C_box + 3) M / R · S · Dev_𝔫(W; U)`, that is `C_g / (c_an ᾱ) · S · Dev`. -/
theorem norm_le_mul_insertionDeviation (W : InsertionGroup g γ) (p : κ × ℕ) (U : GField G n)
    (Q : Finset (Site n)) (d : ℕ) (H R S : ℝ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (y : V) (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (hp : p ∈ W.traversals M) (hQ : Q ⊆ W.comparisonRegion M (boxConstant * M) p)
    (hd : d ≤ 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M)
    (hH : 0 ≤ H) (hR : 0 < R) (hy : ‖y‖ ≤ S)
    (hf : H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) < R →
      ∃ f : ℂ → V, f 0 = 0 ∧ ‖f 1‖ = ‖y‖ ∧
        ∀ z : ℂ, ‖z‖ * (H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q))) < R →
          DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ S) :
    ‖y‖ ≤ H * (4 * (boxConstant : ℝ) + 3) * M / R * S *
      W.insertionDeviation M (boxConstant * M) p U := by
  have hx : 0 ≤ H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _))
  have hS : 0 ≤ S := (norm_nonneg _).trans hy
  refine (Complex.norm_le_div_mul_of_exists_eq_zero_of_norm_mul_lt hx hR hy hf).trans ?_
  calc H * d * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) / R * S
      ≤ H * (4 * (boxConstant : ℝ) + 3) * M * W.insertionDeviation M (boxConstant * M) p U / R *
          S := by
        gcongr ?_ / R * S
        exact mul_maxPlaqDev_le_mul_insertionDeviation hg hW hp U hQ hd hH
    _ = _ := by ring

end InsertionGroup

end CoreLean.WilsonLoop
