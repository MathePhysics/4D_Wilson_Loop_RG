module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetween
public import CoreLean.WilsonLoop.Core.PlaquetteBound

/-!
# `lem:axial-smallness` in the operator norm: the bonds in one block, uniformly in `L`

Core `lem:axial-smallness` (`Continuum Limit Drafts/BALABAN_CORE.tex`), the case "Bonds in one
block" of its proof: let `𝔱 ∈ {ax, m}` and let `V₀`, `V` be gauge fields of `T^{(i)}` whose
plaquettes with corners in a block `B¹(ỹ)` of order one are at most `β` in the operator norm and
whose transports `V_𝔱(ỹ, z) = V₀_𝔱(ỹ, z)` to the points `z` of the block agree.  Then
`‖V(b) V₀(b)⁻¹ - 1‖ ≤ (48 π h² + 6 h) β ≤ 59 L² β`, `h = (L - 1)/2`, for the bonds `b` with both
ends in the block, once `L² β` is below a number which depends on `G` only.

The Core states the lemma with plaquettes `α₀ L⁻²` in the Hilbert–Schmidt norm `|·|`, and its
bound `C_ax α₀`, `C_ax = 59 √N`, carries the factor `√N` of `‖·‖ ≤ √N |·|` (`lem:norms`(i)).  The
argument itself is in the operator norm, which is how the Core uses it in
`lem:block-bond-comparison`.  Upstream's lattice estimates are in that form with smallness
constants uniform in the half-width `h` of the block
(`LatticeKappa.axial_one_block_lattice`, `RetainedCloseTransports.retained_close_transports`);
upstream's one-block lemma `RetainedAxialSmallness.retained_axial_smallness_one_block` reads them
with Hilbert–Schmidt hypotheses and a constant chosen for each `h`.  This file reads them in the
operator norm with one constant for all `h`, hence for all `L`, and derives the Core's
Hilbert–Schmidt form from it.

## Main statements

* `CoreLean.LatticePaths.PlaqBound.plaqBoundHS`: an operator-norm plaquette bound is a
  Hilbert–Schmidt one (`|X| ≤ ‖X‖`, `lem:norms`(i)).
* `CoreLean.RetainedGauge.TransportRule.orders`: the orderings of the coordinates of the family
  whose mean is the transport of a rule; `RetainedGauge.TransportRule.isMeanOf_blockTransport`:
  the transport is a mean of the values on the paths of the family.
* `CoreLean.RetainedCloseTransports.exists_meanDefined_of_plaqBound`: small plaquettes, in the
  operator norm and uniformly in `h`, make the mean transports of a block solve `eq:group-mean`.
* `CoreLean.RetainedAxialSmallness.exists_norm_mul_inv_sub_one_le_of_plaqBound`: the lattice form
  of the one-block case, uniform in `h`.
* `CoreLean.WilsonLoop.norm_plaq_sub_one_le_sqrt_mul_plaqDev`,
  `CoreLean.WilsonLoop.norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le`: a plaquette, and the
  plaquettes of a set, in the operator norm from the Hilbert–Schmidt norm, `‖X‖ ≤ √N |X|`.
* `CoreLean.WilsonLoop.plaqBound_toConfig_iff`: upstream's operator-norm plaquette bound on a set
  is the bound on its positive plaquettes;
  `CoreLean.WilsonLoop.Scales.plaqBound_regB_blockCentre_of_norm_le`: the plaquettes of a block
  of order one in upstream's operator-norm form.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le`:
  **`lem:axial-smallness` for the bonds in one block**, operator norm, uniform in `L`, for the
  Core's two rules.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_transport_eq`: the same with the Core's
  Hilbert–Schmidt hypotheses `α₀ L⁻²` and bound `59 √N α₀`.

## Implementation notes

* **Restated helpers.**  `TransportRule.orders` and `TransportRule.isMeanOf_blockTransport` are
  public forms of the private `familyOrders` and `family_mean` of upstream's
  `RetainedAxialSmallness`; making those public would rebuild about four thousand modules.
* **The mean transports.**  The existence of the means of a block (`MeanDefined`) is upstream's
  `retained_close_transports` for two equal fields, whose Hilbert–Schmidt hypothesis follows from
  the operator-norm one with no loss.

## References

* Core, `lem:axial-smallness` (the case "Bonds in one block" of its proof),
  `lem:block-bond-comparison`, `def:transports`, `def:block-paths`(i), `lem:group-mean`,
  `lem:norms`(i).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

/-! ### The plaquettes in the two norms -/

/-- **An operator-norm plaquette bound is a Hilbert–Schmidt one** (Core, `lem:norms`(i):
`|X| ≤ ‖X‖` for the normalised Hilbert–Schmidt norm `|X|² = tr(X*X)/N`). -/
theorem LatticePaths.PlaqBound.plaqBoundHS [NeZero N] {n : ℕ} [NeZero n] {U : Config N n}
    {R : Set (Site n)} {β : ℝ} (hβ : 0 ≤ β) (hU : PlaqBound U R β) : PlaqBoundHS U R β :=
  fun μ ν x hx ↦ (hs_le_opNorm (NeZero.pos N) _).trans (plaqBound_all hβ hU μ ν x hx)

/-! ### The families of the two rules -/

namespace RetainedGauge.TransportRule

/-- **The orderings of the family of a rule** (Core, `def:transports`, `def:block-paths`(i)): the
transport of the rule `.mean` is the mean of the values on the paths of all `24` orderings of the
coordinates (`RelativeAverage.isMeanOf_full_iff_G`); that of `.axial` is the value on the path of
the increasing order, the mean of the family all of whose paths are that path. -/
def orders : RetainedGauge.TransportRule → Fin P4.length → List (Fin 4)
  | .axial, _ => [0, 1, 2, 3]
  | .mean, i => fullOrd i

/-- The orderings of the family of a rule are orderings of the four coordinates. -/
theorem orders_perm (t : RetainedGauge.TransportRule) (i : Fin P4.length) :
    (t.orders i).Perm [0, 1, 2, 3] := by
  cases t
  · exact List.Perm.refl _
  · exact fullOrd_perm i

/-- The first ordering of the family of a rule is the increasing order. -/
@[simp]
theorem orders_i0 (t : RetainedGauge.TransportRule) : t.orders i0 = [0, 1, 2, 3] := by
  cases t <;> rfl

/-- **The transport of a rule is a mean of its family** (Core, `def:transports`): where the mean
transports of the block are defined (`RetainedCloseTransports.MeanDefined`), the transport
`RetainedGauge.blockTransport t` to `x` is a mean (`LatticeKappa.IsMeanOf`) of the values on the
staircase paths of the orderings `t.orders`, measured against the increasing order. -/
theorem isMeanOf_blockTransport (t : RetainedGauge.TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h)
    (hV : RetainedCloseTransports.MeanDefined V y h x) :
    IsMeanOf (fun i ↦ V.hol (stair y (offP h x) (t.orders i) 0)) i0
      (RetainedGauge.blockTransport t V y h x) := by
  cases t
  · rw [RetainedGauge.blockTransport_axial]
    exact ⟨0, by norm_num, by simp, by simp [orders, LogM_one]⟩
  · exact (isMeanOf_full_iff_G V y h x _).2 hV

end RetainedGauge.TransportRule

/-! ### The mean transports of a block -/

namespace RetainedCloseTransports

/-- **Small plaquettes define the mean transports of a block** (Core, `lem:group-mean`, as used in
`def:transports`): there is a number `c > 0`, depending on `G` only, such that the mean
transports from `y` to the points of the block of half-width `h ≥ 1` of a configuration whose
values on the bonds of the block lie in `G` solve `eq:group-mean` (`MeanDefined`) whenever its
plaquettes in the block are at most `β` in the operator norm with `(2h + 1)² β ≤ c`.  It is
upstream's `retained_close_transports` for two equal fields. -/
theorem exists_meanDefined_of_plaqBound [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (h : ℕ),
      (∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h → V.val b ∈ G.carrier) →
      ∀ β : ℝ, 1 ≤ h → 0 ≤ β → ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β ≤ c →
      PlaqBound V (block y h) β → ∀ x : Pts h, MeanDefined V y h x := by
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hG
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨ρ / (200 * Real.sqrt N), by positivity, fun V y h hV β hh hβ hβc hP x ↦ ?_⟩
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  refine ((hClose ρ hρ le_rfl) V V y h 0 hh (fun b hb hb' ↦ ⟨hV b hb hb', hV b hb hb'⟩)
    (fun μ ν z hz ↦ ((hP.plaqBoundHS hβ) μ ν z hz).trans ?_) (fun b _ _ ↦ by simp)
    (by positivity) x).1
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hβc
  nlinarith

end RetainedCloseTransports

/-! ### `lem:axial-smallness` in one block, on the lattice -/

namespace RetainedAxialSmallness

/-- **`lem:axial-smallness` for a bond in one block, operator norm, uniformly in the block**
(Core, the case "Bonds in one block" of the proof): there is a number `c > 0`, depending on `G`
only, with the following property.  Let `t` be a rule, `V₀`, `V` configurations with values in
`G`, and `h ≥ 1`.  If the plaquettes of `V₀` and `V` in the block of half-width `h` about `z` are at
most `β ≥ 0` in the operator norm, `(2h + 1)² β ≤ c`, and the transports of the rule from `z` to
the points of the block agree, then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 (2h + 1)² β` for every bond `b` with
both ends in the block.  Upstream's `retained_axial_smallness_one_block` is the
Hilbert–Schmidt form, with a constant for each `h`. -/
theorem exists_norm_mul_inv_sub_one_le_of_plaqBound [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : RetainedGauge.TransportRule) {n : ℕ} [NeZero n] (V₀ V : Config N n),
      IsGField G V₀ → IsGField G V → ∀ (z : Site n) (h : ℕ) (β : ℝ), 1 ≤ h → 0 ≤ β →
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β ≤ c →
      PlaqBound V₀ (RetainedCloseTransports.block z h) β →
      PlaqBound V (RetainedCloseTransports.block z h) β →
      (∀ x : Pts h, RetainedGauge.blockTransport t V z h x =
        RetainedGauge.blockTransport t V₀ z h x) →
      ∀ (m : Fin 4 → ℤ) (ν : Fin 4), AxialReference.InM h m →
        AxialReference.InM h (m + Pi.single ν 1) →
        ‖((V.val ⟨ofs z m, ν, true⟩ * (V₀.val ⟨ofs z m, ν, true⟩)⁻¹ : GLN) : Mat) - 1‖ ≤
          59 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β := by
  obtain ⟨r₁, hr₁, H₁⟩ := axial_one_block_lattice G hG
  obtain ⟨c₀, hc₀, hdef⟩ := RetainedCloseTransports.exists_meanDefined_of_plaqBound G hG
  refine ⟨min (min (r₁ / 2) (1 / 1536)) c₀, by positivity,
    fun t n _ V₀ V hV₀ hV z h β hh hβ hβc hP₀ hP hAx m ν hm hm' ↦ ?_⟩
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have h6 : 6 * (h : ℝ) ^ 2 * β ≤ 3 / 2 * (L ^ 2 * β) := by
    have : 4 * (h : ℝ) ^ 2 ≤ L ^ 2 := by
      simp only [L]
      push_cast
      nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    nlinarith
  have hβ₁ : 6 * (h : ℝ) ^ 2 * β ≤ r₁ := by
    have := hβc.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hβ512 : 512 * (Real.pi / 2 * (6 * (h : ℝ) ^ 2 * β)) ≤ 1 := by
    have := hβc.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four
      (show 0 ≤ 6 * (h : ℝ) ^ 2 * β by positivity)
    nlinarith
  have hβ₀ : L ^ 2 * β ≤ c₀ := hβc.trans (min_le_right _ _)
  obtain ⟨x, rfl⟩ := offP_surj h hm
  obtain ⟨x', hx'⟩ := offP_surj h hm'
  obtain ⟨Pre, Post, hSplit⟩ := AxialStraightLattice.exists_split ν
  have mean (W : Config N n) (hW : IsGField G W)
      (hWP : PlaqBound W (RetainedCloseTransports.block z h) β) (w : Pts h) :=
    t.isMeanOf_blockTransport W z h w
      (hdef W z h (fun b _ _ ↦ hW.val_mem b) β hh hβ hβ₀ hWP w)
  have hMV := mean V hV hP x
  have hMV' := mean V hV hP x'
  rw [hAx x] at hMV
  rw [hAx x', hx'] at hMV'
  have hMV₀' := mean V₀ hV₀ hP₀ x'
  rw [hx'] at hMV₀'
  refine (H₁ V V₀ hV hV₀ z (AxialReference.loB h) (fun _ ↦ (h : ℤ)) β hβ hP hP₀ _ Pre Post ν
    hSplit (AxialReference.inM_zero h) hm hm' (h : ℝ) (AxialReference.natAbs_le hm)
    (AxialReference.natAbs_le hm') hβ₁ hβ512 (by rw [P4_length]; norm_num) t.orders
    t.orders_perm i0 t.orders_i0 _ _ hMV (mean V₀ hV₀ hP₀ x) hMV' hMV₀').trans ?_
  exact AxialStraightLattice.bound_one hβ
    (AxialStraightLattice.sum_le_three hm (AxialStraightLattice.split_length hSplit).2)

end RetainedAxialSmallness

namespace WilsonLoop

open CubeGrid

/-! ### The plaquettes in the two norms -/

/-- **A plaquette in the two norms** (Core, `lem:norms`(i): `‖X‖ ≤ √N |X|` for the normalised
Hilbert–Schmidt norm `|·|`): the plaquette `p` of a gauge field `W` deviates from `1` by at most
`√N` times its deviation `plaqDev W p` in the Hilbert–Schmidt norm.  Its home is next to `plaqDev`
(`Proof/PlaquetteTest.lean`), which has about two thousand dependents. -/
theorem norm_plaq_sub_one_le_sqrt_mul_plaqDev {G : GaugeGroup N} {n : ℕ} [NeZero n]
    (W : GField G n) (p : Site n × Fin 4 × Fin 4) :
    ‖((plaq W.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ Real.sqrt N * plaqDev W p :=
  opNorm_le_sqrt_mul_hs _

/-- **Hilbert–Schmidt plaquette bounds on a set of sites in the operator norm** (Core,
`lem:norms`(i)): if the plaquettes `p_{μν}(z)` of a gauge field `W` with corners in a set `D` are
at most `a` in the Hilbert–Schmidt norm, the plaquettes of `plaquettesIn D` are at most `√N a` in
the operator norm (`norm_plaq_sub_one_le_sqrt_mul_plaqDev`). -/
theorem norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le {G : GaugeGroup N} {n : ℕ} [NeZero n]
    {W : GField G n} {D : Finset (Site n)} {a : ℝ}
    (hW : ∀ (z : Site n) (μ ν : Fin 4), plaqCorners z μ ν ⊆ D → (plaqDev W (z, μ, ν) : ℝ) ≤ a) :
    ∀ p ∈ plaquettesIn D, ‖((plaq W.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
      Real.sqrt N * a := fun p hp ↦
  (norm_plaq_sub_one_le_sqrt_mul_plaqDev W p).trans (mul_le_mul_of_nonneg_left
    (hW p.1 p.2.1 p.2.2 (mem_plaquettesIn.1 hp).2) (Real.sqrt_nonneg _))

/-! ### The plaquettes of a block of order one -/

/-- The two orientations of a plaquette deviate equally from `1` in the operator norm
(`plaq_swap`, the plaquettes of a gauge field being unitary). -/
theorem norm_plaq_swap_sub_one {G : GaugeGroup N} {n : ℕ} [NeZero n] (V : GField G n)
    (x : Site n) (μ ν : Fin 4) :
    ‖((plaq V.toConfig ν μ x : GLN) : Mat) - 1‖ = ‖((plaq V.toConfig μ ν x : GLN) : Mat) - 1‖ := by
  rw [plaq_swap]
  exact norm_inv_sub_one' (hol_isU V.isGaugeField_toConfig _)

/-- **An operator-norm plaquette bound on a set of sites** in upstream's form
(`LatticePaths.PlaqBound`) holds iff the positive plaquettes `p_{μν}(x)`, `μ < ν`, with corners in
the set are at most `β`: the plaquettes of the opposite orientation deviate equally from `1`
(`norm_plaq_swap_sub_one`).  It is the operator-norm form of `plaqBoundHS_toConfig_iff`, whose
home `Core/PlaquetteBound.lean` has about a thousand dependents. -/
theorem plaqBound_toConfig_iff {G : GaugeGroup N} {n : ℕ} [NeZero n] {V : GField G n}
    {D : Finset (Site n)} {β : ℝ} :
    PlaqBound V.toConfig (D : Set (Site n)) β ↔
      ∀ p ∈ plaquettesIn D, ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β := by
  refine ⟨fun hV p hp ↦ hV _ _ _ (mem_plaquettesIn.1 hp).1.ne
    (plaqIn_coe_iff.2 (mem_plaquettesIn.1 hp).2), fun hV μ ν x hμν hx ↦ ?_⟩
  rcases lt_or_gt_of_ne hμν with hlt | hlt
  · exact hV (x, μ, ν) (mem_plaquettesIn.2 ⟨hlt, plaqIn_coe_iff.1 hx⟩)
  · rw [← norm_plaq_swap_sub_one]
    exact hV (x, ν, μ) (mem_plaquettesIn.2 ⟨hlt, plaqIn_coe_iff.1 hx.swap⟩)

namespace Scales

/-- The scale `L² α L⁻²` of a plaquette bound `α L⁻²` (Core, `lem:axial-smallness`(i)), with a
factor `a`: `L² (a (α L⁻²)) = a α`. -/
theorem L_sq_mul_mul_mul_inv_L_sq (S : Scales) (a α : ℝ) :
    (S.L : ℝ) ^ 2 * (a * (α * ((S.L : ℝ) ^ 2)⁻¹)) = a * α := by
  have hL : (S.L : ℝ) ^ 2 ≠ 0 := by have := S.L_pos; positivity
  rw [mul_left_comm, mul_left_comm _ α, mul_inv_cancel₀ hL, mul_one]

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The plaquettes of a block of order one in upstream's form** (Core, `lem:axial-smallness`(i),
operator norm): if the plaquettes `p_{μν}(x)`, `μ < ν`, of a gauge field `V` of `T^{(n)}` with
corners in the block of order one of `z` are at most `β`, then so are the plaquettes of `V` with
corners in upstream's block `RegB y h` of the centre `y` of that block, `h = (L - 1)/2`
(`LatticePaths.PlaqBound`). -/
theorem plaqBound_regB_blockCentre_of_norm_le {G : GaugeGroup N} {V : GField G (S.cellNum n)}
    {β : ℝ} {z : Site (S.cellNum n)}
    (hP : ∀ p ∈ plaquettesIn
        (S.blockPts hn (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)),
      ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) :
    PlaqBound V.toConfig (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) β :=
  plaqBound_mono (S.regB_blockCentre_subset_blockPts hn z) (plaqBound_toConfig_iff.2 hP)

end Scales

/-! ### `lem:axial-smallness` in one block, for the transport rules -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:axial-smallness` at the bonds in one block, operator norm, uniformly in `L`** (Core,
the case "Bonds in one block" of the proof, for the rules `ax` and `m`): there is a number
`c > 0`, depending on `G` and `r_G` only, such that for each of the two rules `𝔱`
(`TransportRule.ofRetained`), all gauge fields `V₀`, `V` of `T^{(i)}`, `i + 1 ≤ k`, every `β ≥ 0`
with `L² β ≤ c` and every point `ỹ` of `T^{(i+1)}`: if the plaquettes of `V₀` and of `V` with
corners in the block `B¹(ỹ)` are at most `β` in the operator norm (hypothesis (i)) and the
transports `V_𝔱(ỹ, z) = V₀_𝔱(ỹ, z)` to the points `z` of the block agree (hypothesis (ii)), then
`‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 L² β` for every bond `b` of `T^{(i)}` with both ends in the block.

With `β = α₀ L⁻²` this is the Core's bound `C_ax α₀` without the factor `√N` of its
Hilbert–Schmidt hypothesis; `exists_norm_mul_inv_sub_one_le_of_transport_eq` is the
Hilbert–Schmidt form. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Scales) (t : RetainedGauge.TransportRule) (i : ℕ)
      (hi : i + 1 ≤ S.k) (V₀ V : GField G (S.cellNum i)) (β : ℝ), 0 ≤ β →
      (S.L : ℝ) ^ 2 * β ≤ c → ∀ y₁ : Site (S.cellNum (i + 1)),
      (∀ p ∈ plaquettesIn (S.blockPts hi y₁),
        ‖((plaq V₀.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      (∀ p ∈ plaquettesIn (S.blockPts hi y₁),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ∀ (ρ : Fin 4) (z : Site (S.cellNum i)),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) = y₁ →
        ‖(((V ρ z * (V₀ ρ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 59 * S.L ^ 2 * β := by
  obtain ⟨c₁, hc₁, H⟩ :=
    RetainedAxialSmallness.exists_norm_mul_inv_sub_one_le_of_plaqBound G G.isClosed_mats
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hϱ : 0 < GaugeGroup.meanRadiusOf r := GaugeGroup.meanRadiusOf_pos hr.pos
  refine ⟨min c₁ (GaugeGroup.meanRadiusOf r / (2 * Real.sqrt N)), lt_min hc₁ (by positivity), ?_⟩
  intro S t i hi V₀ V β hβ hβc y₁ hP₀ hP htr ρ z hz hz'
  have hL : ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℝ) = S.L :=
    congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  -- the plaquettes of upstream's block of the centre
  have hB : ∀ W : GField G (S.cellNum i),
      (∀ p ∈ plaquettesIn (S.blockPts hi y₁),
        ‖((plaq W.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      PlaqBound W.toConfig (RegB (S.blockCentre i hi z) ((S.L - 1) / 2)) β := fun W hW ↦
    S.plaqBound_regB_blockCentre_of_norm_le hi (by rw [hz]; exact hW)
  -- the radius of the mean
  have h6 : 6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 2 * (S.L : ℝ) ^ 2 := by
    rw [← hL]
    push_cast
    nlinarith [(Nat.cast_nonneg ((S.L - 1) / 2) : (0 : ℝ) ≤ _)]
  have hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * β) ≤
      GaugeGroup.meanRadiusOf r := by
    have h2 : (S.L : ℝ) ^ 2 * β * (2 * Real.sqrt N) ≤ GaugeGroup.meanRadiusOf r :=
      (le_div_iff₀ (by positivity)).1 (hβc.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right h6 hβ]
  -- the transports to the points of upstream's block
  have hAx : ∀ x : Pts ((S.L - 1) / 2),
      RetainedGauge.blockTransport t V.toConfig (S.blockCentre i hi z) ((S.L - 1) / 2) x =
        RetainedGauge.blockTransport t V₀.toConfig (S.blockCentre i hi z) ((S.L - 1) / 2) x :=
    TransportRule.blockTransport_centreChild_congr hr hG t hi
      (parent (S.cells i (by omega)) (S.cells (i + 1) hi) z) hβ
      ((hB V hP).plaqBoundHS hβ) ((hB V₀ hP₀).plaqBoundHS hβ) hρ
      fun w hw ↦ htr w (hw.trans hz)
  -- the offsets of the two ends of the bond
  have hm' := S.inM_axialOffset hi (z + unit _ ρ)
  rw [S.axialOffset_add_unit hi (hz'.trans hz.symm)] at hm'
  have key := H t V₀.toConfig V.toConfig V₀.isGField_toConfig V.isGField_toConfig
    (S.blockCentre i hi z) ((S.L - 1) / 2) β (by have := S.three_le_L; omega) hβ
    (by rw [hL]; exact hβc.trans (min_le_left _ _)) (hB V₀ hP₀) (hB V hP) hAx
    (S.axialOffset hi z) ρ (S.inM_axialOffset hi z) hm'
  rw [S.ofs_axialOffset, hL] at key
  exact key

/-- **`lem:axial-smallness` at the bonds in one block** (Core, the case "Bonds in one block" of the
proof, for the rules `ax` and `m`, with the Core's Hilbert–Schmidt hypotheses): there is a number
`c_ax > 0`, depending on `G` and `r_G` only, such that for each of the two rules `𝔱`
(`TransportRule.ofRetained`), all gauge fields `V₀`, `V` of `T^{(i)}`, `i + 1 ≤ k`, every
`0 ≤ α₀ ≤ c_ax` and every point `ỹ` of `T^{(i+1)}`: if the plaquettes of `V₀` and of `V` with
corners in the block `B¹(ỹ)` are at most `α₀ L⁻²` (hypothesis (i)) and the transports
`V_𝔱(ỹ, z) = V₀_𝔱(ỹ, z)` to the points `z` of the block agree (hypothesis (ii)), then
`‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 √N α₀` for every bond `b` of `T^{(i)}` with both ends in the block.

For such a bond the Core's proof uses the hypotheses (i) and (ii) on the one block only, and
neither (iii) (the averages at the bond `c̃`) nor the neighbouring block; the bound is the Core's
without `α₁`.  It is `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le` at
`β = √N α₀ L⁻²`, since `‖X‖ ≤ √N |X|` (`lem:norms`(i)), with `c_ax = c/√N`. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄
      (hi : i + 1 ≤ S.k) (V₀ V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c →
      ∀ y₁ : Site (S.cellNum (i + 1)),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.blockPts hi y₁ →
        (plaqDev V₀ (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.blockPts hi y₁ →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ∀ (ρ : Fin 4) (z : Site (S.cellNum i)),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) = y₁ →
        ‖(((V ρ z * (V₀ ρ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 59 * Real.sqrt N * α₀ := by
  obtain ⟨c, hc, H⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le hr hG
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨c / Real.sqrt N, by positivity,
    fun S t i hi V₀ V α₀ hα₀ hα y₁ hP₀ hP htr ρ z hz hz' ↦ ?_⟩
  have key := H S t i hi V₀ V _ (by positivity)
    (by rw [S.L_sq_mul_mul_mul_inv_L_sq]; exact (le_div_iff₀' hsN).1 hα) y₁
    (norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le hP₀)
    (norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le hP) htr ρ z hz hz'
  rwa [mul_assoc, S.L_sq_mul_mul_mul_inv_L_sq, ← mul_assoc] at key

end WilsonLoop

end CoreLean
