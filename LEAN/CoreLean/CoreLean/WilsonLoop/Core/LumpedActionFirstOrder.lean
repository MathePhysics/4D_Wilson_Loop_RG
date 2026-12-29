module

public import CoreLean.WilsonLoop.Core.AwayFromOldStageAction
public import CoreLean.WilsonLoop.Core.LabelActionStationary
public import CoreLean.WilsonLoop.Core.LumpedActionPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LineDeriv.Bound

/-!
# The first order of the lumped action, at complex averages

Step B, (B1)(iii) and (iv) of the proof of `prop:wilson-local-complex` of the Core: the derivative
at vanishing fields of the action of `c^{(0)}_X` in the fields `(B', (g_jB_j)_j)`, at the averages
`e^{i𝔠}V` for every `𝔠` of the polydisc.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_of_forall`:
  the derivative in a direction `B'` is bounded by the response of the action to small multiples of
  `B'`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_of_base_mem`:
  a direction `B'` near `W_h^{∼2}` moves the action of the plaquettes outside `Y_h = W_h^{∼3}` by an
  exponentially small amount, (B1)(iii), with the count of the sites of a set which contains the
  base points of the plaquettes of the weight.  The case of all the sites of `X` is
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_oldNbhd_le`: the
  action of the plaquettes of `Y_h` responds to the directions `B_j` and to `B'` away from
  `W_h^{∼2}` only through the size of the plaquettes of the centre outside `W_h^{∼2}`, (B1)(iv).

## Implementation notes

The Core bounds the sums `∑_p ζ(p)|f'_p|`; here the derivative of the action with a weight `ζ` of
any sign is bounded by `sup |ζ|`, which contains this (take `ζ(p)` with the phase of `f'_p`, for the
real and the imaginary part), and is what Step B uses.  The bound of the response of a single
plaquette and the count of the plaquettes are in `Core/OldRegionStageAction.lean` and
`Core/AwayFromOldStageAction.lean`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(iii), (iv)), `lem:weighted-action`.
-/

@[expose] public section

open Filter Finset Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {hG : G.LieInput}

/-- The field `B'` depends linearly on its rows. -/
theorem BoxCoordinates.toField_smul (t : ℂ) (B : hX.BoxCoordinates hL hG) (i : ℕ) :
    (t • B).toField i = t • B.toField i := by
  unfold BoxCoordinates.toField
  split_ifs with hi
  · exact map_smul (extendLieC hG _) t _
  · rw [smul_zero]

/-- **The bonds of `𝐁_0` belong to the layers from `h` on** (Core, `def:box-fluctuation`(iii)): the
layers below `h` lie in `W_h`. -/
theorem oldOrder_le_of_mem_boxBonds {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi) : P.oldOrder n ≤ i := by
  obtain ⟨h₁, h₂, -⟩ := (hX.mem_boxBonds hL).1 hb
  have hN := hX.isActive.depth_lt
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN.le, stageΩ_depth hN.le] at h₁
  by_contra hlt
  rw [reducedΩ_of_le_oldOrder (by omega : i + 1 ≤ P.oldOrder n)] at h₁
  have key {x : Site C.size} (hx : x ∉ ℓ.Ω (i + 1)) (hx' : x ∈ ℓ.treatedBoxShell P X) : False := by
    obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx'
    exact hx₂ (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hX.treatedBox_subset_unionSites hx₁, fun h ↦ hx (ℓ.toDomainSeq.Ω_anti (by omega) h)⟩)))
  exact (Scales.mem_bondsMeeting.1 h₂).elim (key h₁.2.1) (key h₁.2.2)

end Label.IsSmallOld

/-- `C|t|b ≤ z` for small `t`, where `z > 0`. -/
private theorem eventually_mul_abs_mul_le (C b : ℝ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ t : ℝ in 𝓝 0, C * (|t| * b) ≤ z := by
  have : ContinuousAt (fun t : ℝ ↦ C * (|t| * b)) 0 := by fun_prop
  exact (this.eventually (gt_mem_nhds (by simpa using hz))).mono fun t ht ↦ ht.le

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The first order in `B'` from the action at two data of the last stage** (Core,
`prop:wilson-local-complex`, Step B, (B1)): there are `C₁ ≥ 0` and `ϱ`, depending on the numbers `K`
and `Kd` only, and for `M_c ≥ ϱ` and numbers of `prop:box-pair` there are `K_⋄ ≥ 1`, `c₀ > 0`, and
for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the
fields, with the following property.  Let `Z` be the real centre of the pair at vanishing fields
with the radius `ε` (`Label.IsSmallOld.IsPairCentre`), with `C₂₄M⁷ε ≤ c_⋄`, let `0 < r_⋄ ≤ ε` with
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ r_⋄`.  Let the actions with the weight `ζ` at two
data of the last stage near the centre, which differ by a move of at most `κ ≤ κ₀` and only at
bonds of `𝐁_0` with `B' ≠ 0`, differ by at most `Eκ`.  Then the derivative at `0` of the lumped
action with the weight `ζ`, at the averages `e^{i𝔠}V`, in the direction `(B', 0)` is at most
`C₁E‖B'‖_∞`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_of_forall
    [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 0 ≤ C₁ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd →
      ∀ {B' : hX.BoxCoordinates hL hG} {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {E κ₀ : ℝ}, 0 ≤ E →
      0 < κ₀ → (∀ {W₁ W₂ : ComplexData N C.toScales} {s κ : ℝ}, 0 ≤ s → 9 * s ≤ 2 * a →
        s ≤ 1 / 9 → κ ≤ κ₀ → hX.IsStageMovePair hL 𝔫 Z P.depth W₁ W₂ s κ →
        (∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)), W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 →
          b ∈ hX.boxBonds hL i hi ∧ B'.toField i b ≠ 0) →
        ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z P.depth W₂) -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
            (hX.pairMinimiser hL 𝔫 Z P.depth W₁)‖ ≤ E * κ) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ
          (𝔠, x)) 0 (B', 0)‖ ≤ C₁ * E * ‖B'‖ := by
  obtain ⟨C₁, ϱ, hC₁, hpair⟩ := hS.exists_isLumpedPair hK
  refine ⟨C₁, ϱ, by positivity, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc, c₁, hKc, hc₁, hpair⟩ := hpair hMc hϱ hc₁₄ hC₂₄ hbox
  refine ⟨Kc, c₁, hKc, hc₁, fun a ha hac ↦ ?_⟩
  obtain ⟨c, hc, hpair⟩ := hpair a ha hac
  refine ⟨min c (min (2 * a / 9) (1 / 9)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ hsm 𝔠 h𝔠 B' ζ E κ₀ hE hκ₀ hact
  simp only [le_min_iff] at hsm
  obtain ⟨hsm₁, hsm₂, hsm₃⟩ := hsm
  obtain ⟨hbd, -⟩ := hpair h𝔫 h𝔱 hZ hrd hrdε (hM₇.trans (min_le_left _ _)) rfl hsm₁ hrd le_rfl h𝔠
  refine norm_fderiv_apply_le_of_eventually_norm_sub_le_mul (g := fun _ ↦ C₁ * E * ‖B'‖)
    (by positivity) continuousAt_const ?_
  filter_upwards [eventually_mul_abs_mul_le C₁ ‖B'‖ hrd, eventually_mul_abs_mul_le C₁ ‖B'‖ hκ₀]
    with t ht₁ ht₂
  have hnorm : ‖(t : ℂ) • B'‖ = |t| * ‖B'‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨W₁, W₂, h, hdiff⟩ := hbd (B' := (t : ℂ) • B')
    (by rw [hnorm]; exact (le_mul_of_one_le_left (by positivity) hC₁).trans ht₁)
  rw [zero_add, show (t : ℂ) • ((B', 0) : hX.OrderCoordinates hL hG) = ((t : ℂ) • B', 0) by
    rw [Prod.smul_mk, smul_zero], h.apply_eq, h.apply_zero_eq]
  refine (hact (by have := hrd; positivity) (by linarith) hsm₃ (by rw [hnorm]; exact ht₂)
    h.isStageMovePair fun i hi b hne ↦ ?_).trans_eq ?_
  · obtain ⟨hb, hne⟩ := hdiff i hi b hne
    refine ⟨hb, fun h0 ↦ hne ?_⟩
    rw [Label.IsSmallOld.BoxCoordinates.toField_smul, Pi.smul_apply, h0, smul_zero]
  · rw [hnorm]
    ring

/-- **The first order in `B'` near the old region, on the other plaquettes** (Core,
`prop:wilson-local-complex`, Step B, (B1)(iii)): there are `C₁ ≥ 0`, `δ > 0` and `ϱ`, depending on
the numbers `K` and `Kd` only, and for `M_c ≥ ϱ` and numbers of `prop:box-pair` there are `K_⋄ ≥ 1`,
`c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the
label and the fields, with the following property. Let `Z` be the real centre of the pair at
vanishing fields with the radius `ε` (`Label.IsSmallOld.IsPairCentre`), with `C₂₄M⁷ε ≤ c_⋄`, let `0
< r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ r_⋄`. Let `B'` vanish at the bonds of
`𝐁_0` at a distance of more than `½σ` from `W_h^{∼2}`, `σ` the side of the cubes of `𝗋_{h+1}`, and
let `ζ` be a weight with `|ζ| ≤ w₀` which vanishes at the plaquettes of `Y_h = W_h^{∼3}`, and `T` a
set of sites which contains the base points of the plaquettes of `X` with `ζ ≠ 0`. Then the
derivative at `0` of the lumped action with the weight `ζ`, at the averages `e^{i𝔠}V`, in the
direction `(B', 0)` is at most `C₁ w₀ 𝒩ˢ(T) e^{-δ L M R_{h+1}} ‖B'‖_∞`.

The Core has the further factor `t_X + ρ_⋄`, which it does not use. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_of_base_mem
    [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd →
      ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) →
      ∀ {T : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 → p.1 ∈ T) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ
          (𝔠, x)) 0 (B', 0)‖ ≤
        C₁ * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B'‖ := by
  obtain ⟨C₁, ϱ₁, hC₁, H⟩ := hS.exists_norm_fderiv_lumpedAction_box_le_of_forall hK
  obtain ⟨C₂, δ, ϱ₂, c₂, hC₂, hδ, hc₂, hact⟩ := hS.exists_norm_action_away_sub_le hK
  refine ⟨C₁ * C₂, δ, max ϱ₁ ϱ₂, by positivity, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc, c₁, hKc, hc₁, H⟩ := H hMc hϱ₁ hc₁₄ hC₂₄ hbox
  refine ⟨Kc, min c₁ c₂, hKc, by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  obtain ⟨c, hc, H⟩ := H a ha hac₁
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ hsm 𝔠 h𝔠 B' hB' ζ w₀ hw₀ hζ
    hζY T hT
  have hNs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg T
  refine (H h𝔫 h𝔱 hZ hrd hrdε hM₇ hsm h𝔠 (B' := B') (ζ := ζ) (E := C₂ * w₀ *
    (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
      Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) (by positivity) hc₂
    fun hs hsa _ hκ h hdiff ↦ ?_).trans_eq (by ring)
  refine (hact hMc hϱ₂ h𝔫 h𝔱 (by positivity) hac₂ hZ.isRegularCentre le_rfl hs hsa h hκ
    (fun i hi b _ hne ↦ ?_) hw₀ hζ hζY hT).trans_eq (by ring)
  obtain ⟨hb, hne⟩ := hdiff i hi b hne
  exact hB' i hi b hb hne

/-- `C₂₄M⁷r_⋄ ≤ K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄` in the conditions on the radius `r_⋄`. -/
private theorem mul_le_of_pow_mul_one_add_mul_le {Kc x rd c : ℝ} (hKc : 1 ≤ Kc) (hx : 0 ≤ x)
    (hrd : 0 ≤ rd) {k : ℕ} (h : Kc ^ k * ((1 + x) * rd) ≤ c) : x * rd ≤ c := by
  refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc)).trans h)
  linarith

/-- **The first order in `B'` near the old region, on the other plaquettes** (Core,
`prop:wilson-local-complex`, Step B, (B1)(iii)), with the count of all the sites of `X` and `ε =
r_⋄`: the case `T = X` of
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_of_base_mem`. There are `C₁ ≥ 0`,
`δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ` and numbers of
`prop:box-pair` there are `K_⋄ ≥ 1`, `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ >
0`, chosen before the lattice, the label and the fields, with the following property. Let `Z` be the
real centre of the pair at vanishing fields (`Label.IsSmallOld.IsPairCentre`), with `K_⋄^{N+1}(1 +
C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ r_⋄`. Let `B'` vanish at the bonds of `𝐁_0` at a distance of more
than `½σ` from `W_h^{∼2}`, `σ` the side of the cubes of `𝗋_{h+1}`, and let `ζ` be a weight with `|ζ|
≤ w₀` which vanishes at the plaquettes of `Y_h = W_h^{∼3}`. Then the derivative at `0` of the lumped
action with the weight `ζ`, at the averages `e^{i𝔠}V`, in the direction `(B', 0)` is at most `C₁ w₀
𝒩ˢ_X e^{-δ L M R_{h+1}} ‖B'‖_∞`.

The Core has the further factor `t_X + ρ_⋄`, which it does not use. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ rd (2 * a) V F Z →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd →
      ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F ζ
          (𝔠, x)) 0 (B', 0)‖ ≤
        C₁ * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount ((C.pi n ℓ.ord_le).unionSites X) *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B'‖ := by
  obtain ⟨C₁, δ, ϱ, hC₁, hδ, H⟩ := hS.exists_norm_fderiv_lumpedAction_box_le_of_base_mem hK
  refine ⟨C₁, δ, ϱ, hC₁, hδ, fun hMc hϱ _ _ _ _ _ hc₁₄ hC₂₄ hbox ↦ ?_⟩
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := H hMc hϱ hc₁₄ hC₂₄ hbox
  refine ⟨Kc, c₀, hKc, hc₀, fun a ha hac ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha hac
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R rd V F Z hZ hsm 𝔠 h𝔠 B' hB' ζ w₀ hw₀ hζ hζY
  have hC₂₄₀ := zero_le_one.trans hC₂₄
  exact H h𝔫 h𝔱 hZ hZ.pos le_rfl
    (mul_le_of_pow_mul_one_add_mul_le hKc (by positivity) hZ.pos.le hsm) hsm h𝔠 hB' hw₀ hζ hζY
    fun p hp _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..)

/-- `∑_{h ≤ j < n} (a_h/a_j)⁴ ≤ 2`. -/
private theorem sum_spacing_div_pow_le (C : CubeSystem) (hL : 28 ≤ C.L) (h n : ℕ) :
    ∑ j ∈ Ico h n, (C.spacing h / C.spacing j) ^ 4 ≤ 2 := by
  have hL' : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
  rw [sum_Ico_eq_sum_range]
  refine (sum_le_sum fun j _ ↦ ?_).trans (sum_geometric_two_le (n - h))
  rw [C.spacing_div_spacing_eq_inv_pow (Nat.le_add_right h j), Nat.add_sub_cancel_left, ← inv_pow,
    ← pow_mul, mul_comm j 4, pow_mul, one_div]
  refine pow_le_pow_left₀ (by positivity) ((pow_le_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)).trans ?_) j
  exact inv_anti₀ (by norm_num) hL'

/-- **The first order on the plaquettes near the old region** (Core, `prop:wilson-local-complex`,
Step B, (B1)(iv)): there are `C₁ ≥ 0`, `δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only,
and for `M_c ≥ ϱ` and numbers of `prop:box-pair` there are `K_⋄ ≥ 1`, `c₀ > 0`, and for every
`a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let `Z` be the real centre of the pair at vanishing fields with the radius
`ε` (`Label.IsSmallOld.IsPairCentre`), with `C₂₄M⁷ε ≤ c_⋄`, let `0 < r_⋄ ≤ ε` with
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ ρ ≤ r_⋄`.
Let the plaquettes in `Y_h = W_h^{∼3}` with a corner outside `W_h^{∼2}` of the configurations
`c^{(m)}_X`, `m ≤ N`, of the centre be at most `α ≤ c₀` in the unit `a_h`.  Let `B'` vanish at the
bonds of `𝐁_0` within less than `½σ` of `W_h^{∼2}`, `σ` the side of the cubes of `𝗋_{h+1}`, let the
`g_jB_j` have values in `𝔤`, and let `ζ` be a weight with `|ζ| ≤ w₀` which vanishes at the
plaquettes outside `Y_h`.  Then the derivative at `0` of the lumped action with the weight `ζ`, at
the averages `e^{i𝔠}V`, in the direction `x = (B', (g_jB_j)_j)` is at most

`C₁ w₀ (L M R_{h+1})⁴ (α + C₂₄M⁷ρ a_h/a_n + e^{-δ L M R_{h+1}}) ‖x‖_∞`.

With `ϑ_c = C₂₄M⁷ρ_c` and `a_h/a_n = L^{-N}` this is the bound of the Core, where `α` is
`C(ϑL^{-2N} + ω)` (`HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_le`). -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_oldNbhd_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ c₀ →
      (∀ m ≤ P.depth, ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2) →
        (plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p : ℝ) ≤
          α * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2) →
      ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ (β : (j : Finset.Ico (P.oldOrder n) n) →
        (ℓ.stageCoordinateSets P.toOperationParams X j (Finset.mem_Ico.mp j.2).2).starBonds →
          LieSpace hG)
        {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) →
      ∀ {x : hX.OrderCoordinates hL hG}, x = (B', fun j b ↦ LieSpace.toLieC hG (β j b)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ
          (𝔠, x)) 0 x‖ ≤
        C₁ * w₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          (α + C₂₄ * (C.M : ℝ) ^ 7 * ρ * (C.spacing (P.oldOrder n) / C.spacing n) +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) * ‖x‖ := by
  obtain ⟨C₁, ϱ₁, hC₁, hpair⟩ := hS.exists_isLumpedPair hK
  obtain ⟨C₂, δ, ϱ₂, c₂, hC₂, hδ, hc₂, hact⟩ := hS.exists_norm_action_oldNbhd_sub_le hK
  refine ⟨3 * (C₂ * C₁ * C₁), δ, max ϱ₁ ϱ₂, by positivity, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc, c₁, hKc, hc₁, hpair⟩ := hpair hMc hϱ₁ hc₁₄ hC₂₄ hbox
  refine ⟨Kc, min c₁ c₂, hKc, by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  obtain ⟨c, hc, hpair⟩ := hpair a ha hac₁
  refine ⟨min c (min (2 * a / 9) (c₂ / C₁)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ hsm ρ hρ hρr 𝔠 h𝔠 α hα hαc hαp B' hB'
    β ζ w₀ hw₀ hζ hζY x hx
  simp only [le_min_iff] at hsm hαc
  obtain ⟨hsm₁, hsm₂, hsm₃⟩ := hsm
  have hsn := C.spacing_pos n
  have hsh := C.spacing_pos (P.oldOrder n)
  obtain ⟨hbd, hbd'⟩ := hpair h𝔫 h𝔱 hZ hrd hrdε (hM₇.trans (min_le_left _ _)) rfl hsm₁ hρ hρr h𝔠
  -- the number `β` of the rows
  have hxs : C₂₄ * (C.M : ℝ) ^ 7 * ρ ≤ c₂ / C₁ := by
    refine le_trans ?_ hsm₃
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc))
    have := mul_le_mul_of_nonneg_left hρr (by positivity : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7)
    linarith
  have hβn : C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) * C.spacing n ≤ c₂ := by
    rw [mul_assoc, div_mul_cancel₀ _ hsn.ne', mul_comm]
    exact (le_div_iff₀ (by linarith)).1 hxs
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = α + C₂₄ * (C.M : ℝ) ^ 7 * ρ *
    (C.spacing (P.oldOrder n) / C.spacing n) + Real.exp (-(δ * T)) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  rw [← hT, ← hE]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : hX.OrderCoordinates hL hG → ℂ, Φ = fun x ↦
    hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, x) := ⟨_, rfl⟩
  rw [← hΦ]
  -- one direction `y`, of the size `b`, whose data are those of the stage `m`, moved in the
  -- layers from `J` on
  have key {y : hX.OrderCoordinates hL hG} {b : ℝ} (hb : 0 ≤ b) {m J : ℕ} (hm : m ≤ P.depth)
      (hJ : P.oldOrder n ≤ J) (H : ∀ t : ℝ, |t| * b ≤ rd → ∃ W₁ W₂,
        hX.IsLumpedPair hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F 𝔠 ((t : ℂ) • y) m W₁ W₂
          (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd)) (C₁ * (|t| * b))
          (C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n)) ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
          W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 → J ≤ i ∧ ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
            C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
              2 * dinf w ((C.cells i hi).centre b.2)) :
      ‖fderiv ℂ Φ 0 y‖ ≤ C₂ * C₁ * C₁ * w₀ * T ^ 4 * E *
        ((C.spacing (P.oldOrder n) / C.spacing J) ^ 4 * b) := by
    have hsJ := C.spacing_pos J
    have h₀ : C₂ * w₀ * C₁ * b * T ^ 4 * (C.spacing (P.oldOrder n) / C.spacing J) ^ 4 *
        (α + C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) * C.spacing (P.oldOrder n) +
          C₁ * (|(0 : ℝ)| * b) + Real.exp (-(δ * T))) ≤ C₂ * C₁ * C₁ * w₀ * T ^ 4 * E *
        ((C.spacing (P.oldOrder n) / C.spacing J) ^ 4 * b) := by
      have : α + C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) * C.spacing (P.oldOrder n) +
          C₁ * (|(0 : ℝ)| * b) + Real.exp (-(δ * T)) ≤ C₁ * E := by
        have h₁ := le_mul_of_one_le_left hα hC₁
        have h₂ := le_mul_of_one_le_left (Real.exp_pos (-(δ * T))).le hC₁
        rw [abs_zero, zero_mul, mul_zero, add_zero, hE, mul_add, mul_add]
        have e : C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) * C.spacing (P.oldOrder n) =
          C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ * (C.spacing (P.oldOrder n) / C.spacing n)) := by ring
        rw [e]
        linarith
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    refine le_trans (norm_fderiv_apply_le_of_eventually_norm_sub_le_mul (g := fun t ↦
      C₂ * w₀ * C₁ * b * T ^ 4 * (C.spacing (P.oldOrder n) / C.spacing J) ^ 4 *
        (α + C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) * C.spacing (P.oldOrder n) +
          C₁ * (|t| * b) + Real.exp (-(δ * T)))) (by positivity) (by fun_prop) ?_) h₀
    filter_upwards [eventually_mul_abs_mul_le C₁ b hrd, eventually_mul_abs_mul_le C₁ b hc₂]
      with t ht₁ ht₂
    obtain ⟨W₁, W₂, h, hdiff⟩ := H t ((le_mul_of_one_le_left (by positivity) hC₁).trans ht₁)
    rw [zero_add, hΦ]
    dsimp only
    rw [h.apply_eq, h.apply_zero_eq]
    refine (hact hMc hϱ₂ h𝔫 h𝔱 (by positivity) hac₂ hZ.isRegularCentre hm (by positivity)
      (by linarith) h.isStageMovePair h.hasSpacedStageRows hβn ht₂ hJ hdiff hα hαc.2 (hαp m hm)
      hw₀ hζ hζY).trans_eq ?_
    rw [← hT]
    ring
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  -- the direction `B'`
  have hbox' : ‖fderiv ℂ Φ 0 (B', 0)‖ ≤ C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * ‖B'‖ := by
    refine (key (norm_nonneg B') le_rfl le_rfl fun t ht ↦ ?_).trans_eq
      (by rw [div_self hsh.ne', one_pow, one_mul])
    have hnorm : ‖(t : ℂ) • B'‖ = |t| * ‖B'‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨W₁, W₂, h, hdiff⟩ := hbd (B' := (t : ℂ) • B') (hnorm.trans_le ht)
    rw [hnorm] at h
    refine ⟨W₁, W₂, by rwa [Prod.smul_mk, smul_zero], fun i hi b _ hne ↦ ?_⟩
    obtain ⟨hb, hne⟩ := hdiff i hi b hne
    refine ⟨Label.IsSmallOld.oldOrder_le_of_mem_boxBonds hb, hB' i hi b hb fun h0 ↦ hne ?_⟩
    rw [Label.IsSmallOld.BoxCoordinates.toField_smul, Pi.smul_apply, h0, smul_zero]
  -- the direction of one field `B_j`
  obtain ⟨A, hA⟩ : ∃ A : ℓ.ComplexStageCoordinates P.toOperationParams X hG,
    A = fun j b ↦ LieSpace.toLieC hG (β j b) := ⟨_, rfl⟩
  have hstage (j : Ico (P.oldOrder n) n) : ‖fderiv ℂ Φ 0 (0, Pi.single j (A j))‖ ≤
      C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * ((C.spacing (P.oldOrder n) / C.spacing j) ^ 4 * ‖A‖) := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hj).1
    have hm := (mem_Ico.1 hj).2
    refine key (norm_nonneg A) (m := m) (by omega) (Nat.le_add_right _ m) fun t ht ↦ ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Ico (P.oldOrder n) n, j₀ = ⟨P.oldOrder n + m, hj⟩ := ⟨_, rfl⟩
    rw [← hj₀]
    have hAt : (t : ℂ) •
        (Pi.single j₀ (A j₀) : ℓ.ComplexStageCoordinates P.toOperationParams X hG) =
        (t : ℂ) • fun j b ↦ LieSpace.toLieC hG ((Pi.single j₀ (β j₀) : (j : Ico (P.oldOrder n) n) →
          (ℓ.stageCoordinateSets P.toOperationParams X j (mem_Ico.mp j.2).2).starBonds →
            LieSpace hG) j b) := by
      congr 1
      funext j b
      obtain rfl | hne := eq_or_ne j j₀
      · rw [Pi.single_eq_same, Pi.single_eq_same, hA]
      · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne, Pi.zero_apply, Pi.zero_apply, map_zero]
    have hAB := (congrArg Label.ComplexStageCoordinates.toForms hAt).trans
      (Label.ComplexStageCoordinates.toForms_smul_toLieC t _)
    have hnorm : ‖Label.ComplexStageCoordinates.toForms
        ((t : ℂ) • (Pi.single j₀ (A j₀) : ℓ.ComplexStageCoordinates P.toOperationParams X hG)) m
          hm‖ ≤ |t| * ‖A‖ := by
      refine (Label.ComplexStageCoordinates.norm_toForms_le _ m hm).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Pi.norm_single]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm A j₀) (abs_nonneg t)
    obtain ⟨W₁, W₂, h, hdiff⟩ := hbd' hm hAB (fun k hk hkm ↦ by
      funext b
      have : (⟨P.oldOrder n + k, mem_Ico.2 ⟨Nat.le_add_right _ _, hk⟩⟩ : Ico (P.oldOrder n) n) ≠
          j₀ := by
        rw [hj₀, Ne, Subtype.mk.injEq]
        omega
      rw [Pi.single_eq_of_ne this]
      exact smul_zero t) (by rw [← hAB]; exact hnorm.trans ht)
    rw [← hAB] at h
    refine ⟨W₁, W₂, ?_, fun i hi b hb hne ↦ (hdiff i hi b hb hne).imp_left
      fun e ↦ by rw [e, hj₀]⟩
    rw [Prod.smul_mk, smul_zero]
    exact h.mono (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hsum : fderiv ℂ Φ 0 x = fderiv ℂ Φ 0 (B', 0) +
      ∑ j, fderiv ℂ Φ 0 (0, Pi.single j (A j)) := by
    rw [← map_sum, ← map_add]
    congr 1
    rw [hx, ← hA]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, sum_const_zero, add_zero]
    · rw [Prod.snd_add, Prod.snd_sum, zero_add, univ_sum_single]
  have hxB : ‖B'‖ ≤ ‖x‖ := by rw [hx, ← hA]; exact norm_fst_le (B', A)
  have hxA : ‖A‖ ≤ ‖x‖ := by rw [hx, ← hA]; exact norm_snd_le (B', A)
  rw [hsum]
  calc _ ≤ ‖fderiv ℂ Φ 0 (B', 0)‖ + ∑ j, ‖fderiv ℂ Φ 0 (0, Pi.single j (A j))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * ‖B'‖ + ∑ j : Ico (P.oldOrder n) n,
        C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * ((C.spacing (P.oldOrder n) / C.spacing j) ^ 4 * ‖A‖) :=
      add_le_add hbox' (sum_le_sum fun j _ ↦ hstage j)
    _ = C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * (‖B'‖ +
        (∑ j ∈ Ico (P.oldOrder n) n, (C.spacing (P.oldOrder n) / C.spacing j) ^ 4) * ‖A‖) := by
      rw [← mul_sum, ← sum_mul, sum_coe_sort (Ico (P.oldOrder n) n)
        fun j ↦ (C.spacing (P.oldOrder n) / C.spacing j) ^ 4]
      ring
    _ ≤ C₂ * C₁ * C₁ * w₀ * T ^ 4 * E * (‖x‖ + 2 * ‖x‖) := by
      gcongr
      exact sum_spacing_div_pow_le C hL _ _
    _ = _ := by ring

end CoreLean.WilsonLoop
