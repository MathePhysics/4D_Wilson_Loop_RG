module

public import CoreLean.WilsonLoop.Core.BoxPairBackgroundNear
public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear

/-!
# The configuration `U^r_0[𝐔]` of the box at a pair is near `U^r_0` — `prop:box-pair`(ii)

`U^r_0[𝐔]` is the minimiser in the axial gauge at the data `M^i(Q^{s*}_n V^r_Λ[𝐔])`
(`def:box-pair`(ii) of the Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).  By `prop:box-pair`(i)
these data are `e^{iB̂}` times the data of `U^r_0`, `B̂` of the size `M⁷ ε`, as a datum of a
straight extension on a bond of a layer is the value of the field at one bond of `T^{(n)}` or `1`.
So `U^r_0[𝐔] = (e^{ia₀𝓗}U^r_0)^g` with `𝓗` and `g - 1` small, and the averages of `U^r_0[𝐔]` on the
bonds in `Λ_X` are near those of `U^r_0`, which are near `1`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.BoxPairConfigProperty`: the conclusion of `prop:box-pair`(ii).
* `CoreLean.WilsonLoop.CubeTestParams.exists_boxPairConfig_eq_gauge_moveC`: `U^r_0[𝐔]` as a move of
  `U^r_0`, with bounds of the first order in the move of the data.

## Main statements

* `CoreLean.GaugeGroup.IsMoveOn.complexStraightData`: the straight extension data of a move.
* `CoreLean.WilsonLoop.CubeTestParams.isMoveOn_boxPairData`: the data of `U^r_0[𝐔]` are
  `e^{iB}` times those of `U^r_0`.
* `CoreLean.WilsonLoop.CubeTestParams.layerRows_boxPairData_mem_rowPolydiscC`: the rows of the data
  of `U^r_0[𝐔]`.
* `CoreLean.WilsonLoop.CubeTestParams.exists_boxPairConfigProperty`: `prop:box-pair`(ii) for a pair
  of regions of `prop:free-data`.

## References

* Core, `prop:box-pair`(ii), `def:box-pair`(ii), `lem:chain-transport`(iii), `eq:background-bounds`,
  `lem:gauged-bound`, `prop:relative-average-order`(vi).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete WalkLocal SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
/-- **The straight extension data of a move** (Core, `lem:chain-transport`(iii)): if
`W = e^{iB}V` on the bonds of `T^{(n)}` in a union `Z` of cells, with `B` in `𝔤^c` and `‖B‖ ≤ η`,
then `M^j(Q^{s*}_n W)`, `j ≤ n`, is on the bonds in `Z` the same kind of move of `M^j(Q^{s*}_n V)`:
at a bond of `T^{(j)}` its form is a value of `B` or `0`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.complexStraightData {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {Z : Finset (Site S.size)} {V W : Config N (S.cellNum n)} {η : ℝ}
    (hW : G.IsMoveOn (S.bondsWithin n hn Z) V η W) (hG : G.LieInput) (hη : 0 ≤ η)
    (hZ : (S.cells n hn).IsUnion Z) {j : ℕ} (hj : j ≤ n) :
    G.IsMoveOn (S.bondsWithin j (hj.trans hn) Z) (S.complexStraightData n hn V j) η
      (S.complexStraightData n hn W j) := by
  intro b hb
  rw [Scales.complexStraightData_apply hn hj, Scales.complexStraightData_apply hn hj]
  split_ifs with hc
  · exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hη, by simp⟩
  · exact hW (b.1, _) (Scales.mem_bondsWithin_of_cubeOf_ne hn hZ hj hb hc)

omit [CompactSpace G.carrier] in
/-- **Data which are a move on some of the bonds, and the base elsewhere** (Core,
`def:chain-pair`(ii)). -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.piecewise {S : Scales}
    {s : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))} {V₀ V : ComplexData N S} {η : ℝ}
    {i : ℕ} {hi : i ≤ S.k} {T : Finset (Fin 4 × Site (S.cellNum i))}
    (h : G.IsMoveOn (T ∩ s i hi) (V₀ i) η (V i)) (hG : G.LieInput) (hη : 0 ≤ η) :
    G.IsMoveOn T (V₀ i) η (ComplexData.piecewise s V V₀ i) := by
  intro b hb
  by_cases hbs : b ∈ s i hi
  · rw [ComplexData.piecewise_apply_of_mem hi hbs]
    exact h b (mem_inter.2 ⟨hb, hbs⟩)
  · rw [ComplexData.piecewise_apply_of_notMem hi hbs]
    exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hη, by simp⟩

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G}

/-- **The data of `U^r_0[𝐔]`** (Core, the proof of `prop:box-pair`(ii), by
`lem:chain-transport`(iii)): if the background `V^r_Λ[𝐔]` is `e^{iB_r}V^r_Λ` on the bonds in `Z`,
with `B_r` in `𝔤^c` and `‖B_r‖ ≤ η`, the data of `U^r_0[𝐔]` are on the bonds of the layers
`e^{iB}` times the data of `U^r_0`, `B` a value of `B_r` or `0`. -/
theorem isMoveOn_boxPairData (hZ : (C.cells n hn).IsUnion Z)
    {W : Config N (C.cellNum n)} {η : ℝ} (hη₀ : 0 ≤ η)
    (hW : G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig η
      (P.boxPairBackground 𝔱 n hn Z Λ s h z W)) (j : ℕ) (hj : j ≤ C.k) :
    G.IsMoveOn ((P.freeSeq n hn Z).layerBonds j hj)
      ((cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex j) η
      (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
        (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z W))
          (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex j) := by
  refine GaugeGroup.IsMoveOn.piecewise (hi := hj) (fun b hb ↦ ?_) P.hG hη₀
  obtain ⟨hb, hbZ⟩ := mem_inter.1 hb
  have hjn : j ≤ n := le_of_mem_layerBonds_freeSeq hb
  rw [toComplex_cubeData_apply P.hr C hn _ hjn]
  exact hW.complexStraightData P.hG hη₀ hZ hjn b hbZ

/-- **The rows of the data of `U^r_0[𝐔]`** (Core, the proof of `prop:box-pair`(ii), by
`lem:chain-transport`(iii)): if the background `V^r_Λ[𝐔]` is `e^{iB_r}V^r_Λ` on the bonds in `Z`,
with `B_r` in `𝔤^c` and `‖B_r‖ ≤ η < log 2`, the rows of the data of `U^r_0[𝐔]` against the data of
`U^r_0` are values of `B_r` or `0`. -/
theorem layerRows_boxPairData_mem_rowPolydiscC (hZ : (C.cells n hn).IsUnion Z)
    {W : Config N (C.cellNum n)} {η : ℝ} (hη₀ : 0 ≤ η) (hη₂ : η < Real.log 2)
    (hW : G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig η
      (P.boxPairBackground 𝔱 n hn Z Λ s h z W)) :
    layerRows ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
        (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z W))
          (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex).toLayer
            (P.freeSeq n hn Z))
      ((cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toLayer
        (P.freeSeq n hn Z)) ∈ rowPolydiscC G (LBond (P.freeSeq n hn Z).toSeqDom) η := by
  rw [← ComplexData.toLayer_toComplex]
  exact ComplexData.layerRows_toLayer_mem_rowPolydiscC hη₀ hη₂
    (isMoveOn_boxPairData hZ hη₀ hW)

variable [NeZero N]

variable (P 𝔱 n hn Z Λ s h z) in
/-- **The conclusion of `prop:box-pair`(ii)** (Core) at the configuration `W` (the Core's `M^n(𝐔)`),
with the bound `ϑ`: `U^r_0[𝐔] = (e^{ia₀𝓗}U^r_0)^g` with a form `𝓗` with values in `𝔤^c` and a gauge
transformation `g` with values in the complexified group, such that `a_n|𝓗|`, `a_n²|∇_{U^r_0}𝓗|` and
`‖g - 1‖` are at most `ϑ` in `Λ`, and the averages of `U^r_0[𝐔]` of the orders `i ≤ n` are within
`ϑ` of `1` on the bonds in `Λ`. -/
structure BoxPairConfigProperty (W : Config N (C.cellNum n)) (ϑ : ℝ) : Prop where
  /-- The form `𝓗` and the gauge transformation `g`. -/
  exists_form : ∃ (H : Form1 N C.size) (g : Site C.size → GLN), (∀ μ x, H μ x ∈ G.lieC) ∧
    (∀ x, g x ∈ G.complexified) ∧
    P.boxPairConfig 𝔱 n hn Z Λ s h z W =
      (moveC z.field.toConfig (((C.spacing 0 : ℝ) : ℂ) • H)).gauge g ∧
    (∀ μ, ∀ x ∈ Λ, C.spacing n * ‖H μ x‖ ≤ ϑ) ∧
    (∀ ν μ, ∀ x ∈ Λ, C.spacing n ^ 2 *
      ‖Dfw ((C.spacing 0 : ℝ) : ℂ) z.field.toConfig ν (H μ) x‖ ≤ ϑ) ∧
    ∀ x ∈ Λ, ‖(g x : Mat) - 1‖ ≤ ϑ
  /-- The averages of `U^r_0[𝐔]` in `Λ`. -/
  norm_complexAverage_sub_one_le : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
    ‖((C.complexAverage i hi (P.boxPairConfig 𝔱 n hn Z Λ s h z W) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ

/-- The conclusion of `prop:box-pair`(ii) with a larger bound. -/
theorem BoxPairConfigProperty.mono {W : Config N (C.cellNum n)} {ϑ ϑ' : ℝ}
    (H : P.BoxPairConfigProperty 𝔱 n hn Z Λ s h z W ϑ) (hϑ : ϑ ≤ ϑ') :
    P.BoxPairConfigProperty 𝔱 n hn Z Λ s h z W ϑ' where
  exists_form := by
    obtain ⟨A, g, hA, hg, he, h₁, h₂, h₃⟩ := H.exists_form
    exact ⟨A, g, hA, hg, he, fun μ x hx ↦ (h₁ μ x hx).trans hϑ,
      fun ν μ x hx ↦ (h₂ ν μ x hx).trans hϑ, fun x hx ↦ (h₃ x hx).trans hϑ⟩
  norm_complexAverage_sub_one_le i hi hin b hb :=
    (H.norm_complexAverage_sub_one_le i hi hin b hb).trans hϑ

/-- **The configuration `U^r_0[𝐔]` as a move of `U^r_0`** (Core, the proof of `prop:box-pair`(ii)):
there are numbers `c > 0` and `C' ≥ 1`, depending on `G` and `L` only, with the following property.
Let `z` be the centre of a box at a pair, and `U^r_0 ∈ 𝔘_Z(α)` with `α ≤ c`.  If
`V^r_Λ[𝐔] = e^{iB_r}V^r_Λ` on the bonds in `Z` with `B_r` in `𝔤^c`, `‖B_r‖ ≤ η < log 2`, `η` at most
the radius of the background field and `B₆ η ≤ t ≤ c`, then `U^r_0[𝐔] = (e^{ia₀𝓗}U^r_0)^g`, where
`a_n|𝓗|` and `a_n²|∇𝓗|` are at most `t` and `‖g - 1‖` is at most `C' t` in `Λ`, and the averages of
`U^r_0[𝐔]` and of `U^r_0` in `Λ` differ by at most `C' t`.  All the bounds are of the first order in
`B_r`. -/
theorem exists_boxPairConfig_eq_gauge_moveC (hG : G.LieInput) (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ (C : CubeSystem), C.L = L → ∀ (P : CubeTestParams C G)
      (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
      (h : LatticeSymm (C.cellNum n)) (z : BoxPairCentre C n G) (B₃ : ℝ),
      P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃ → (P.freeSeq n hn Z).HasCollar Z →
      ∀ α : ℝ, 0 ≤ α → α ≤ c →
      SupportField.restrict Z z.field ∈ regularFields (P.freeSeq n hn Z) Z P.hG α →
      ∀ (W : Config N (C.cellNum n)) (η t : ℝ), 0 ≤ η → η < Real.log 2 → η ≤ z.radius →
      G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig η
        (P.boxPairBackground 𝔱 n hn Z Λ s h z W) →
      0 ≤ z.bound → z.bound * η ≤ t → t ≤ c →
      (∃ (H : Form1 N C.size) (g : Site C.size → GLN), (∀ μ x, H μ x ∈ G.lieC) ∧
        (∀ x, g x ∈ G.complexified) ∧
        P.boxPairConfig 𝔱 n hn Z Λ s h z W =
          (moveC z.field.toConfig (((C.spacing 0 : ℝ) : ℂ) • H)).gauge g ∧
        (∀ μ, ∀ x ∈ Λ, C.spacing n * ‖H μ x‖ ≤ t) ∧
        (∀ ν μ, ∀ x ∈ Λ, C.spacing n ^ 2 *
          ‖Dfw ((C.spacing 0 : ℝ) : ℂ) z.field.toConfig ν (H μ) x‖ ≤ t) ∧
        ∀ x ∈ Λ, ‖(g x : Mat) - 1‖ ≤ C' * t) ∧
      ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
        ‖((C.complexAverage i hi (P.boxPairConfig 𝔱 n hn Z Λ s h z W) b.1 b.2 : GLN) : Mat) -
          (fieldAverage C.toScales P.hr i hi z.field b.1 b.2 : GLN)‖ ≤ C' * t := by
  obtain ⟨c, C', hc, hC', H⟩ := DomainSeq.exists_complexAxialMinimiser_near hG L
  refine ⟨c, C', hc, hC', ?_⟩
  intro C hL P 𝔱 n hn Z Λ s h z B₃ hz hcol α hα hαc hU W η t hη₀ hη₂ hηr hW hB₆ ht htc
  have hR := hz.isFreeDataRegion
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hΛΩ : Λ ⊆ (P.freeSeq n hn Z).Ω n := (subset_siteNbhd _ _).trans
    (hR.siteNbhd_subset_freeSeq_Ω P hz.twentyEight_le_L hz.eMc_le hz.M₁_le)
  have hrows := layerRows_boxPairData_mem_rowPolydiscC (𝔱 := 𝔱) (h := h) (z := z)
    (hR.isUnion.of_dvd (C.cells_side_dvd_r hn)) hη₀ hη₂ hW
  have hrows' : _ ∈ rowPolydiscC G (LBond (P.freeSeq n hn Z).toSeqDom) z.radius :=
    ⟨hrows.1, hrows.2.trans hηr⟩
  have hBt := (mul_le_mul_of_nonneg_left hrows.2 hB₆).trans ht
  obtain ⟨hg, hav⟩ := H hL hmT (P.freeSeq n hn Z) hz.toIsLandauSetting.uniqueness.two_mul_L_le Z
    hcol _ _ _ _ _ hz.isBase α hα hαc hU _ hrows' t hBt htc
  have hsp {x} (hx : x ∈ Λ) : C.spacing n ≤ vectorBlockSpacing (P.freeSeq n hn Z).toSeqDom
      (x.cast (P.freeSeq n hn Z).size_eq_N0) :=
    (P.freeSeq n hn Z).spacing_le_vectorBlockSpacing hn (by simpa using hΛΩ hx)
  refine ⟨⟨_, _, hz.isBase.complexAxialForm_mem_lieC hrows', fun x ↦ (hg x).1,
    DomainSeq.complexAxialMinimiser_eq_gauge,
    fun μ x hx ↦ hz.isBase.mul_norm_complexAxialForm_le hrows' hBt (hsp hx) μ,
    fun ν μ x hx ↦ hz.isBase.sq_mul_norm_Dfw_complexAxialForm_le hrows' hBt (C.spacing_pos n).le
      (hsp hx) ν μ, fun x _ ↦ (hg x).2⟩, fun i hi hin b hb ↦ ?_⟩
  have hc := hR.bondCells_subset hi hin hb
  have hfa := hz.complexAverage_field i hi hin b hb
  have h₁ := hav i hi b (hc.trans hR.subset)
    (hc.trans (hΛΩ.trans ((P.freeSeq n hn Z).Ω_anti hin))) (by
      rw [hfa]
      exact (CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))).le)
  rwa [hfa] at h₁

/-- **`prop:box-pair`(ii) for a pair of regions of `prop:free-data`** (Core): there are numbers
`c > 0` and `C' ≥ 1`, depending on `G` and `L` only, with the following property.  Let `z` be the
centre of a box at a pair, `U^r_0 ∈ 𝔘_Z(α)` with `α ≤ c`, and let the averages of `U^r_0` on the
bonds in `Λ` be within `δ` of `1`.  If `V^r_Λ[𝐔] = e^{iB_r}V^r_Λ` on the bonds in `Z` with `B_r` in
`𝔤^c`, `‖B_r‖ ≤ η < log 2`, `η` at most the radius of the background field and `B₆ η ≤ t ≤ c`, then
the conclusion of `prop:box-pair`(ii) holds with the bound `C' t + δ`. -/
theorem exists_boxPairConfigProperty (hG : G.LieInput) (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ (C : CubeSystem), C.L = L → ∀ (P : CubeTestParams C G)
      (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
      (h : LatticeSymm (C.cellNum n)) (z : BoxPairCentre C n G) (B₃ : ℝ),
      P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃ → (P.freeSeq n hn Z).HasCollar Z →
      ∀ α : ℝ, 0 ≤ α → α ≤ c →
      SupportField.restrict Z z.field ∈ regularFields (P.freeSeq n hn Z) Z P.hG α →
      ∀ δ : ℝ, 0 ≤ δ → (∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
        ‖((fieldAverage C.toScales P.hr i hi z.field b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) →
      ∀ (W : Config N (C.cellNum n)) (η t : ℝ), 0 ≤ η → η < Real.log 2 → η ≤ z.radius →
      G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig η
        (P.boxPairBackground 𝔱 n hn Z Λ s h z W) →
      0 ≤ z.bound → z.bound * η ≤ t → t ≤ c →
      P.BoxPairConfigProperty 𝔱 n hn Z Λ s h z W (C' * t + δ) := by
  obtain ⟨c, C', hc, hC', H⟩ := exists_boxPairConfig_eq_gauge_moveC hG L
  refine ⟨c, C', hc, hC', ?_⟩
  intro C hL P 𝔱 n hn Z Λ s h z B₃ hz hcol α hα hαc hU δ hδ₀ hδ W η t hη₀ hη₂ hηr hW hB₆ ht htc
  obtain ⟨⟨A, g, hA, hg, he, h₁, h₂, h₃⟩, hav⟩ :=
    H C hL P 𝔱 n hn Z Λ s h z B₃ hz hcol α hα hαc hU W η t hη₀ hη₂ hηr hW hB₆ ht htc
  have ht₀ : 0 ≤ t := (mul_nonneg hB₆ hη₀).trans ht
  have hle : t ≤ C' * t + δ := by nlinarith
  exact ⟨⟨A, g, hA, hg, he, fun μ x hx ↦ (h₁ μ x hx).trans hle,
    fun ν μ x hx ↦ (h₂ ν μ x hx).trans hle, fun x hx ↦ (h₃ x hx).trans (by linarith)⟩,
    fun i hi hin b hb ↦ (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hav i hi hin b hb) (hδ i hi hin b hb))⟩

end CubeTestParams

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput}

/-- A union `Z` of cubes of `π_n` contains the collar of its minimal sequence of the order `n`
(Core, `def:support`, `def:minimal-sequence`). -/
theorem MinimiserConstants.hasCollar_freeSeq (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} {hn : n ≤ C.k}
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).HasCollar Z := by
  subst hL
  have hfZ := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) rfl hMc
  exact ((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
    (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfZ) K.R₂_pos (pow_pos C.L_pos _) hMc hM₂ hZ).hasCollar
      ((by have := K.ten_le_pow_eM₁; omega : 2 ≤ C.L ^ K.eM₁).trans
        (Nat.le_mul_of_pos_left _ K.R₂_pos))

/-- **The data of `U^r_0[𝐔]` are a small move of regular data** (Core, the proof of
`prop:box-pair`(ii), up to the application of `thm:background-field`), for a component of a label:
for every `c > 0` there are `0 < c₁₀' ≤ c₁₀`, `c₁₄ > 0` and `D ≥ 1` such that in the setting of
`exists_boxPairConfig_near`, with `M⁷ ε ≤ c₁₄`, the collar of the minimal sequence of `X` lies in
`X`, `U^r_0` is regular with a constant `α ≤ c`, and `V^r_Λ[𝐔] = e^{iB_r}V^r_Λ` on the bonds in `X`,
where `B_r` has values in `𝔤^c` and is at most `η = D M⁷ ε`, which is less than `log 2`, at most the
radius of the background field, and has `B₆ η ≤ c`. -/
theorem MinimiserConstants.IsBoxGeneralConstants.exists_boxPairData
    (Kd : BackgroundFieldNumbers) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {c : ℝ} (hc₀ : 0 < c) :
    ∃ c₁₀' c₁₄ D : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ D ∧
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ → ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V → ∀ R : SignedPerm (Fin 4),
      ℓ.IsBoxPairCentreAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) K.B₃ →
      ∀ W : Config N (C.cellNum n), G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites X) ∧
      (∃ α : ℝ, 0 ≤ α ∧ α ≤ c ∧ SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V).field ∈
          regularFields (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
            ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG α) ∧
      D * ((C.M : ℝ) ^ 7 * ε) < Real.log 2 ∧
      D * ((C.M : ℝ) ^ 7 * ε) ≤ Kd.trivialRadius K.a₁v ∧ Kd.B₆ * (D * ((C.M : ℝ) ^ 7 * ε)) ≤ c ∧
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (LatticeSymm.ofSignedPerm R) V).toConfig (D * ((C.M : ℝ) ^ 7 * ε))
        (ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W) := by
  obtain ⟨c', D, hc', hcle, hD, H₁⟩ := hb.exists_isMoveOn_boxPairBackgroundAt hc
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K.one_le_B₃
  have hB₈ := hc.one_le
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos (zero_lt_one.trans_le Kd.one_le_Cd)
    (div_pos K.a₁v_pos (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]))
  have hS : 0 < 512 * D + Kd.B₆ * D + K.B₃ * B₈ := by positivity
  refine ⟨c', min 1 (min (Kd.trivialRadius K.a₁v) c) / (512 * D + Kd.B₆ * D + K.B₃ * B₈), D, hc',
    hcle, by positivity, hD, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 hsm V hV R hz W hW
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  -- every term is at most the smallest of the numbers
  set x := (C.M : ℝ) ^ 7 * ε with hx
  have hx₀ : 0 ≤ x := by positivity
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  rw [le_div_iff₀ hS, mul_add, mul_add] at hsm
  have t₁ : 0 ≤ D * x := by positivity
  have t₂ : 0 ≤ Kd.B₆ * D * x := by positivity
  have t₃ : 0 ≤ K.B₃ * B₈ * x := by positivity
  simp only [le_min_iff] at hsm
  obtain ⟨hs₁, hs₂, hs₃⟩ := hsm
  have hDx : D * (C.M : ℝ) ^ 7 * ε = D * x := mul_assoc _ _ _
  obtain ⟨-, hBr⟩ := H₁ C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 (by rw [hDx]; linarith)
    V hV R (Kd.trivialRadius K.a₁v) Kd.B₆ W hW
  have hprop := hb.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc := by
    rw [h𝔫.L_eq]
    exact le_trans (by nlinarith [K.L_pos, Nat.zero_le (K.R₂ * K.M₁)]) hMc
  have hreg := hprop.mem_regularFields R.perm fun μ ↦ decide (R.sign μ = 1)
  rw [← h𝔫.cubeTest_eq] at hreg
  refine ⟨?_, ⟨_, by positivity, ?_, hz.restrict_field ▸ hreg⟩, ?_, ?_, ?_, hDx ▸ hBr⟩
  · rw [h𝔫.cubeTest_eq]
    exact K.hasCollar_freeSeq hr hG h𝔫.L_eq _ hMc' hM₂ (hX.isFreeDataRegion.isUnion.of_dvd
      (C.pi_side_dvd_r ℓ.ord_le))
  · calc K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε = K.B₃ * B₈ * ((C.M : ℝ) ^ 6 * ε) := mul_assoc _ _ _
      _ ≤ K.B₃ * B₈ * x := by gcongr
      _ ≤ c := by linarith
  · linarith [Real.log_two_gt_d9]
  · linarith
  · linarith

/-- **`prop:box-pair`(ii)** (Core): let `K` be numbers of `thm:minimiser`, `Kd` numbers of
`thm:background-field`, `M_c ≥ L R₂ M₁`, `c₉`, `B₈` numbers of `prop:free-data`, and `c₁₀`, `C₁₄`
numbers of `prop:box-general`. There are `0 < c₁₀' ≤ c₁₀`, `c₁₄ > 0` and `C₂₄ ≥ 1` such that for a
small and old component `X` of a label, `ε > 0` with `eq:box-general-smallness` at `c₁₀'` and `C₂₄
M⁷ ε ≤ c₁₄`, a gauge field `V` whose plaquettes in `X` are at most `ε`, for which the box at a pair
has a centre, and a configuration `W` (the Core's `M^n(𝐔)`) which is `e^{iB'}V` on the bonds of
`T^{(n)}` in `X` with no end in `Λ_X`, with values of `B'` in `𝔤^c` and `‖B'‖_∞ ≤ ε`
(`GaugeGroup.IsMoveOn`), the conclusion of (ii) (`CubeTestParams.BoxPairConfigProperty`) holds with
the bound `C₂₄ M⁷ ε`.

* The bound of the averages of `U^r_0` in `Λ_X` is `prop:box-general`(iii), the hypothesis `hl`
  (`MinimiserConstants.IsBoxLandauConstants`).
* The hypothesis that the box has a centre is supplied by
  `HasSupportMovedMinimiser.exists_isBoxPairCentreAt`.  That theorem is for
  numbers at which `lem:support-moved-minimiser` holds (`HasSupportMovedMinimiser`), which enters
  here only through the centre.
* The Core asks `eq:box-general-smallness` with `c₁₀`; the smaller `c₁₀' = min(c₁₀, c₉/(10 B₈))` is
  needed since the smallness conditions of `prop:free-data` are used at `2ε`, the radius of the
  polydisc of the rows `B(B')`, and `c₁₄` bounds `M⁷ ε` only.  It depends on `L` and `G` only. -/
theorem MinimiserConstants.IsBoxLandauConstants.exists_boxPairConfig_near
    {Kd : BackgroundFieldNumbers} {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hl : K.IsBoxLandauConstants hr hG Kd eMc c₉ c₁₀ C₁₄)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V → ∀ R : SignedPerm (Fin 4),
      ℓ.IsBoxPairCentreAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) K.B₃ →
      ∀ W : Config N (C.cellNum n), G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
      𝔫.cubeTest.BoxPairConfigProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W
            (C₂₄ * (C.M : ℝ) ^ 7 * ε) := by
  obtain ⟨c', C', hc', hC', H₂⟩ := CubeTestParams.exists_boxPairConfigProperty hG L
  obtain ⟨c, c₁₄, D, hc₀, hcle, hc₁₄, hD, H₁⟩ := hb.exists_boxPairData Kd hMc hc hc'
  have hB₆ := Kd.B₆_nonneg
  set C₀ := max C₁₄ 0 with hC₀
  have hC₀' : 0 ≤ C₀ := le_max_right _ _
  have h₁ : 0 ≤ C' * (Kd.B₆ * D) := by positivity
  refine ⟨c, c₁₄, 1 + C' * (Kd.B₆ * D) + C₀, hc₀, hcle, hc₁₄, by linarith, ?_⟩
  intro C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 hsm V hV R hz W hW
  set x := (C.M : ℝ) ^ 7 * ε with hx
  have hx₀ : 0 ≤ x := by positivity
  have hC₂₄ : (1 + C' * (Kd.B₆ * D) + C₀) * (C.M : ℝ) ^ 7 * ε =
      x + C' * (Kd.B₆ * D) * x + C₀ * x := by rw [mul_assoc, ← hx]; ring
  have t₂ := mul_nonneg h₁ hx₀
  have t₃ := mul_nonneg hC₀' hx₀
  rw [hC₂₄] at hsm ⊢
  obtain ⟨hcol, ⟨α, hα, hαc, hreg⟩, hη₂, hηr, hηc, hBr⟩ :=
    H₁ C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 (by linarith) V hV R hz W hW
  have hland := hl C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ t n ℓ P.toOperationParams X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV R.perm
      (fun μ ↦ decide (R.sign μ = 1))
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V).field (by
        rw [← h𝔫.cubeTest_eq, ← ht]
        exact hz.restrict_field)
  rw [← h𝔫.cubeTest_eq] at hland
  refine (H₂ C h𝔫.L_eq 𝔫.cubeTest 𝔫.𝔱 n ℓ.ord_le _ _ _ _ _ _ hz hcol α hα hαc hreg (C₀ * x) t₃
    (fun i hi hin b hb ↦ ?_) W (D * x) (Kd.B₆ * (D * x)) (by positivity) hη₂ hηr hBr hB₆ le_rfl
      hηc).mono (by linarith)
  refine (hland.norm_fieldAverage_sub_one_le i hi hin b hb).trans ?_
  have : C₁₄ * x ≤ C₀ * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx₀
  rw [mul_assoc, ← hx]
  linarith

end CoreLean.WilsonLoop
