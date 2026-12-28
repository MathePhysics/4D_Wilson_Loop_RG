module

public import CoreLean.BlockExtensionFinal
public import CoreLean.BlockWalksLong
public import CoreLean.GridU17
public import CoreLean.WalkProductII
public import CoreLean.WilsonLoop.Core.BlockSeminorm
public import CoreLean.WilsonLoop.Core.WalkParameterBound
public import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# The operator with parameters of a family of walk terms — `lem:walk-expansion-parameters`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), §12.1, `lem:walk-expansion-parameters`: let a
family of walk terms `(K_ι)` on local domains `𝔔` with the constants `(B, p, δ)` be given
(`def:walk-expansion`), `κ₁ ≥ 0`, `δM ≥ 2¹⁴κ₁`, and `|s(Δ)| ≤ e^{κ₁}`.  Then
(i) at every pair on the bonds of a set `Y` at which `K(s) = Σ_ι s_ιK_ι` is defined, its series
converges absolutely in the block norms, uniformly in `s`, and `K(s)` has the block bound
`(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y`;
(ii) if `s` vanishes outside `σ ⊆ σ₀`, every term with `s_ι ≠ 0` has `X(ω(ι)) ⊆ Y(σ)`, `K(s)` is
defined at every admissible pair on the bonds of `Y(σ)`, its outputs vanish outside `Y(σ)` and it
reads its input on `Y(σ)` only.

Upstream states the lemma as the Prop `WalkFamilies.WalkExpansionParametersStatement` and does not
prove it.  This file proves (i) and the parts of (ii) listed above for the operators with
parameters `WalkTermFamily.opParam` of our families, which are upstream's `WalkFamilies.opParam`
(`WalkTermFamily.opParam_def`); (iii) is `WalkTermFamily.IsExpansion.opParamWith_one` and
`WalkTermFamily.paramDefined_univ`.

## Main definitions

* `WalkFamilies.ParamSetting S R_W m n`: the setting of `def:parameter-operators`(i) for the walk
  sequence `S`, the radii `≤ R_W`, the block size `M = L^m` and the layer `n`.
* `WalkFamilies.ParamDefinedWith 𝔔 ω par Y Φ`: `K(s)` is defined at `Φ` on the bonds of `Y`, for any
  parameters `s_ω = par ω` of the walks; upstream's `ParamDefined` is the case of `walkParam`.

## Main statements

* `WalkFamilies.IsWalkFamily.tsum_bound_le`: `Σ_ι b_ι ≤ N_𝒟B` over the indices whose first
  enlarged cube contains a given site (the count before `lem:walk-expansion-product` and (W3)).
* `WalkTermFamily.IsFamily.blk_smul_term_le_of_weight`,
  `WalkTermFamily.IsFamily.blk_opParamWith_le_of_weight`: the bounds of a term of `K(s)` and of
  `K(s)` for any parameters `s_ω` with a weight bound `|s_ω|e^{-δd_ω(y, y')} ≤ w(y')`.
* `WalkTermFamily.IsFamily.blk_walkParam_smul_term_le`: the bound of a term of `K(s)`, from
  `WalkTermFamily.IsFamily.blk_smul_term_le_of_weight` and
  `WalkFamilies.norm_walkParam_mul_exp_le` (`eq:parameter-walks`, through
  `WalkFamilies.RWalk.mul_exp_neg_dist_le_of_le`);
  `WalkTermFamily.IsFamily.exists_majorant_opParam`: one summable majorant for all `s`.
* `WalkTermFamily.IsFamily.summable_opParam`, `WalkTermFamily.IsFamily.hasBlockBound_opParam`:
  `lem:walk-expansion-parameters`(i).  The series of `K(s)f` converges for every `s` at which
  `K(s)` is defined, the bound `|s(Δ)| ≤ e^{κ₁}` setting only the constant of the block bound
  (`WalkFamilies.norm_walkParam_mul_exp_le_prod_max`).
* `WalkTermFamily.paramDefined_YSigma`, `WalkTermFamily.IsFamily.blk_opParam_eq_zero`,
  `WalkTermFamily.IsFamily.opParam_rest`: `lem:walk-expansion-parameters`(ii) (the support, the
  domain of definition, the outputs and the inputs).

## Implementation notes

* **Hypotheses beyond upstream's statement.**  Upstream's `WalkExpansionParametersStatement` takes
  block norms with `ObjKind.IsBlockNorm` (nonnegative, homogeneous, dominating the norm), output
  spaces which need not be complete, and no separation of the old sequence.  Its own module
  docstring lists the block norms as subadditive, continuous and compatible with the restrictions,
  and the Core's block norms are maxima of norms on finite-dimensional spaces.  Without the
  triangle inequality and the continuity the block norm of a series is not controlled by those of
  its terms, without completeness the series need not converge, and without the separation
  `27M/M_w ≥ R_1` of `def:parameter-operators`(i) a site may lie in the enlarged cubes of
  unboundedly many scales, so that `N_𝒟` is not a bound of their number.  The statements here
  take `ObjKind.IsContinuousBlockSeminorm` on the outputs, `ObjKind.RestCompat` on the inputs
  (`Core/BlockSeminorm.lean`), `[CompleteSpace E₂]` and `ParamSetting`.
* The holomorphy and the covariance of (ii) are in `Core/WalkParametersHolomorphy.lean`.

## References

* Core, `def:parameter-operators`, `def:walk-expansion`, `lem:parameter-walks`,
  `lem:walk-expansion-parameters`, the count before `lem:walk-expansion-product`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The enlarged cubes `□̃^{r+4}` of the cubes of a walk lie in `X(ω)`.** -/
theorem RWalk.enl_subset_X (ω : RWalk hD RW) {c : Cube S hM hR × ℕ} (hc : c ∈ ω.cubes) :
    enl c.1 (c.2 + 4) ⊆ ω.X := fun x hx ↦
  Set.mem_iUnion₂.2 ⟨c, hc, enl_mono c.1 (by omega) hx⟩

/-! ### The setting -/

/-- **The setting of `def:parameter-operators`(i)** for the walk sequence `S` (block size
`M_w = L^{m_M}`) with the radii `r ≤ R_W`, the block size `M = L^m` and the layer `n`: `L ≥ 28`,
`M ≥ (20 + 2R_W)LM_w`, the separation `R ≥ 27(20 + 2R_W)L` of the old sequence in the units of
`M_w` (the Core's separation `27M/M_w`), and no domain `Ω_{n+1}` (the layers of the old sequence
have indices at most `n`). -/
structure ParamSetting (S : SeqDom) (RW m n : ℕ) : Prop where
  L_ge : 28 ≤ S.L
  blockSize : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m
  sep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R
  top : S.Ω (n + 1) = ∅

/-- **`K(s)` is defined at a quadruple on the bonds of `Y`, for any parameters `s_ω` of the
walks** (Core, `def:walk-expansion`): the quadruple is admissible on `Y`, and `X(ω(ι)) ⊆ Y` for
every index `ι` with `s_{ω(ι)} ≠ 0`.  Upstream's `ParamDefined` is the case of its parameters
`walkParam` (`paramDefined_iff`); the activities use the parameters of the cubes of `π_{n+1}`
meeting `X⁺(ω)` (the remark after `lem:walk-expansion-parameters`). -/
def ParamDefinedWith {I : Type*} (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (ω : I → RWalk hD RW) (par : RWalk hD RW → ℂ) (Y : Set (Site (SequenceAverages.N0 S)))
    (Φ : Quad S N) : Prop :=
  Admissible hD RW 𝔔 Y Φ ∧ ∀ ι, par (ω ι) ≠ 0 → (ω ι).X ⊆ Y

theorem paramDefined_iff {I : Type*} {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {ω : I → RWalk hD RW}
    {s : Tor (ellT S.L S.mT) → ℂ} {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} :
    ParamDefined m n Yc 𝔔 ω s Y Φ ↔ ParamDefinedWith 𝔔 ω (walkParam m n Yc s) Y Φ :=
  Iff.rfl

/-- **A bound by the decay along a walk gives a bound by the decay of the distance** (Core, the
proof of `lem:walk-expansion-parameters`(i)): if `a ≤ C e^{δd_ω(y, y')/2}` with `C, δ ≥ 0`, then
`a e^{-δd_ω(y, y')} ≤ C e^{-δd(y, y')/2}`, as `d ≤ d_ω`.  With `eq:parameter-walks` for `a = |s_ω|`
and `C = e^{16κ₁}`, this is the factor of a term of `K(s)` (`norm_walkParam_mul_exp_le`). -/
theorem RWalk.mul_exp_neg_dist_le_of_le (ω : RWalk hD RW) {y y' : Site (SequenceAverages.N0 S)}
    {a C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (h : a ≤ C * Real.exp (δ / 2 * ω.dist y y')) :
    a * Real.exp (-(δ * ω.dist y y')) ≤ C * Real.exp (-(δ / 2 * S.dF y y')) :=
  calc a * Real.exp (-(δ * ω.dist y y'))
      ≤ C * Real.exp (δ / 2 * ω.dist y y') * Real.exp (-(δ * ω.dist y y')) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = C * Real.exp (-(δ / 2 * ω.dist y y')) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * Real.exp (-(δ / 2 * S.dF y y')) := by
        gcongr; exact dF_le_dist ω y y'

/-- **The parameter of a walk against the decay along the walk** (Core, `eq:parameter-walks`, as
the proof of `lem:walk-expansion-parameters`(i) uses it): with `|s(Δ)| ≤ e^{κ₁}` and
`δM ≥ 2¹⁴κ₁`, `|s_ω|e^{-δd_ω(y, y')} ≤ e^{16κ₁}e^{-δd(y, y')/2}`. -/
theorem norm_walkParam_mul_exp_le {m n : ℕ} (hP : ParamSetting S RW m n)
    {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) (ω : RWalk hD RW)
    (y y' : Site (SequenceAverages.N0 S)) :
    ‖walkParam m n Yc s ω‖ * Real.exp (-(δ * ω.dist y y')) ≤
      Real.exp (16 * κ) * Real.exp (-(δ / 2 * S.dF y y')) :=
  ω.mul_exp_neg_dist_le_of_le (Real.exp_pos _).le hδ.le
    (norm_walkParam_le hP.L_ge hP.blockSize hP.top hκ hδ hδM hs ω y y')

/-- **The parameter of a walk against the decay along the walk, for every `s`**: with `δ ≥ 0`,
`|s_ω|e^{-δd_ω(y, y')} ≤ Π_{Δ ∈ σ₀} max(1, |s(Δ)|)`, a bound which does not depend on `ω`. -/
theorem norm_walkParam_mul_exp_le_prod_max (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT)))
    (s : Tor (ellT S.L S.mT) → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : RWalk hD RW)
    (y y' : Site (SequenceAverages.N0 S)) :
    ‖walkParam m n Yc s ω‖ * Real.exp (-(δ * ω.dist y y')) ≤
      ∏ c ∈ (finite_paramCubes (S := S) m n Yc).toFinset, max 1 ‖s c‖ :=
  (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hδ (ω.dist_nonneg y y'))))).trans (norm_walkParam_le_prod_max m n Yc s ω)

/-! ### The count `N_𝒟` and (W3) -/

section Count

variable {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁}
  {κ₂ : ObjKind (N := N) (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → E₁ →L[ℂ] E₂}

/-- (W3) at the empty set: `B ≥ 0`. -/
theorem IsWalkFamily.majorant_nonneg (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) : 0 ≤ B := by
  simpa using h.majorant ⟨0, 0⟩ 0 ∅ (by simp)

open Classical in
/-- **(W3) summed over the keys of the enlarged cubes containing a site**: `Σ_{ι ∈ T} b_ι ≤ N_𝒟B`
for a finite set `T` of indices whose first enlarged cubes `□̃_0^{r_0+4}` contain the site `x`
(upstream's `sum_point_le` is the case of the data). -/
theorem IsWalkFamily.sum_bound_le (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (x : Site (SequenceAverages.N0 S)) (T : Finset I)
    (hT : ∀ ι ∈ T, x ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)) : ∑ ι ∈ T, b ι ≤ countND RW * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι ↦ (ω ι).key) (t := pointKeys hD x)
    fun ι hι ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ((ω ι).mem _ (ω ι).first_mem).1, hT ι hι⟩]
  calc ∑ k ∈ pointKeys hD x, ∑ ι ∈ T with (ω ι).key = k, b ι ≤ ∑ _k ∈ pointKeys hD x, B :=
        Finset.sum_le_sum fun k _ ↦ h.majorant k.1 k.2 _ fun ι hι ↦ by
          rw [← (Finset.mem_filter.1 hι).2]; rfl
    _ = (pointKeys hD x).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ countND RW * B := mul_le_mul_of_nonneg_right (card_pointKeys_le hsep x) h.majorant_nonneg

open Classical in
/-- **`Σ_ι b_ι ≤ N_𝒟B` over the indices whose first enlarged cube contains a site**, the series
converging. -/
theorem IsWalkFamily.tsum_bound_le (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (x : Site (SequenceAverages.N0 S)) :
    Summable (fun ι ↦ if x ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0) ∧
      ∑' ι, (if x ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0) ≤ countND RW * B := by
  have hu : ∀ u : Finset I,
      ∑ ι ∈ u, (if x ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0) ≤
        countND RW * B := fun u ↦ by
    rw [← Finset.sum_filter]
    exact h.sum_bound_le hsep x _ fun ι hι ↦ (Finset.mem_filter.1 hι).2
  have h0 : ∀ ι, 0 ≤ if x ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0 := fun ι ↦ by
    split_ifs; exacts [h.b_nonneg ι, le_rfl]
  have hs := summable_of_sum_le h0 hu
  exact ⟨hs, hs.tsum_le_of_sum_le hu⟩

end Count

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop.WalkTermFamily

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] {F : WalkTermFamily hD RW N E₁ E₂} {G : GaugeGroup N}
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
  {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The terms of `K(s)` -/

open Classical in
/-- **The bound of a term of `K(s)` by a weight** (Core, the proof of
`lem:walk-expansion-parameters`(i)), for any parameters `s_ω` of the walks: at a quadruple on the
bonds of `Y` at which `K(s)` is defined (`ParamDefinedWith`), if
`|s_ι|e^{-δd_{ω(ι)}(y, y')} ≤ w(y')` for all `y'`, with `w ≥ 0`, then
`[s_ιK_ιf]_y ≤ b_ιa_{j(y)}^p Σ_{y' ∈ Y} w(y')[f]_{y'}` if `y` lies in the first enlarged cube of
`ω(ι)`, and `0` otherwise: (W1), the last enlarged cube of `ω(ι)` lying in `Y`. -/
theorem IsFamily.blk_smul_term_le_of_weight (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) {Y : Set Fine} {Φ : Quad S N}
    {par : RWalk hD RW → ℂ} (hdef : ParamDefinedWith 𝔔 F.walk par Y Φ) (ι : F.Idx) (f : E₁)
    (y : WalkLocal.Bp S) {w : WalkLocal.Bp S → ℝ}
    (hw : ∀ y', ‖par (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤ w y')
    (hw0 : ∀ y', 0 ≤ w y') :
    κ₂.blk Φ.U (par (F.walk ι) • F.term ι Φ f) y ≤
      (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
        (vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
            w y' * κ₁.blk Φ.U f y') := by
  set ω := F.walk ι
  have hap : 0 ≤ vectorBlockSpacing S y.1 ^ p := (zpow_pos (vectorBlockSpacing_pos S y.1) _).le
  have hR0 : 0 ≤ vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y), w y' * κ₁.blk Φ.U f y' :=
    mul_nonneg hap (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hw0 y') (hκ₁.nonneg _ _ _))
  have hite : 0 ≤ if y.1 ∈ enl ω.first.1 (ω.first.2 + 4) then F.bound ι else 0 := by
    split_ifs; exacts [hF.b_nonneg ι, le_rfl]
  rw [hκ₂.smul]
  by_cases h0 : par ω = 0
  · rw [h0, norm_zero, zero_mul]
    exact mul_nonneg hite hR0
  have hXY := hdef.2 ι h0
  have hadm : WalkFamilies.Admissible hD RW 𝔔 ω.X Φ := hdef.1.mono hXY
  by_cases hy : y.1 ∈ enl ω.first.1 (ω.first.2 + 4)
  swap
  · rw [hF.vanishes_first ι Φ hadm f y hy, mul_zero]
    exact mul_nonneg hite hR0
  simp only [hy, ↓reduceIte]
  calc ‖par ω‖ * κ₂.blk Φ.U (F.term ι Φ f) y
      ≤ ‖par ω‖ * (F.bound ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
            Real.exp (-(δ * ω.dist y.1 y'.1)) * κ₁.blk Φ.U f y') :=
        mul_le_mul_of_nonneg_left (hF.bound ι Φ hadm f y hy) (norm_nonneg _)
    _ = F.bound ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
            (‖par ω‖ * Real.exp (-(δ * ω.dist y.1 y'.1))) * κ₁.blk Φ.U f y' := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ F.bound ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y), w y' * κ₁.blk Φ.U f y' :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_right (hw y') (hκ₁.nonneg _ _ _)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun y' hy' ↦ Finset.mem_filter.2
            ⟨Finset.mem_univ _, hXY (ω.enl_subset_X ω.last_mem (Finset.mem_filter.1 hy').2)⟩)
            fun y' _ _ ↦ mul_nonneg (hw0 y') (hκ₁.nonneg _ _ _)))
          (mul_nonneg (hF.b_nonneg ι) hap)
    _ = _ := by ring

open Classical in
/-- **The bound of a term of `K(s)`** (Core, the proof of `lem:walk-expansion-parameters`(i)): at
a quadruple on the bonds of `Y` at which `K(s)` is defined, with `|s(Δ)| ≤ e^{κ₁}` and
`δM ≥ 2¹⁴κ₁`, `[s_ιK_ιf]_y ≤ e^{16κ₁}b_ιa_{j(y)}^p Σ_{y' ∈ Y} e^{-δd(y, y')/2}[f]_{y'}` if `y` lies
in the first enlarged cube of `ω(ι)`, and `0` otherwise: (W1) and `eq:parameter-walks`, with
`d ≤ d_ω`. -/
theorem IsFamily.blk_walkParam_smul_term_le (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (ι : F.Idx) (f : E₁) (y : WalkLocal.Bp S) :
    κ₂.blk Φ.U (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) y ≤
      (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
        (Real.exp (16 * κ) * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
            Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y') := by
  refine (hF.blk_smul_term_le_of_weight hκ₁ hκ₂ hdef ι f y
    (fun y' ↦ norm_walkParam_mul_exp_le hP hκ hδ hδM hs _ y.1 y'.1)
    fun _ ↦ by positivity).trans_eq ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

open Classical in
/-- **The bound of a term of `K(s)` for every `s`** (Core, the proof of
`lem:walk-expansion-parameters`(i), without the bound on `s`): at a quadruple on the bonds of `Y`
at which `K(s)` is defined, with `δ ≥ 0`,
`[s_ιK_ιf]_y ≤ b_ιa_{j(y)}^p Σ_{y' ∈ Y} C_s[f]_{y'}` if `y` lies in the first enlarged cube of
`ω(ι)`, and `0` otherwise, where `C_s = Π_{Δ ∈ σ₀} max(1, |s(Δ)|)` does not depend on `ι`
(`norm_walkParam_le_prod_max`). -/
theorem IsFamily.blk_walkParam_smul_term_le_prod_max (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 ≤ δ) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (ι : F.Idx) (f : E₁) (y : WalkLocal.Bp S) :
    κ₂.blk Φ.U (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) y ≤
      (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
        (vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
            (∏ c ∈ (finite_paramCubes (S := S) m n Yc).toFinset, max 1 ‖s c‖) *
              κ₁.blk Φ.U f y') :=
  hF.blk_smul_term_le_of_weight hκ₁ hκ₂ hdef ι f y
    (fun _ ↦ norm_walkParam_mul_exp_le_prod_max m n Yc s hδ _ _ _) fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _)

theorem opParam_apply (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (s : Tor (ellT S.L S.mT) → ℂ)
    (Φ : Quad S N) (f : E₁) :
    F.opParam m n Yc s Φ f = ∑' ι, walkParam m n Yc s (F.walk ι) • F.term ι Φ f :=
  rfl

/-- **One summable majorant for all the parameters** (Core, `lem:walk-expansion-parameters`(i):
the series converges "uniformly in `s`"): for a quadruple on the bonds of `Y`, an input `f` and a
point `y`, the block norms `[s_ιK_ιf]_y` are bounded by one summable family for all the `s` with
`|s(Δ)| ≤ e^{κ₁}` at which `K(s)` is defined. -/
theorem IsFamily.exists_majorant_opParam (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m) (Y : Set Fine)
    (Φ : Quad S N) (f : E₁) (y : WalkLocal.Bp S) :
    ∃ maj : F.Idx → ℝ, Summable maj ∧ ∀ s : Tor (ellT S.L S.mT) → ℂ,
      (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) →
        ParamDefined m n Yc 𝔔 F.walk s Y Φ → ∀ ι,
          κ₂.blk Φ.U (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) y ≤ maj ι :=
  ⟨_, (IsWalkFamily.tsum_bound_le hF hP.sep y.1).1.mul_right _, fun _ hs hdef ι ↦
    hF.blk_walkParam_smul_term_le hκ₁ hκ₂ hP hκ hδ hδM hs hdef ι f y⟩

/-- **The series of the block norms of the terms of `K(s)f` converges** for every `s` at which
`K(s)` is defined (Core, `lem:walk-expansion-parameters`(i): the bound `|s(Δ)| ≤ e^{κ₁}` only
sets the constant of the block bound), the old sequence being separated (`ParamSetting.sep`):
`|s_ι|` is bounded uniformly in `ι`, `σ₀` being finite (`norm_walkParam_le_prod_max`), and
`e^{-δd_ω} ≤ 1`. -/
theorem IsFamily.summable_blk_walkParam_smul_term (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hδ : 0 ≤ δ) {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ)
    (f : E₁) (y : WalkLocal.Bp S) :
    Summable fun ι ↦ κ₂.blk Φ.U (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) y :=
  .of_nonneg_of_le (fun _ ↦ hκ₂.nonneg _ _ _)
    (fun ι ↦ hF.blk_walkParam_smul_term_le_prod_max hκ₁ hκ₂ hδ hdef ι f y)
    ((IsWalkFamily.tsum_bound_le hF hsep y.1).1.mul_right _)

/-- **The series of `K(s)f` converges** (Core, `lem:walk-expansion-parameters`(i)) for every `s`
at which `K(s)` is defined, the outputs forming a complete space: the series of the block norms
converge (`IsFamily.summable_blk_walkParam_smul_term`), and they dominate the norm.  The bound
`|s(Δ)| ≤ e^{κ₁}` of the Core only sets the constant of the block bound. -/
theorem IsFamily.summable_opParam [CompleteSpace E₂] (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hδ : 0 ≤ δ) {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ)
    (f : E₁) :
    Summable fun ι ↦ walkParam m n Yc s (F.walk ι) • F.term ι Φ f :=
  hκ₂.summable_of_summable_blk Φ.U fun y ↦
    hF.summable_blk_walkParam_smul_term hκ₁ hκ₂ hsep hδ hdef f y

open Classical in
/-- **The block bound of `K(s)` at a point, by a weight** (Core, the proof of
`lem:walk-expansion-parameters`(i)), for any parameters `s_ω` of the walks: at a quadruple on the
bonds of `Y` at which `K(s)` is defined (`ParamDefinedWith`), if
`|s_ι|e^{-δd_{ω(ι)}(y, y')} ≤ w(y')` for every index `ι` and every `y'`, with `w ≥ 0`, then
`[K(s)f]_y ≤ N_𝒟Ba_{j(y)}^p Σ_{y' ∈ Y} w(y')[f]_{y'}`: the terms are bounded by
`IsFamily.blk_smul_term_le_of_weight`, and their numbers `b_ι` sum to at most `N_𝒟B` (W3), the
series converging. -/
theorem IsFamily.blk_opParamWith_le_of_weight (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsContinuousBlockSeminorm)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {Y : Set Fine} {Φ : Quad S N}
    {par : RWalk hD RW → ℂ} (hdef : ParamDefinedWith 𝔔 F.walk par Y Φ) (f : E₁)
    (y : WalkLocal.Bp S) {w : WalkLocal.Bp S → ℝ}
    (hw : ∀ ι y', ‖par (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤ w y')
    (hw0 : ∀ y', 0 ≤ w y') :
    κ₂.blk Φ.U (F.opParamWith par Φ f) y ≤
      countND RW * B * (vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
          w y' * κ₁.blk Φ.U f y') := by
  set R := vectorBlockSpacing S y.1 ^ p *
    ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y), w y' * κ₁.blk Φ.U f y'
  have hR0 : 0 ≤ R := mul_nonneg (zpow_pos (vectorBlockSpacing_pos S y.1) _).le
    (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hw0 y') (hκ₁.nonneg _ _ _))
  have hsum := IsWalkFamily.tsum_bound_le hF hsep y.1
  have hle := fun ι ↦
    hF.blk_smul_term_le_of_weight hκ₁ hκ₂.toIsBlockNorm hdef ι f y (hw ι) hw0
  have hblk : Summable fun ι ↦ κ₂.blk Φ.U (par (F.walk ι) • F.term ι Φ f) y :=
    .of_nonneg_of_le (fun _ ↦ hκ₂.nonneg _ _ _) hle (hsum.1.mul_right R)
  calc κ₂.blk Φ.U (∑' ι, par (F.walk ι) • F.term ι Φ f) y
      ≤ ∑' ι, κ₂.blk Φ.U (par (F.walk ι) • F.term ι Φ f) y := hκ₂.blk_tsum_le Φ.U y hblk
    _ ≤ ∑' ι, (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
          R := hblk.tsum_le_tsum hle (hsum.1.mul_right R)
    _ = (∑' ι, if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
          R := tsum_mul_right
    _ ≤ countND RW * B * R := mul_le_mul_of_nonneg_right hsum.2 hR0

open Classical in
/-- **The block bound of `K(s)` at a point** (Core, `lem:walk-expansion-parameters`(i)):
`[K(s)f]_y ≤ e^{16κ₁}N_𝒟Ba_{j(y)}^p Σ_{y' ∈ Y} e^{-δd(y, y')/2}[f]_{y'}`
(`IsFamily.blk_opParamWith_le_of_weight`, `norm_walkParam_mul_exp_le`). -/
theorem IsFamily.blk_opParam_le (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsContinuousBlockSeminorm) (hP : ParamSetting S RW m n)
    {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (f : E₁) (y : WalkLocal.Bp S) :
    κ₂.blk Φ.U (F.opParam m n Yc s Φ f) y ≤
      Real.exp (16 * κ) * countND RW * B * vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
          Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' := by
  refine (hF.blk_opParamWith_le_of_weight hκ₁ hκ₂ hP.sep hdef f y
    (fun ι y' ↦ norm_walkParam_mul_exp_le hP hκ hδ hδM hs _ y.1 y'.1)
    fun _ ↦ by positivity).trans_eq ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The outputs of `K(s)` vanish outside `Y`** (Core, `lem:walk-expansion-parameters`(i),(ii)):
at a quadruple on the bonds of `Y` at which `K(s)` is defined, `[K(s)f]_y = 0` for `y ∉ Y`, for
every `s`; the terms with `s_ι ≠ 0` vanish outside their first enlarged cubes, which lie in `Y`. -/
theorem IsFamily.blk_opParam_eq_zero (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₂ : κ₂.IsContinuousBlockSeminorm) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (f : E₁) {y : WalkLocal.Bp S} (hy : y.1 ∉ Y) :
    κ₂.blk Φ.U (F.opParam m n Yc s Φ f) y = 0 := by
  have h0 : ∀ ι, κ₂.blk Φ.U (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) y = 0 := fun ι ↦ by
    rw [hκ₂.smul]
    by_cases h : walkParam m n Yc s (F.walk ι) = 0
    · rw [h, norm_zero, zero_mul]
    · rw [hF.vanishes_first ι Φ (hdef.1.mono (hdef.2 ι h)) f y fun h' ↦
        hy (hdef.2 ι h ((F.walk ι).enl_subset_X (F.walk ι).first_mem h')), mul_zero]
  refine le_antisymm ?_ (hκ₂.nonneg _ _ _)
  rw [opParam_apply]
  refine (hκ₂.blk_tsum_le Φ.U y (by simp only [h0]; exact summable_zero)).trans ?_
  simp only [h0, tsum_zero, le_refl]

/-- **`K(s)` reads its input on `Y` only** (Core, `lem:walk-expansion-parameters`(i),(ii)): at a
quadruple on the bonds of `Y` at which `K(s)` is defined, `K(s)f = K(s)(1_Yf)`, for every `s`; the
terms with `s_ι ≠ 0` read their inputs on their last enlarged cubes, which lie in `Y`. -/
theorem IsFamily.opParam_rest (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.RestCompat) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (f : E₁) :
    F.opParam m n Yc s Φ f = F.opParam m n Yc s Φ (κ₁.rest Y f) := by
  simp only [opParam_apply]
  refine tsum_congr fun ι ↦ ?_
  by_cases h : walkParam m n Yc s (F.walk ι) = 0
  · simp [h]
  have hXY := hdef.2 ι h
  have hadm := hdef.1.mono hXY
  rw [hF.reads_last ι Φ hadm f, hF.reads_last ι Φ hadm (κ₁.rest Y f), hκ₁ _ _ f
    (((F.walk ι).enl_subset_X (F.walk ι).last_mem).trans hXY)]

/-- **`lem:walk-expansion-parameters`(i)** (Core, l. 9743): in the setting of
`def:parameter-operators`(i), for a family of walk terms on `𝔔` with the constants `(B, p, δ)`
from a kind of objects whose restrictions are compatible with the inclusions to one whose block
norms are continuous seminorms, for `κ₁ ≥ 0`, `δM ≥ 2¹⁴κ₁` and
`|s(Δ)| ≤ e^{κ₁}` on `σ₀`, at every quadruple on the bonds of `Y` at which `K(s)` is defined, the
operator with parameters `K(s)` has the block bound `(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y`.  The
convergence of its series is `IsFamily.summable_opParam`, the uniform majorant
`IsFamily.exists_majorant_opParam`. -/
theorem IsFamily.hasBlockBound_opParam (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₁r : κ₁.RestCompat) (hκ₂ : κ₂.IsContinuousBlockSeminorm)
    (hP : ParamSetting S RW m n)
    {κ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) :
    HasBlockBound κ₁ κ₂ Φ.U (F.opParam m n Yc s Φ) Y (Real.exp (16 * κ) * countND RW * B) p
      (δ / 2) :=
  ⟨hF.opParam_rest hκ₁r hdef, fun f _ hy ↦ hF.blk_opParam_eq_zero hκ₂ hdef f hy, fun f y _ ↦
    hF.blk_opParam_le hκ₁ hκ₂ hP hκ hδ hδM hs hdef f y⟩

/-! ### `lem:walk-expansion-parameters`(ii) -/

/-- **`K(s)` is defined on `Y(σ)`** (Core, `lem:walk-expansion-parameters`(ii)): if `s` vanishes
on the cubes of `σ₀` outside `σ`, then `K(s)` is defined at every quadruple on the bonds of `Y(σ)`
which is admissible for `𝔔`, every term with `s_ι ≠ 0` having `X(ω(ι)) ⊆ Y(σ)`
(`WalkFamilies.RWalk.X_subset_YSigma`). -/
theorem paramDefined_YSigma (F : WalkTermFamily hD RW N E₁ E₂) {σ : Set (Tor (ellT S.L S.mT))}
    (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ) :
    ParamDefined m n Yc 𝔔 F.walk s (YSigma (S := S) m n Yc σ) Φ :=
  ⟨hΦ, fun _ h ↦ RWalk.X_subset_YSigma hσ h⟩

/-- **`lem:walk-expansion-parameters`(ii), the outputs and the inputs** (Core, l. 9743): if `s`
vanishes on the cubes of `σ₀` outside `σ`, then at every quadruple on the bonds of `Y(σ)` admissible
for `𝔔`, `[K(s)f]_y = 0` for the points `y` outside `Y(σ)`, and `K(s)f` depends on `f` on `Y(σ)`
only. -/
theorem IsFamily.opParam_YSigma (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.RestCompat) (hκ₂ : κ₂.IsContinuousBlockSeminorm)
    {σ : Set (Tor (ellT S.L S.mT))} (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0)
    {Φ : Quad S N} (hΦ : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ) :
    (∀ f (y : WalkLocal.Bp S), y.1 ∉ YSigma (S := S) m n Yc σ →
      κ₂.blk Φ.U (F.opParam m n Yc s Φ f) y = 0) ∧
    ∀ f, F.opParam m n Yc s Φ f = F.opParam m n Yc s Φ (κ₁.rest (YSigma (S := S) m n Yc σ) f) :=
  ⟨fun f _ hy ↦ hF.blk_opParam_eq_zero hκ₂ (F.paramDefined_YSigma hσ hΦ) f hy,
    fun f ↦ hF.opParam_rest hκ₁ (F.paramDefined_YSigma hσ hΦ) f⟩

end CoreLean.WilsonLoop.WalkTermFamily
