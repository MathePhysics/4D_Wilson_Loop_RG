import CoreLean.RetainedPairSpace
import CoreLean.WilsonLoop.Core.PairSpace
import CoreLean.WilsonLoop.Core.SupportedConfigBridge
import CoreLean.WilsonLoop.Core.TorusLatticesPatches
import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# Upstream's representatives of the space of pairs as ours

The spaces of pairs `𝔘^c_j(X; α₀, α₁, γ₀)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:pair-space`) have two formalisations.  Ours (`Core/PairSpace.lean`) is on a `Finset` `X` of
fine sites of a cube system, with the pairs `PairOn N X` on the bonds of `X` and the conditions
`IsPairSpaceConfigRep` (on the configuration of a pair) and `IsPairSpaceRep` (adding the second
entry).  Upstream's (`CoreLean/RetainedPairSpace.lean`) is on a set `X'` of the continuum torus
of a `SeqDom`, with the pairs `RetainedSmallField.PairOn S X'` on the fine bonds of `X'` and the
representatives `RetainedSmallField.PairSpaceRep`.  This file shows that, on the closed union of
the cells of `X` (`Scales.toTorus X`), the representatives of upstream are ours: the conditions
(i), (ii) and the plaquettes of (iii) of `def:pair-space` transfer, with the gauges of (i) taking
their values in `𝔤` once `e^{20 L M B_r α₀} - 1 ≤ r_G`.

## Main definitions

* `CoreLean.WilsonLoop.bondsInEquivFineSet`: the bonds of `X` are upstream's bonds of a set `X'`
  of the torus whose fine sites are the transported `X`.
* `CoreLean.WilsonLoop.pairOnEquiv`: the pairs on the bonds of `X` are upstream's pairs on `X'`.
* `CoreLean.WilsonLoop.SupportField.ofSupportedConfig`: a supported configuration of `X'` with
  values in `G` as a field on `X`.
* `CoreLean.WilsonLoop.CoverBox.toGridBox`: the grid box of the cells of a union of cubes of the
  covering space (upstream's `CoverGridBox`).

## Main statements

* `CoreLean.GaugeGroup.IsLogRadius.mem_lie_of_expU_mem`: `e^{iA} ∈ G` and `e^{‖A‖} - 1 ≤ r_G`
  give `A ∈ 𝔤` (`lem:logarithm`(ii)).
* `CoreLean.WilsonLoop.pairConfig_eq_cast`, `CoreLean.WilsonLoop.supportedConfigValue_eq_cast`:
  the configurations of the pairs and of the real parts are upstream's, along the equality of
  the sizes.
* `CoreLean.WilsonLoop.CoverBox.fineSites_toGridBox`: the fine sites of the grid box of a union of
  cubes are the sites of the box; `CoreLean.WilsonLoop.Scales.coe_mem_toTorus_of_mem_coverBox`:
  the real box lies over the closed union of the cells of `X` when its fine sites lie over `X`.
* `CoreLean.RetainedSmallField.PairSpaceRep.hasGaugeOn_box`: the gauges of upstream's (i) are our
  `HasGaugeOn`, with values in `𝔤`.
* `CoreLean.RetainedSmallField.PairSpaceRep.isPairSpaceConfigRep`: upstream's representatives are
  ours; `CoreLean.WilsonLoop.exists_isPairSpaceConfigRep_of_mem_pairSpace`, the pairs of
  upstream's `pairSpace` (hence of `pairSpace₂`) have representatives of ours.

## Implementation notes

* **Upstream's `BoxGauge` does not ask `A ∈ 𝔤`**, which `def:regular-pairs`(ii) asks and our
  `HasGaugeOn` keeps.  It follows from `U^v = e^{i a₀ A}` with `U^v ∈ G`, when
  `a₀ ‖A‖ ≤ 20 L M B_r α₀` is small: `e^{20 L M B_r α₀} - 1 ≤ r_G`.
* **The second entry** is not transferred: upstream's `DivergenceFormsOn` does not ask the form `K`
  of `𝐉 = D^*_U K + D_U ψ + p` to be antisymmetric, which the Core's `2`-forms are
  (`def:local-divergence-form`), so upstream's condition (iii) on `𝐉` is weaker than ours
  (`HasDivergenceSize`).
* The boxes of upstream's (i) are the grid boxes `CoverGridBox` of cells of side
  `L^{m_M} L^j`, and their image is asked to lie in `X'` as a set of real points; ours are boxes of
  sites of the covering space (`CoverBox`) with `ofs 0` of their sites in `X`.  A real point of the
  box is within `a₀/2` of a fine site of the box in every coordinate
  (`CoverGridBox.exists_mem_fineSites_abs_sub_le`), so it lies in the cell of that site.

## References

* Core, `def:pair-space`, `eq:pair-space-real`, `def:regular-pairs`(ii), `lem:logarithm`(ii),
  `def:local-divergence-form`.
-/

open Set Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Exponents in `𝔤` -/

namespace GaugeGroup.IsLogRadius

variable {G : GaugeGroup N} {r : ℝ}

/-- **An exponent of an element of `G` near `1` lies in `𝔤`** (Core, `lem:logarithm`(ii)): if
`e^{iA} ∈ G` and `e^{‖A‖} - 1 ≤ r_G`, then `A ∈ 𝔤`.  Indeed `‖e^{iA} - 1‖ ≤ e^{‖A‖} - 1 ≤ r_G < 1`,
so `‖A‖ < log 2` and `A = (1/i) log e^{iA}`, which lies in `𝔤`. -/
theorem mem_lie_of_expU_mem (hr : G.IsLogRadius r) {A : Mat} (hA : expU (I • A) ∈ G.carrier)
    (h : Real.exp ‖A‖ - 1 ≤ r) : A ∈ G.lie := by
  have hIA : ‖I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hlt : ‖I • A‖ < Real.log 2 := by
    rw [hIA, Real.lt_log_iff_exp_lt two_pos]
    linarith [hr.lt_one]
  have h₁ : ‖((expU (I • A) : GLN) : Mat) - 1‖ ≤ r :=
    calc ‖((expU (I • A) : GLN) : Mat) - 1‖ = ‖NormedSpace.exp (I • A) - 1‖ := rfl
      _ ≤ Real.exp ‖I • A‖ - 1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _
      _ ≤ r := by rwa [hIA]
  have hmem := hr.smul_logM_mem_lie hA h₁
  have hlog : LogM ((expU (I • A) : GLN) : Mat) = I • A := LogM_exp hlt
  rwa [hlog, smul_smul, one_div, inv_mul_cancel₀ I_ne_zero, one_smul] at hmem

end GaugeGroup.IsLogRadius

namespace WilsonLoop

open Lattices LatticePaths SupportCont SequenceOperators RetainedGauge RetainedVariational
  RetainedSmallField

/-! ### The bonds, the configurations and the forms of a set and of its cells -/

section Bonds

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

include hX in
/-- A bond of `X`, transported, is upstream's bond of a set `X'` of the torus whose fine sites
are the transported `X`. -/
theorem cast_mem_supportBondSet_fineSet {μ : Fin 4} {x : Site n} :
    (μ, x.cast h) ∈ supportBondSet S' (fineSet S' X') ↔ (μ, x) ∈ bondsIn X := by
  rw [hX]
  exact cast_mem_supportBondSet S' h X

include hX in
/-- **The bonds of `X` are upstream's bonds of `X'`**, a set of the torus whose fine sites are the
transported `X` (`DomainSeq.ef_preimage_toTorus`: the closed union of the cells of `X`). -/
def bondsInEquivFineSet : bondsIn X ≃ XBonds S' X' :=
  (bondsInEquiv S' h X).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [XBonds, hX])

@[simp]
theorem coe_bondsInEquivFineSet_apply (b : bondsIn X) :
    (bondsInEquivFineSet hX b : Fin 4 × Site (SequenceAverages.N0 S')) =
      (b.1.1, b.1.2.cast h) :=
  rfl

/-- The extension by `1` of a supported configuration of `X'` at a transported site. -/
theorem supportedConfigValue_apply_cast (V : SupportedConfig S' (fineSet S' X') N) (μ : Fin 4)
    (x : Site n) :
    supportedConfigValue S' (fineSet S' X') V μ (x.cast h) =
      if hb : (μ, x) ∈ bondsIn X then V (bondsInEquivFineSet hX ⟨(μ, x), hb⟩) else 1 := by
  by_cases hb : (μ, x) ∈ bondsIn X
  · rw [supportedConfigValue, dite_eq_left ((cast_mem_supportBondSet_fineSet hX).2 hb),
      dite_eq_left hb]
    rfl
  · rw [supportedConfigValue, dite_eq_right (mt (cast_mem_supportBondSet_fineSet hX).1 hb),
      dite_eq_right hb]

/-- The extension by `0` of a form on the bonds of `X'` at a transported site. -/
theorem formValue_apply_cast (J : XBonds S' X' → Mat) (μ : Fin 4) (x : Site n) :
    formValue S' X' J μ (x.cast h) =
      if hb : (μ, x) ∈ bondsIn X then J (bondsInEquivFineSet hX ⟨(μ, x), hb⟩) else 0 := by
  by_cases hb : (μ, x) ∈ bondsIn X
  · rw [formValue, dite_eq_left ((cast_mem_supportBondSet_fineSet hX).2 hb), dite_eq_left hb]
    rfl
  · rw [formValue, dite_eq_right (mt (cast_mem_supportBondSet_fineSet hX).1 hb),
      dite_eq_right hb]

include hX in
/-- **The pairs on the bonds of `X` are upstream's pairs on the bonds of `X'`.** -/
def pairOnEquiv : PairOn N X ≃ RetainedSmallField.PairOn (N := N) S' X' where
  toFun q := (fun b ↦ q.U ((bondsInEquivFineSet hX).symm b),
    fun b ↦ q.J ((bondsInEquivFineSet hX).symm b))
  invFun q := ⟨fun b ↦ q.1 (bondsInEquivFineSet hX b),
    fun b ↦ q.2 (bondsInEquivFineSet hX b)⟩
  left_inv q := by simp
  right_inv q := by simp

@[simp]
theorem pairOnEquiv_symm_U (q : RetainedSmallField.PairOn (N := N) S' X') (b : bondsIn X) :
    ((pairOnEquiv hX).symm q).U b = q.1 (bondsInEquivFineSet hX b) :=
  rfl

@[simp]
theorem pairOnEquiv_symm_J (q : RetainedSmallField.PairOn (N := N) S' X') (b : bondsIn X) :
    ((pairOnEquiv hX).symm q).J b = q.2 (bondsInEquivFineSet hX b) :=
  rfl

/-- **The configuration of a pair is upstream's**, along `h`. -/
theorem pairConfig_eq_cast (q : RetainedSmallField.PairOn (N := N) S' X') :
    pairConfig S' q = ((pairOnEquiv hX).symm q).toConfig.cast h := by
  funext μ y
  rw [← Site.cast_cast_symm h y, Config.cast_apply_cast, pairConfig,
    supportedConfigValue_apply_cast hX]
  rfl

variable {G : GaugeGroup N}

include hX in
/-- **A supported configuration of `X'` with values in `G` as a field on `X`.** -/
def SupportField.ofSupportedConfig (V : SupportedConfig S' (fineSet S' X') N)
    (hV : ∀ b, V b ∈ G.carrier) : SupportField G X :=
  fun b ↦ ⟨V (bondsInEquivFineSet hX b), hV _⟩

/-- **The extension by `1` of a supported configuration is that of its field**, along `h`. -/
theorem supportedConfigValue_eq_cast (V : SupportedConfig S' (fineSet S' X') N)
    (hV : ∀ b, V b ∈ G.carrier) :
    supportedConfigValue S' (fineSet S' X') V =
      ((SupportField.ofSupportedConfig hX V hV).extend 1).toConfig.cast h := by
  funext μ y
  rw [← Site.cast_cast_symm h y, Config.cast_apply_cast, supportedConfigValue_apply_cast hX,
    GField.toConfig_apply]
  by_cases hb : (μ, y.cast h.symm) ∈ bondsIn X
  · rw [dite_eq_left hb, SupportField.extend_of_mem 1 _ hb]
    rfl
  · rw [dite_eq_right hb, SupportField.extend_of_notMem 1 _ hb]
    rfl

/-- A form on the bonds of `X'`, extended by `0` and read back along `h`, at a bond of `X`. -/
theorem formValue_cast_symm_apply (J : XBonds S' X' → Mat) {b : Fin 4 × Site n}
    (hb : b ∈ bondsIn X) :
    Form1.cast h.symm (formValue S' X' J) b.1 b.2 = J (bondsInEquivFineSet hX ⟨b, hb⟩) := by
  have := formValue_apply_cast hX J b.1 b.2
  rw [dite_eq_left hb] at this
  rw [Form1.cast_apply_eq]
  exact this

omit [NeZero n] in
include hX in
/-- The corners of a transported plaquette lie in the fine sites of `X'` if and only if the
corners of the plaquette lie in `X`. -/
theorem plaqIn_fineSet_cast_iff {μ ν : Fin 4} {x : Site n} :
    PlaqIn (fineSet S' X') μ ν (x.cast h) ↔ plaqCorners x μ ν ⊆ X := by
  rw [hX, plaqIn_image_cast, plaqIn_coe_iff]

end Bonds

/-- The forward difference of transported forms along a transported configuration is the
transported difference. -/
theorem Dfw_cast {n' : ℕ} (h : n = n') (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (x : Site n) : Dfw a (U.cast h) μ (Form1.cast h A ν) (x.cast h) = Dfw a U μ (A ν) x := by
  subst h
  rfl

/-- The reduction of a point of the covering space to a lattice is the transported projection
`ofs 0`. -/
theorem reduceCover_eq_cast_ofs {n' : ℕ} [NeZero n] (h : n = n') (z : Fin 4 → ℤ) :
    reduceCover n' z = (ofs (0 : Site n) z).cast h := by
  subst h
  funext σ
  simp [reduceCover, ofs]

/-! ### The boxes of the covering space -/

/-- **A real number within `1/2` of an interval of integers is within `1/2` of an integer of
the interval.** -/
theorem exists_int_mem_Icc_abs_sub_le_half {lo hi : ℤ} (hle : lo ≤ hi) {t : ℝ}
    (h₁ : (lo : ℝ) - 1 / 2 ≤ t) (h₂ : t ≤ hi + 1 / 2) :
    ∃ y : ℤ, lo ≤ y ∧ y ≤ hi ∧ |t - y| ≤ 1 / 2 := by
  have hr := abs_le.1 (abs_sub_round t)
  rcases lt_or_ge (round t) lo with hl | hl
  · have : (round t : ℝ) + 1 ≤ lo := by exact_mod_cast hl
    exact ⟨lo, le_rfl, hle, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rcases lt_or_ge hi (round t) with hh | hh
  · have : (hi : ℝ) + 1 ≤ round t := by exact_mod_cast hh
    exact ⟨hi, hle, le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨round t, hl, hh, abs_le.2 hr⟩

/-- **Every point of the real box of a grid box is within `a/2` of a fine site of the box** in
each coordinate, for an odd cell width `w`: the real box is the union of the cubes of side `a`
centred at its fine sites. -/
theorem _root_.CoreLean.RetainedGauge.CoverGridBox.exists_mem_fineSites_abs_sub_le {a : ℝ}
    (ha : 0 < a) (B : CoverGridBox) {w : ℕ} (hw : Odd w) {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox a B w 0) :
    ∃ y ∈ B.fineSites w 0, ∀ i, |z i - a * y i| ≤ a / 2 := by
  have hw2 : (((w : ℤ) / 2 : ℤ) : ℝ) = (w : ℝ) / 2 - 1 / 2 := by
    obtain ⟨m, rfl⟩ := hw
    push_cast
    rw [show (2 * (m : ℤ) + 1) / 2 = m by omega]
    push_cast
    ring
  have key : ∀ i, ∃ y : ℤ, (w : ℤ) * B.firstCell i - (w / 2 : ℕ) - (0 : ℕ) ≤ y ∧
      y ≤ (w : ℤ) * (B.firstCell i + B.cells i - 1) + (w / 2 : ℕ) + (0 : ℕ) ∧
      |z i / a - y| ≤ 1 / 2 := by
    intro i
    obtain ⟨h₁, h₂⟩ := hz i
    have hc : (1 : ℝ) ≤ B.cells i := by exact_mod_cast B.cells_pos i
    have hw0 : (0 : ℝ) ≤ w := w.cast_nonneg
    refine exists_int_mem_Icc_abs_sub_le_half ?_ ?_ ?_
    · have hc' : (1 : ℤ) ≤ B.cells i := by exact_mod_cast B.cells_pos i
      have : (0 : ℤ) ≤ w * (B.cells i - 1) := mul_nonneg (by positivity) (by omega)
      linarith
    · rw [le_div_iff₀ ha]
      push_cast
      rw [hw2]
      linarith
    · rw [div_le_iff₀ ha]
      push_cast
      rw [hw2]
      linarith
  choose y hy using key
  refine ⟨y, fun i ↦ ⟨(hy i).1, (hy i).2.1⟩, fun i ↦ ?_⟩
  have h := (hy i).2.2
  rw [show z i - a * y i = a * (z i / a - y i) by field_simp, abs_mul, abs_of_pos ha]
  nlinarith

/-- **The image of the real box of a grid box lies in the closed union of the cells of `X`**
when the projections `ofs 0` of the fine sites of the box lie in `X`, for an odd cell width: the
condition `PairBox` of upstream's `def:pair-space`(i) on a box of fine sites of `X`. -/
theorem Scales.coe_mem_toTorus_of_mem_coverBox (S : Scales) {B : CoverGridBox} {w : ℕ}
    (hw : Odd w) {X : Finset (Site S.size)} (hX : ∀ y ∈ B.fineSites w 0, ofs 0 y ∈ X)
    {z : Fin 4 → ℝ} (hz : z ∈ minimalOrbitCoverBox (eta S.L S.k) B w 0) :
    (fun μ ↦ (z μ : AddCircle (ellT S.L S.mT))) ∈ S.toTorus X := by
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  obtain ⟨y, hy, hzy⟩ := B.exists_mem_fineSites_abs_sub_le he hw hz
  refine Scales.mem_toTorus.2 ⟨ofs 0 y, hX y hy, ?_⟩
  rw [Δ, cell, Metric.mem_closedBall, sp, pow_zero, one_mul, dist_pi_le_iff (by positivity)]
  intro i
  rw [Scales.emb, Lattices.emb,
    coe_val_mul_eta (N := S.size) (m := S.mT) S.L_pos rfl (t := y i) (by simp [ofs]),
    dist_eq_norm, ← AddCircle.coe_sub]
  calc ‖((z i - y i * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT))‖
      ≤ ‖z i - y i * eta S.L S.k‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ eta S.L S.k / 2 := by rw [Real.norm_eq_abs, mul_comm]; exact hzy i

namespace CoverBox

/-- **The grid box of a box of the covering space** for the cells of side `σ`: the cells of the
box, when it is a union of them (`IsUnionOfCubes`) with every side positive. -/
def toGridBox (B : CoverBox) (σ : ℕ) (hB : ∀ ν, 0 < B.len ν / σ) : CoverGridBox where
  firstCell ν := (B.corner ν + ((σ : ℤ) - 1) / 2) / σ
  cells ν := B.len ν / σ
  cells_pos := hB

@[simp]
theorem toGridBox_cells (B : CoverBox) (σ : ℕ) (hB : ∀ ν, 0 < B.len ν / σ) (ν : Fin 4) :
    (B.toGridBox σ hB).cells ν = B.len ν / σ :=
  rfl

/-- **The fine sites of the grid box of a union of cubes are the sites of the box**, for an odd
side `σ`. -/
theorem fineSites_toGridBox {B : CoverBox} {σ : ℕ} (hσ : Odd σ) (hB : B.IsUnionOfCubes σ)
    (hpos : ∀ ν, 0 < B.len ν / σ) : (B.toGridBox σ hpos).fineSites σ 0 = B.sites := by
  ext x
  simp only [CoverGridBox.fineSites, mem_sites, toGridBox, Set.mem_ofPred_eq]
  refine forall_congr' fun ν ↦ ?_
  obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := hB ν
  obtain ⟨m, rfl⟩ := hσ
  have h₂ : (2 * m + 1) / 2 = m := by omega
  have h₃ : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = m := by push_cast; omega
  rw [h₃] at hd ⊢
  rw [h₂, hd, Int.mul_ediv_cancel_left _ (by positivity), hc,
    Nat.mul_div_cancel_left _ (by omega)]
  push_cast
  have hcorner : B.corner ν = (2 * m + 1) * d - m := by push_cast at hd; linarith
  rw [hcorner]
  constructor <;> rintro ⟨h₄, h₅⟩ <;> constructor <;> nlinarith

/-- The longest side of a union of cubes of side `σ` is `σ` times its number of cells. -/
theorem side_eq_mul_sup_cells {B : CoverBox} {σ : ℕ} (hB : B.IsUnionOfCubes σ)
    (hpos : ∀ ν, 0 < B.len ν / σ) :
    B.side = σ * Finset.univ.sup (B.toGridBox σ hpos).cells := by
  have hlen (ν : Fin 4) : B.len ν = σ * (B.toGridBox σ hpos).cells ν :=
    (Nat.mul_div_cancel' (hB ν).2).symm
  refine le_antisymm (Finset.sup_le fun ν _ ↦ ?_) ?_
  · rw [hlen]
    exact Nat.mul_le_mul_left _
      (Finset.le_sup (f := (B.toGridBox σ hpos).cells) (Finset.mem_univ ν))
  · obtain ⟨ν, -, hν⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (B.toGridBox σ hpos).cells
    rw [hν, ← hlen]
    exact B.len_le_side ν

end CoverBox

/-! ### Upstream's representatives on the closed union of the cells of a set -/

section Rep

variable [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG D.toSeqDom} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ}
  {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus X)}
  {U : SupportedConfig D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) N}
  {A' : XBonds D.toSeqDom (C.toTorus X) → Matrix (Fin N) (Fin N) ℂ}

/-- **The gauges of upstream's condition (i) are ours** (Core, `def:pair-space`(i),
`eq:pair-space-real`): a box of the covering space which is a union of cubes of `π_j`, with sides
of at most `20 L M a_j` and with its sites in `X`, has the gauge of upstream's representative,
continued by `1` off the box.  The gauge `A` takes its values in `𝔤` when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (`GaugeGroup.IsLogRadius.mem_lie_of_expU_mem`): upstream's
`BoxGauge` does not ask it. -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.hasGaugeOn_box
    (hrep : PairSpaceRep Q j (C.toTorus X) α₀ α₁ γ₀ q U A') {r : ℝ} (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) {B : CoverBox}
    (hB : B.IsUnionOfCubes (C.L ^ (C.eM + j))) (hside : B.side ≤ 20 * C.L * C.M * C.L ^ j)
    (hBX : ∀ z ∈ B.sites, ofs 0 z ∈ X) :
    HasGaugeOn G (C.spacing 0)
      ((SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
        hrep.real_mem).extend 1).toConfig B.sites (C.spacing j)
      (B.side * C.spacing 0 / C.spacing j * Q.Br * α₀) := by
  classical
  set σ := C.L ^ (C.eM + j) with hσ
  have hσpos : 0 < σ := pow_pos C.L_pos _
  by_cases hpos : ∀ ν, 0 < B.len ν / σ
  swap
  · -- a side without cells: the box has no sites
    push Not at hpos
    obtain ⟨ν, hν⟩ := hpos
    have hlen : B.len ν = 0 := by
      obtain ⟨c, hc⟩ := (hB ν).2
      rw [hc, Nat.mul_div_cancel_left _ hσpos] at hν
      rw [hc, Nat.le_zero.1 hν, mul_zero]
    have hempty : ∀ z, z ∉ B.sites := fun z hz ↦ by
      have := hz ν
      rw [hlen, Nat.cast_zero, add_zero] at this
      omega
    exact ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ z hz ↦ absurd hz (hempty z),
      fun _ _ z hz ↦ absurd hz (hempty z)⟩
  have hσodd : Odd σ := C.odd_L.pow
  have hside_eq := CoverBox.side_eq_mul_sup_cells hB hpos
  set Bg := B.toGridBox σ hpos
  have hsites : Bg.fineSites σ 0 = B.sites := CoverBox.fineSites_toGridBox hσodd hB hpos
  have hwidth : boxWidth D.toSeqDom j = σ := (pow_add _ _ _).symm
  have hbox : PairBox D.toSeqDom (C.toTorus X) j Bg := by
    refine ⟨fun μ ↦ Nat.le_of_mul_le_mul_left ?_ hσpos, fun z hz ↦ ?_⟩
    · calc σ * Bg.cells μ = B.len μ := Nat.mul_div_cancel' (hB μ).2
        _ ≤ 20 * C.L * C.M * C.L ^ j := (B.len_le_side μ).trans hside
        _ = σ * (20 * C.L) := by rw [hσ, pow_add, CubeSystem.M]; ring
    · rw [hwidth] at hz
      exact C.coe_mem_toTorus_of_mem_coverBox hσodd (fun y hy ↦ hBX y (hsites ▸ hy)) hz
  obtain ⟨v, A, hv, heq, hA, hgrad⟩ := hrep.real_boxes Bg hbox
  simp only [hwidth, hsites, D.a0_toSeqDom, D.sp_toSeqDom,
    supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem,
    reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast] at hv heq hA hgrad
  set V := (SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
    hrep.real_mem).extend 1
  -- `a_j = L^j a₀`
  have hsp : C.spacing j = (C.L : ℝ) ^ j * C.spacing 0 := by
    rw [← C.sp_eq_spacing, ← C.eta_eq_spacing_zero, sp]
  have hK : boxSide D.toSeqDom j Bg / C.spacing j * Q.Br * α₀ =
      B.side * C.spacing 0 / C.spacing j * Q.Br * α₀ := by
    have hσR : (σ : ℝ) = (C.L : ℝ) ^ C.eM * (C.L : ℝ) ^ j := by rw [hσ, pow_add]; push_cast; rfl
    have hM : ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) = (C.L : ℝ) ^ C.eM := by push_cast; rfl
    rw [boxSide, gridSide, D.sp_toSeqDom, hside_eq, Nat.cast_mul, hσR, hM, hsp]
    field_simp
  simp only [hK] at hA hgrad
  refine ⟨fun z ↦ if hz : z ∈ B.sites then ⟨v z, hv z hz⟩ else 1, A,
    fun μ z hz hz' ↦ ?_, fun μ ν z h₀ h₁ h₂ h₃ ↦ hgrad μ ν z h₀ h₂ h₁ h₃⟩
  have hE := heq μ z hz hz'
  have hAz := hA μ z hz hz'
  beta_reduce
  rw [dite_eq_left hz, dite_eq_left hz']
  refine ⟨?_, hE.trans (by rw [smul_smul]), hAz⟩
  -- the gauge `A` takes its values in `𝔤`
  have ha₀ := C.spacing_pos 0
  have haj := C.spacing_pos j
  have hmem : expU (I • ((C.spacing 0 : ℂ) • A μ z)) ∈ G.carrier := by
    rw [← hE]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hv z hz) (V μ (ofs 0 z)).2)
      (G.carrier.inv_mem (hv _ hz'))
  have hside' : (B.side : ℝ) ≤ 20 * C.L * C.M * C.L ^ j := by exact_mod_cast hside
  have hside₀ : (0 : ℝ) < B.side := by
    have := (Nat.div_pos_iff.1 (hpos 0)).2.trans (B.len_le_side 0)
    exact_mod_cast hσpos.trans_le this
  have hratio : (C.L : ℝ) ^ j * C.spacing 0 / C.spacing j = 1 := by
    rw [← hsp, div_self haj.ne']
  have hP : 0 ≤ Q.Br * α₀ := by
    by_contra hneg
    have : 0 < B.side * C.spacing 0 / C.spacing j := by positivity
    nlinarith [norm_nonneg (A μ z)]
  have hsmall : C.spacing 0 * ‖A μ z‖ ≤ 20 * C.L * C.M * Q.Br * α₀ :=
    calc C.spacing 0 * ‖A μ z‖ ≤ C.spacing j * ‖A μ z‖ :=
          mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le j)) (norm_nonneg _)
      _ ≤ B.side * C.spacing 0 / C.spacing j * (Q.Br * α₀) := by rw [← mul_assoc]; exact hAz
      _ ≤ 20 * C.L * C.M * C.L ^ j * C.spacing 0 / C.spacing j * (Q.Br * α₀) := by gcongr
      _ = 20 * C.L * C.M * Q.Br * α₀ := by
          rw [mul_div_assoc, mul_assoc _ ((C.L : ℝ) ^ j), ← mul_div_assoc, hratio]
          ring
  have hnorm : ‖(C.spacing 0 : ℂ) • A μ z‖ = C.spacing 0 * ‖A μ z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hexp : Real.exp ‖(C.spacing 0 : ℂ) • A μ z‖ - 1 ≤ r := by
    have := Real.exp_le_exp.2 (hnorm.trans_le hsmall)
    linarith
  have hlie := G.smul_mem_lie (hr.mem_lie_of_expU_mem hmem hexp) (C.spacing 0)⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha₀.ne', Complex.ofReal_one,
    one_smul] at hlie

/-- **Upstream's representatives of `𝔘^c_j` are ours** (Core, `def:pair-space`(i), (ii) and the
plaquettes of (iii)): on the closed union of the cells of a set `X` of fine sites, the pair, the
real part and the form `A'` of a representative of upstream's `def:pair-space`, read on the bonds
of `X`, satisfy the conditions of `def:pair-space` on the configuration of the pair, when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (for the values of the gauges in `𝔤`,
`PairSpaceRep.hasGaugeOn_box`). -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.isPairSpaceConfigRep
    (hrep : PairSpaceRep Q j (C.toTorus X) α₀ α₁ γ₀ q U A') {r : ℝ} (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) :
    IsPairSpaceConfigRep C G Q.Br j α₀ α₁
      ((pairOnEquiv (D.ef_preimage_toTorus X)).symm q)
      (SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
        hrep.real_mem)
      (Form1.cast D.size_eq_N0.symm (formValue D.toSeqDom (C.toTorus X) A')) where
  eq b := by
    refine (hrep.rep _).trans ?_
    rw [formValue_cast_symm_apply (D.ef_preimage_toTorus X) A' b.2, PairConcrete.aC,
      D.a0_toSeqDom]
    rfl
  plaq_le p hp := by
    obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
    have := hrep.real_plaq p.2.1 p.2.2 (p.1.cast D.size_eq_N0) hlt.ne
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hsub)
    rwa [supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem, plaq_cast,
      D.a0_toSeqDom, D.sp_toSeqDom] at this
  box _ hB hside hBX := hrep.hasGaugeOn_box hr hα hB hside hBX
  form_mem b hb := by
    rw [formValue_cast_symm_apply (D.ef_preimage_toTorus X) A' hb]
    exact hrep.form_mem _
  form_le b hb := by
    have hmem : b.2.cast D.size_eq_N0 ∈ bondsOf (fineSet D.toSeqDom (C.toTorus X)) b.1 :=
      (cast_mem_supportBondSet_fineSet (D.ef_preimage_toTorus X)).2 hb
    have hle : ‖formValue D.toSeqDom (C.toTorus X) A' b.1 (b.2.cast D.size_eq_N0)‖ ≤
        sup1On D.toSeqDom (C.toTorus X) (formValue D.toSeqDom (C.toTorus X) A') :=
      le_supOn (a := (b.1, b.2.cast D.size_eq_N0)) hmem
    have hform := hrep.form_sup
    rw [D.sp_toSeqDom] at hform
    rw [Form1.cast_apply_eq]
    exact (mul_le_mul_of_nonneg_left hle (C.spacing_pos j).le).trans hform
  grad_le x μ ν hx := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by rw [← D.sp_toSeqDom j]; exact hrep.form_grad)
    have hF : formValue D.toSeqDom (C.toTorus X) A' =
        Form1.cast D.size_eq_N0 (Form1.cast D.size_eq_N0.symm (formValue _ _ A')) := by
      rw [Form1.cast_cast, Form1.cast_rfl]
    refine le_of_eq_of_le ?_ (le_supOn (a := (μ, ν, x.cast D.size_eq_N0))
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hx))
    rw [supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem,
      PairConcrete.aC, D.a0_toSeqDom]
    conv_rhs => rw [hF]
    exact congrArg norm (Dfw_cast D.size_eq_N0 _ _ _ μ ν x).symm
  plaq_pair_le p hp := by
    obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
    have := hrep.plaq_bound p.2.1 p.2.2 (p.1.cast D.size_eq_N0) hlt.ne
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hsub)
    rwa [pairConfig_eq_cast (D.ef_preimage_toTorus X), plaq_cast, D.a0_toSeqDom,
      D.sp_toSeqDom] at this

/-- **The pairs of upstream's `𝔘^c_j` are pairs with the conditions of `def:pair-space` on their
configuration**, on the closed union of the cells of a set `X` of fine sites, when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (`PairSpaceRep.isPairSpaceConfigRep`); in particular those of
`𝔘^c_j(X; α₀, α₁) = pairSpace₂`. -/
theorem exists_isPairSpaceConfigRep_of_mem_pairSpace
    (hq : q ∈ RetainedSmallField.pairSpace Q j (C.toTorus X) α₀ α₁ γ₀) {r : ℝ}
    (hr : G.IsLogRadius r) (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) :
    ∃ (U : SupportField G X) (A'' : Form1 N C.size), IsPairSpaceConfigRep C G Q.Br j α₀ α₁
      ((pairOnEquiv (D.ef_preimage_toTorus X)).symm q) U A'' :=
  let ⟨_, _, hrep⟩ := hq
  ⟨_, _, hrep.isPairSpaceConfigRep hr hα⟩

end Rep

end WilsonLoop

end CoreLean
