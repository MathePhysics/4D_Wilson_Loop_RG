module

public import CoreLean.UnitLocalFieldProof
public import CoreLean.WilsonLoop.Core.ConeAveragesInBall
public import CoreLean.WilsonLoop.Core.LoopsInBox
public import CoreLean.WilsonLoop.Core.RegionBoxBonds

@[expose] public section

/-!
# The averages of a configuration small on a cube take the first branch

`lem:unit-local-field` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asserts, for a
configuration `𝐔 = e^{i a₀ A''} U` small on a cube `□̃⁹` with numbers `(α, α₁)`,
`α + α₁ ≤ c_av`, that "the average `M^n(𝐔)(c)` is defined" at the bonds `c` of `T^{(n)}` whose
blocks of order `n` lie in the cube: the loops of the averages of the orders `i < n` on the
backward cone of `c` lie in the ball of radius `r_G` of `def:average`, so that every average of
the cone takes the first branch of `eq:average`.  Upstream proves the decomposition of the lemma
(`RetainedUnit.unitLocalField`) for its holomorphic average `Vq` (the domain `True` and the series
`LogM`), which takes the first branch everywhere.  This file proves the missing assertion: for
`α + α₁` small, depending on `G`, `L` and the radius `r`, the iterated average with the domain
`‖W - 1‖ ≤ r` (the Core's `M^n`) is upstream's holomorphic average at these bonds.

The proof follows the Core's: the sites whose blocks of order `l` lie in the cube form a family
closed under the blocks (`isBlockClosed_sitesWithBlocksIn`); at a bond of the order `l + 1` of the
family, the holomorphic average of the order `l` is, on the bonds of the two blocks, `e^{iB} V`
with a gauge field `V` with plaquettes at most `20α` and `‖B‖ ≤ 4(2C₂ + 5)α₁` (upstream's levels
`RetainedUnit.ulf_order`, from `prop:regular-averages` and `prop:relative-average-order`), whose
loops lie in a ball of radius `e^{K(α + α₁)} - 1` (`RelativeAverage.loopsIn_inBall_moveC`); on
such a family the two averages agree (`MultiscaleAverages.agreeCone_inBall_of_loopsIn`).

## Main definitions

* `CoreLean.RetainedUnit.sitesWithBlocksIn S Q l`: the sites of `T^{(l)}`, `l ≤ k`, whose blocks
  of order `l` lie in the set `Q` of fine sites.

## Main statements

* `CoreLean.RetainedUnit.isBlockClosed_sitesWithBlocksIn`: the family is closed under the blocks.
* `CoreLean.RetainedUnit.loopsIn_inBall_Mpow_moveC_of_plaqWith`: the loops of the holomorphic
  averages at its bonds lie in a ball of radius `e^{K(α + α₁)} - 1`.
* `CoreLean.RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith`: the Core's average of order `n` of
  `e^{iA''} U₀` is upstream's holomorphic average at the bonds of `T^{(n)}` whose blocks lie in
  the cube, for `α + α₁` small.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`, `lem:unit-local-field`,
  `def:walk-cubes`(iv), `prop:regular-averages`, `prop:relative-average-order`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage
  RegularAverages AxialStraightLattice AxialReference RetainedGauge BlockHolonomies SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The sites whose blocks lie in a set -/

/-- **The sites of `T^{(l)}` whose blocks of order `l` lie in a set `Q`** of fine sites, `l ≤ k`
(Core, the bonds `c` with `B^n(c) ⊂ □̃⁹` of `lem:unit-local-field`, and their backward cones). -/
def sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S))) (l : ℕ) :
    Set (Site (nn (hS S) S.mT S.k l)) :=
  {y | l ≤ S.k ∧ blockN S l y ⊆ Q}

@[simp]
theorem mem_sitesWithBlocksIn {S : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {l : ℕ}
    {y : Site (nn (hS S) S.mT S.k l)} :
    y ∈ sitesWithBlocksIn S Q l ↔ l ≤ S.k ∧ blockN S l y ⊆ Q :=
  Iff.rfl

/-- **The blocks of the points of a block lie in the block** (Core, `def:lattices`, the blocks
`B^n(c)` of `def:bonds`): the block of
order `l` of a point of the block `B(L y)` of a point `y` of `T^{(l+1)}` lies in the block of
order `l + 1` of `y`, the points of `B(L y)` being within `h a_l` of `y` and `(h + 1/2) a_l =
a_{l+1} / 2`. -/
theorem blockN_subset_blockN_of_mem_regB (S : SeqDom) {l : ℕ} (hl : l < S.k)
    {y : Site (nn (hS S) S.mT S.k (l + 1))} {w : Site (nn (hS S) S.mT S.k l)}
    (hw : w ∈ RegB (up (hS S) S.mT S.k l y) (hS S)) : blockN S l w ⊆ blockN S (l + 1) y := by
  obtain ⟨v, hv, rfl⟩ := hw
  intro x hx
  simp only [blockN, Set.mem_ofPred_eq] at hx ⊢
  rw [levelPoint_ofs S hl.le, levelPoint_up S hl] at hx
  have ha : 0 < sp S.L S.k l := Lattices.sp_pos S.Lpos l
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
  have hsp : sp S.L S.k (l + 1) = S.L * sp S.L S.k l := by unfold sp; rw [pow_succ]; ring
  -- the offset of the point of the block from `y` is at most `h a_l`
  set d : Fin 4 → AddCircle (ellT S.L S.mT) :=
    fun ν ↦ ((((v ν : ℤ) : ℝ) * sp S.L S.k l : ℝ) : AddCircle (ellT S.L S.mT))
  have hoff : ‖d‖ ≤ hS S * sp S.L S.k l := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (Lattices.norm_coe_le _).trans ?_
    have : |(v ν : ℝ)| ≤ hS S :=
      abs_le.2 ⟨by exact_mod_cast (hv ν).1, by exact_mod_cast (hv ν).2⟩
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right this ha.le
  calc _ ≤ _ := dist_triangle _ (levelPoint S (l + 1) y + _) _
    _ ≤ sp S.L S.k l / 2 + hS S * sp S.L S.k l :=
      add_le_add hx (by rw [dist_self_add_left]; exact hoff)
    _ = sp S.L S.k (l + 1) / 2 := by rw [hsp, hL]; ring

/-- **The sites whose blocks lie in a set are closed under the blocks** (`IsBlockClosed`, below
every scale). -/
theorem isBlockClosed_sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S)))
    (J : ℕ) :
    IsBlockClosed J (sitesWithBlocksIn S Q) :=
  fun _ _ _ hy _ hw ↦ ⟨by have := hy.1; omega,
    (blockN_subset_blockN_of_mem_regB S (by have := hy.1; omega) hw).trans hy.2⟩

/-! ### The bounds of a small configuration at a lower scale -/

section PlaqWith

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
  {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}

/-- **The bounds of a small configuration hold at every lower scale**: the bounds `PlaqWith` of
a configuration small on `Q` at the scale `n` (the plaquettes at most `10α (a₀/a_n)²`,
`a_n ‖A''‖ ≤ α₁`, `a_n ‖A''‖ + a_n² ‖∇A''‖ ≤ α₁`) hold at every scale `j ≤ n`. -/
theorem PlaqWith.of_le (hP : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) {j : ℕ} (hj : j ≤ n) :
    PlaqWith G S j Q U0 A'' α α₁ := by
  obtain ⟨hp, hl, hv, hd⟩ := hP
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL hj
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
  refine ⟨fun μ ν x h0 h1 h2 h3 ↦ (hp μ ν x h0 h1 h2 h3).trans ?_, hl, fun μ x h0 h1 ↦
    (mul_le_mul_of_nonneg_right hLj (norm_nonneg _)).trans (hv μ x h0 h1),
    fun μ μ' ν x h0 h1 h2 h3 h4 ↦ (add_le_add (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLj0 hLj 2) (norm_nonneg _))).trans
      (hd μ μ' ν x h0 h1 h2 h3 h4)⟩
  have hq : (((S.L : ℝ) ^ 2)⁻¹) ^ n ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ j :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hj
  exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- **The configuration `U₀` itself is small** with the bounds of `e^{iA''} U₀`: `PlaqWith` at
the form `0`. -/
theorem PlaqWith.zero (hP : PlaqWith G S n Q U0 A'' α α₁) (hα₁ : 0 ≤ α₁) :
    PlaqWith G S n Q U0 0 α α₁ :=
  ⟨hP.1, fun _ _ ↦ ⟨0, GaugeGroup.zero_mem_lie G, 0, GaugeGroup.zero_mem_lie G, by simp⟩,
    fun _ _ _ _ ↦ by simpa using hα₁,
    fun _ _ _ _ _ _ _ _ _ ↦ by simpa [Ad] using hα₁⟩

end PlaqWith

/-! ### The loops of the averages on the cone -/

/-- **The loops of the holomorphic averages of a small configuration lie in a ball** (Core, the
proof of `lem:unit-local-field`, `lem:average-domain`): there are `δ > 0` and `K ≥ 0`, depending
on `G` and `h`, such that for `𝐔 = e^{iA''} U₀` with the bounds `PlaqWith` on `Q` at the scale `n`
and `α + α₁ ≤ δ`, the loops of every bond of `T^{(l+1)}`, `l < n`, whose two ends have their
blocks of order `l + 1` in `Q`, lie in the ball of radius `e^{K(α + α₁)} - 1` at the holomorphic
average `M^l(𝐔)` (upstream's `Mpow` with the domain `True` and the series `LogM`).  On the bonds of
the two blocks of such a bond `M^l(𝐔) = e^{iB} V` with a gauge field `V` with plaquettes at most
`20α` and `‖B‖ ≤ 4(2C₂ + 5)α₁` (`ulf_order` at the scale `l + 1`), whose loops lie in the ball by
`RelativeAverage.loopsIn_inBall_moveC`. -/
theorem loopsIn_inBall_Mpow_moveC_of_plaqWith [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ δ →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ l < n, ∀ (κ : Fin 4) (y : Site (nn (hS S) S.mT S.k (l + 1))), blockN S (l + 1) y ⊆ Q →
        blockN S (l + 1) (y + unit _ κ) ⊆ Q →
        LoopsIn (Average.InBall (Real.exp (K * (α + α₁)) - 1))
          (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') l) (up (hS S) S.mT S.k l y) κ (hS S) := by
  obtain ⟨δ₀, C₂, hδ₀, hC₂, hOrd⟩ := ulf_order G G.isClosed_mats NeZero.one_le h hh
  set K₀ := redK N h
  have hK₀ : 4 ≤ K₀ := four_le_redK N h
  set D : ℝ := 20 + 4 * (2 * C₂ + 5) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (min (δ₀ / 10) (1 / 512)) (1 / (8 * K₀ * D)), 6 * (2 * h + 1) * K₀ * D,
    lt_min (lt_min (by positivity) (by norm_num)) (by positivity), by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW l hl κ y hy hy'
  have s1 : α + α₁ ≤ δ₀ / 10 := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : α + α₁ ≤ 1 / 512 := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : α + α₁ ≤ 1 / (8 * K₀ * D) := hsmall.trans (min_le_right _ _)
  have hO := hOrd S hSh (l + 1) (by omega) Q U0 hU0 A'' α α₁ hα hα₁ (by linarith) (by linarith)
    (by linarith) (hSW.of_le hα (by omega)) κ y hy hy'
  subst hSh
  have hlk : l < S.k := by omega
  set base := LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) (l + 1)
  have hLz : 0 < Lz (hS S) := by unfold Lz; omega
  have hlat0 : BoxGeometry.Lat (Lz (hS S)) l 0 := fun _ ↦ dvd_zero _
  -- the first end of the bond, read on the levels of upstream's regions
  have hup : up (hS S) S.mT S.k l y = img (hS S) (base l) l 0 := by
    have e := LevelsBridge.up_img (hS S) S.mT S.k base l hlk
      (LevelsBridge.base_up (hS S) S.mT S.k _ (l + 1) l (by omega) hlk) 0 fun _ ↦ dvd_zero _
    rw [img_zero'] at e
    rwa [show base (l + 1) = y from baseOf_top _ _ _ _ _] at e
  -- the bonds of the two blocks are bonds of the region of the level `l`
  have hrb : ∀ ν z, BoxBond (img (hS S) (base l) l 0) (hS S) κ ν z →
      ∃ x, RB (hS S) (l + 1) κ l x ν ∧ z = img (hS S) (base l) l x := fun _ _ ↦
    exists_rb_of_boxBond (four_h_le_nn S hlk) (base l) hlat0 (rg_top0 (hS S) (l + 1) κ)
      (rg_top1 (hS S) (l + 1) κ)
  -- the plaquettes of the gauge field and the bound of the form on the box
  have hL1 : (1 : ℝ) ≤ ((2 * hS S + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
  have hinv : (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1 - l))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hinv2 : ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1 - l) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hplq : ∀ μ' ν' z,
      PlaqIn (boxR (img (hS S) (base l) l 0) (loD (hS S)) (hiD (hS S) κ κ)) μ' ν' z →
      hs (((plaq (SFBounds.VBchain (hS S) S.mT S.k G U0 l) μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α :=
    fun μ' ν' z hz ↦ by
      have hb := hO.1.2.1 l (by omega) κ 0 (rb_top (hS S) (l + 1) κ) μ' ν' z hz
      nlinarith
  have hB : ∀ ν z, BoxBond (img (hS S) (base l) l 0) (hS S) κ ν z →
      Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (AverageHolo.moveC U0 A'') l
          ν z =
        AverageHolo.moveC (SFBounds.VBchain (hS S) S.mT S.k G U0 l)
          (RetainedAdmissiblePair.rawBaseLevelForm S G U0 A'' l) ν z ∧
      ‖RetainedAdmissiblePair.rawBaseLevelForm S G U0 A'' l ν z‖ ≤ 4 * (2 * C₂ + 5) * α₁ := by
    intro ν z hb
    obtain ⟨x, hx, rfl⟩ := hrb ν z hb
    obtain ⟨he, hn', -, -⟩ := hO.2.2.1 l (by omega) ν x hx
    refine ⟨he, hn'.trans ?_⟩
    have : 0 ≤ 4 * (2 * C₂ + 5) * α₁ := by positivity
    nlinarith
  -- the two parts of `α + α₁` are within the radius `1 / (8 K₀)` of the reduction
  have h20 : 20 * α ≤ D * (α + α₁) := by nlinarith
  have hCα : 4 * (2 * C₂ + 5) * α₁ ≤ D * (α + α₁) := by nlinarith
  have hDK : 8 * K₀ * (D * (α + α₁)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at s3
    linarith
  have hα₀c : 20 * α ≤ 1 / (8 * K₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h20 (by positivity : (0 : ℝ) ≤ 8 * K₀)]
  have hα₁c : 4 * (2 * C₂ + 5) * α₁ ≤ 1 / (8 * K₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hCα (by positivity : (0 : ℝ) ≤ 8 * K₀)]
  have hloops := loopsIn_inBall_moveC
    (SFBounds.VBchain_mem _ _ _ G G.isClosed_mats U0 hU0 l).gauge (four_h_le_nn S hlk)
    (by positivity) (by positivity) hα₀c hα₁c hplq
    (A' := RetainedAdmissiblePair.rawBaseLevelForm S G U0 A'' l) fun ρ z hz ↦ (hB ρ z hz).2
  rw [hup]
  refine (hloops.congr (by have := four_h_le_nn S hlk; omega) fun ν z hz hz' ↦
    (hB ν z ⟨hz, hz'⟩).1.symm).mono fun W hW ↦ hW.trans ?_
  refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
  calc 6 * (2 * (hS S : ℝ) + 1) * (K₀ * (20 * α + 4 * (2 * C₂ + 5) * α₁))
      ≤ 6 * (2 * (hS S : ℝ) + 1) * (K₀ * (D * (α + α₁))) := by
        gcongr
        nlinarith
    _ = _ := by ring

/-! ### The Core's averages of a small configuration -/

/-- **The averages of a configuration small on a cube take the first branch** (Core,
`lem:unit-local-field`: "the average `M^n(𝐔)(c)` is defined", with `def:average`): for a radius
`r > 0` there is `c > 0`, depending on `G`, `h` and `r`, such that for `𝐔 = e^{iA''} U₀` with the
bounds `PlaqWith` on a set `Q` at the scale `n` (which follow from `SmallWith`,
`smallWith_plaqWith`) and `α + α₁ < c`, at every bond of `T^{(n)}` whose two ends have their blocks
of order `n` in `Q` the iterated average with the domain `‖W - 1‖ ≤ r` and the logarithm `LogM`
(the Core's `M^n` for `r = r_G`) is upstream's holomorphic average (`Vq`): the loops of the
holomorphic averages on the backward cone lie in the ball of radius `e^{K(α + α₁)} - 1 ≤ r`
(`loopsIn_inBall_Mpow_moveC_of_plaqWith`), and the two averages agree there
(`agreeCone_inBall_of_loopsIn`).  At the form `A'' = 0` (`PlaqWith.zero`) it is the statement for
`U₀`. -/
theorem Mpow_inBall_moveC_eq_of_plaqWith [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q →
        Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU (AverageHolo.moveC U0 A'') n μ y =
          Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') n μ y := by
  obtain ⟨δ, K, hδ, hK, hloops⟩ := loopsIn_inBall_Mpow_moveC_of_plaqWith G h hh
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  refine ⟨min δ (Real.log (1 + r) / (K + 1)), lt_min hδ (by positivity), ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have hr' : Real.exp (K * (α + α₁)) - 1 ≤ r := by
    have h1 : α + α₁ ≤ Real.log (1 + r) / (K + 1) := hsmall.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : K * (α + α₁) ≤ Real.log (1 + r) := by nlinarith
    have := Real.exp_le_exp.2 h2
    rw [Real.exp_log (by linarith)] at this
    linarith
  have hagree := agreeCone_inBall_of_loopsIn (r := r) (J := n + 1) (by omega)
    (isBlockClosed_sitesWithBlocksIn S Q (n + 1)) fun l hl κ z hz hz' ↦
      (hloops S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ (hsmall.le.trans (min_le_left _ _)) hSW l
        (by omega) κ z hz.2 hz'.2).mono fun W hW ↦ hW.trans hr'
  exact (hagree.Mpow_eq n (by omega) (μ, y) ⟨⟨hn, hy⟩, ⟨hn, hy'⟩⟩).symm

end RetainedUnit

end CoreLean
