module

public import CoreLean.RelativeAverageCoreAnalytic
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.AverageSquare
public import CoreLean.WilsonLoop.Core.AxialLift
public import CoreLean.WilsonLoop.Core.FaceAverage
public import CoreLean.WilsonLoop.Core.MeanTransportNearOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NearIdentity
public import CoreLean.WilsonLoop.Lattice.Form1CutOff

/-!
# Correcting the straight transpose on crossing bonds

For consecutive lattices of spacings `a` and `La`, let `T` be the transpose of the straight
average. On a bond leaving a block all `L` backward shifts read the same coarse bond. Hence
`Q₁ 1_F T` acts separately on each coarse bond. Inverting these matrix maps corrects the
defect of `Q₁ T` without inverting a lattice operator.

## Main definitions and statements

* `straightStepT_apply` gives the inverse transports in the transpose.
* `Qstep_crossMask_straightStepT` identifies the diagonal blocks `faceN`.
* `exists_norm_faceN_sub_le` estimates them in the gauge of the cube.
* `straightLift_mem_of_local`: the lift preserves the subspaces which are stable under the
  transports, the averages and the inverse blocks.
* `exists_straightLift_mem_lieC` gives local preservation of the complexified Lie algebra.
* `Qstep_straightLift_eq` and `Qstep_straightLift_top` are the local and torus right inverses.

## Implementation notes

We work on all complex matrices and verify preservation of the complexified Lie algebra.
The bound `4h + 4 ≤ nn h m k j` excludes a reverse crossing in the box of a bond. Only
the retained bonds need invertible blocks. We use `Ring.inverse` also on the discarded
bonds, where its argument in the correction is zero.

## References

* Supplement, `def:two-local-sequences`, `lem:average-square`, `lem:form-lift`(i), (ii), (iv).
* Core, `eq:straight-average`, `eq:pairing`, `prop:relative-average`(i), (v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo
  RegularAverages RetainedUnit BlockHolonomies LatticeKappa

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-! ### The straight average and its transpose -/

/-- Core, `eq:straight-average`, in the units of the two lattices. -/
def straightStep (V : Config N Fine) : Form1 N Fine →ₗ[ℂ] Form1 N Coarse :=
  LinearMap.pi fun μ ↦ LinearMap.pi fun y ↦
    Lc⁻¹ • (Q0L V (up h m k j y) μ h).toLinearMap

@[simp]
theorem straightStep_apply (V : Config N Fine) (B : Form1 N Fine) (μ : Fin 4) (y : Site Coarse) :
    straightStep V B μ y = Lc⁻¹ • Q0L V (up h m k j y) μ h B := rfl

/-- The transpose `𝒯` of Supplement `lem:form-lift`, with weights `1` and `L⁴`. -/
def straightStepT (V : Config N Fine) : Form1 N Coarse →ₗ[ℂ] Form1 N Fine :=
  stepTranspose Lc (straightStep V)

variable (V : Config N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1)))

/-- The defining pairing identity at every spacing (Supplement, `def:two-local-sequences`). -/
theorem pairForm1_straightStepT (a : ℂ) (Z : Form1 N Coarse) (B : Form1 N Fine) :
    pairForm1 a (straightStepT V Z) B = pairForm1 (a * Lc) Z (straightStep V B) :=
  pairForm1_stepTranspose _ _ a Z B

/-- The inverse transports from the source block of the line starting at `z` to
its `t`-th bond, averaged over the paths (Supplement, proof of `lem:average-square`). -/
def lineBack (hj : j < k) (z : Site Fine) (t : ℕ) : Mat →L[ℂ] Mat :=
  let x := ((Equiv.ofBijective _ (blockDec_bijective h m k j hj)).symm z).2
  (nG h x : ℂ)⁻¹ • ∑ Γ : Ords (offP h x),
    AdL (V.hol (pathGb (up h m k j (blockIndex hj z)) μ h x Γ t))⁻¹

/-- The path formula in block coordinates (Supplement, proof of `lem:average-square`). -/
theorem lineBack_ofs (hj : j < k) (x : Pts h) (t : ℕ) (W : Mat) :
    lineBack V μ hj (ofs (up h m k j y) (offP h x)) t W =
      (nG h x : ℂ)⁻¹ • ∑ Γ : Ords (offP h x),
        Ad (V.hol (pathGb (up h m k j y) μ h x Γ t))⁻¹ W := by
  have e := (Equiv.ofBijective _ (blockDec_bijective h m k j hj)).symm_apply_apply (y, x)
  simp only [lineBack, blockIndex, Equiv.ofBijective_apply] at e ⊢
  rw [e]
  simp only [_root_.smul_apply, sum_apply, AdL_apply]

/-- The transports back from a line read the gauge field on the box of its coarse bond only
(Core, `eq:straight-average`). -/
theorem lineBack_congr (hj : j < k) {V V' : Config N Fine} {μ : Fin 4} {z : Site Fine} {t : ℕ}
    (ht : t ≤ 2 * h + 1)
    (hV : ∀ ν s, BoxBond (up h m k j (blockIndex hj z)) h μ ν s → V ν s = V' ν s) :
    lineBack V μ hj z t = lineBack V' μ hj z t := by
  refine ContinuousLinearMap.ext fun W ↦ ?_
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj z
  rw [hx, lineBack_ofs, lineBack_ofs]
  congr 1
  refine sum_congr rfl fun Γ _ ↦ ?_
  rw [StraightExtension.hol_congr_of (U := V) (U' := V') _ fun b hb ↦ ?_]
  have hp := pathGb_in (four_mul_add_two_le_nn h m k j hj) _ μ x Γ ht b hb
  exact val_eq_of_pos (S := InBoxB _ h μ) (fun ν s h₁ h₂ ↦ hV ν s ⟨h₁, h₂⟩) b hp.1 hp.2

/-- Testing Core `eq:straight-average` at one bond cancels the transverse weight `L⁴`. -/
private theorem straightStep_single_trace (hj : j < k) (s : Site Fine) (X W : Mat) :
    Lc ^ 4 * ntr (straightStep V (single1 μ s X) μ y * W) =
      Lc⁻¹ * ∑ x : Pts h, ∑ t ∈ range (2 * h + 1),
        if ofs (up h m k j y) (offP h x) + t • unit _ μ = s then
          ntr (X * lineBack V μ hj (ofs (up h m k j y) (offP h x)) t W) else 0 := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [straightStep_apply]
  simp only [Q0L, _root_.smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, AdL_apply, evalL_apply, smul_mul_assoc, ntr_smul]
  rw [mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero 4 hL), sum_mul, ntr_sum]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [smul_mul_assoc, ntr_smul, sum_mul, ntr_sum]
  simp only [sum_mul, ntr_sum, single1, Pi.single_eq_same, Pi.single_apply, ntr_Ad_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [lineBack_ofs]
  split_ifs
  · simp only [mul_smul_comm, ntr_smul, mul_sum, ntr_sum]
  · simp [ntr]

/-- The straight transpose reads the `L` lines through a bond, one per backward shift
(Supplement, proof of `lem:average-square`). -/
theorem straightStepT_apply (hj : j < k) (Z : Form1 N Coarse) (s : Site Fine) :
    straightStepT V Z μ s = Lc⁻¹ • ∑ t ∈ range (2 * h + 1),
      lineBack V μ hj (s - t • unit _ μ) t (Z μ (blockIndex hj (s - t • unit _ μ))) := by
  refine stepTranspose_apply_of_lines hj (straightStep V) Z μ s
    (fun z t ↦ lineBack V μ hj z t (Z μ (blockIndex hj z))) ?_ ?_
  · intro X ν hν w
    simp [Q0L, sum_apply, single1, hν, Ad]
  · intro X w
    simp only [straightStep_single_trace V μ w hj, blockIndex_ofs]

/-- The straight transpose preserves the forms with values in a subspace `S` which is stable under
the transports. Only the boxes of nonzero data are read (Supplement, `lem:form-lift`(ii)). -/
theorem straightStepT_mem_of_local (hj : j < k) {S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}
    {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ} (hH : ∀ g ∈ H, ∀ X ∈ S, Ad g X ∈ S)
    {Z : Form1 N Coarse} (hZ : ∀ ν z, Z ν z ∈ S)
    (hV : ∀ κ w, Z κ w ≠ 0 → ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ H)
    (ν : Fin 4) (z : Site Fine) : straightStepT V Z ν z ∈ S := by
  rw [straightStepT_apply V ν hj]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht ↦ ?_)
  by_cases he : Z ν (blockIndex hj (z - t • unit _ ν)) = 0
  · rw [he, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (z - t • unit _ ν)
  rw [hx, lineBack_ofs, blockIndex_ofs]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Γ _ ↦ ?_)
  refine hH _ (H.inv_mem ?_) _ (hZ _ _)
  exact Config.hol_mem_subgroup (S := InBoxB _ h ν)
    (fun κ w ha hb ↦ hV _ _ he κ w ⟨ha, hb⟩)
    (pathGb_in (four_mul_add_two_le_nn h m k j hj) _ ν x Γ (mem_range.1 ht).le)

/-- Only boxes of nonzero data need group-valued transports
(Supplement, `lem:form-lift`(ii)). -/
theorem straightStepT_mem_lieC_of_local (hj : j < k) {G : GaugeGroup N} (hG : G.LieInput)
    {Z : Form1 N Coarse} (hZ : ∀ ν z, Z ν z ∈ G.lieC)
    (hV : ∀ κ w, Z κ w ≠ 0 → ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ G.carrier)
    (ν : Fin 4) (z : Site Fine) : straightStepT V Z ν z ∈ G.lieC :=
  straightStepT_mem_of_local V hj (S := G.lieCSubmodule hG)
    (fun _ hg _ hX ↦ Ad_mem_lieC_of_mem G hg hX) hZ hV ν z

/-- The straight transpose preserves forms with values in the complexified Lie algebra
(Supplement, `lem:form-lift`(ii)). -/
theorem straightStepT_mem_lieC (hj : j < k) {G : GaugeGroup N} (hG : G.LieInput)
    (hV : IsGField G V) {Z : Form1 N Coarse} (hZ : ∀ ν z, Z ν z ∈ G.lieC)
    (ν : Fin 4) (z : Site Fine) : straightStepT V Z ν z ∈ G.lieC :=
  straightStepT_mem_lieC_of_local V hj hG hZ (fun _ _ _ ρ w _ ↦ hV ρ w) ν z

/-! ### Positive crossings -/

/-- The extra step of a shared positive scale has room for the two blocks even for
`m = 0` (Supplement, `def:two-local-sequences`, `lem:form-lift`(i)). -/
theorem four_mul_add_four_le_nn_of_two_le (hh : 1 ≤ h) (hm : 2 ≤ m + (k - j)) :
    4 * h + 4 ≤ Fine := by
  rw [nn, show m + (k - j) = (m + (k - j) - 1) + (1 - 0) by omega]
  exact four_mul_add_four_le_nn (m := m + (k - j) - 1) hh (by omega) (by norm_num : 0 < 1)

/-- The set `F` of Supplement `lem:form-lift`. -/
def CrossesBlock (hj : j < k) (μ : Fin 4) (s : Site Fine) : Prop :=
  blockIndex hj (s + unit _ μ) ≠ blockIndex hj s

/-- Multiplication by `1_F` (Supplement, `lem:form-lift`). -/
def crossMask (hj : j < k) : Module.End ℂ (Form1 N Fine) where
  toFun := Form1.cutOff (CrossesBlock hj)
  map_add' A B := by
    funext ν z
    simp [Form1.cutOff, ite_add_ite]
  map_smul' c A := by
    funext ν z
    simp [Form1.cutOff, smul_ite]

theorem crossMask_apply (hj : j < k) (B : Form1 N Fine) (ν : Fin 4) (z : Site Fine) :
    crossMask hj B ν z = Form1.cutOff (CrossesBlock hj) B ν z := rfl

variable {μ y} {s : Site (nn h m k j)}

/-- Only the forward face crosses inside a two-block box (Supplement, `lem:form-lift`(i)). -/
theorem crossesBlock_iff (hj : j < k) (hn : 4 * h + 4 ≤ Fine) {ν : Fin 4}
    (hb : BoxBond (up h m k j y) h μ ν s) :
    CrossesBlock hj ν s ↔ Bm (up h m k j y) h s ∧ Bp (up h m k j y) h μ (s + unit _ ν) := by
  unfold CrossesBlock
  constructor
  · intro hne
    rcases hb with ⟨ha | ha, hb | hb⟩
    · exact (hne ((blockIndex_of_bm hj hb).trans (blockIndex_of_bm hj ha).symm)).elim
    · exact ⟨ha, hb⟩
    · exact (not_bm_add_unit_of_bp hn ha ν hb).elim
    · exact (hne ((blockIndex_of_bp hj hb).trans (blockIndex_of_bp hj ha).symm)).elim
  · rintro ⟨ha, hb⟩
    rw [blockIndex_of_bp hj hb, blockIndex_of_bm hj ha]
    exact add_unit_ne (two_le_nn h m k (j + 1)) _ _

/-- Every backward shift of a crossing starts in its source block
(Supplement, `lem:form-lift`(i)). -/
theorem blockIndex_sub_of_crossing (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (hs : CrossesBlock hj μ s) {t : ℕ} (ht : t < 2 * h + 1) :
    blockIndex hj (s - t • unit _ μ) = blockIndex hj s := by
  have hb := ((crossesBlock_iff hj hn (boxBond_blockIndex_sub hj μ s ht)).1 hs).1
  exact (blockIndex_of_bm hj hb).symm

/-- A line leaves the block exactly once, at its last layer (Supplement, `lem:form-lift`(i)). -/
theorem crossesBlock_line_iff (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (μ : Fin 4)
    (y : Site Coarse) (x : Pts h) {t : ℕ} (ht : t < 2 * h + 1) :
    CrossesBlock hj μ (ofs (up h m k j y) (offP h x) + t • unit _ μ) ↔
      t = 2 * h - (x μ : ℕ) := by
  have hb := eval_box (by omega : 4 * h + 2 ≤ Fine) (up h m k j y) μ x ht
  have hrep : rep (up h m k j y) h (ofs (up h m k j y) (offP h x) + t • unit _ μ) μ =
      (x μ : ℤ) - h + t := by
    rw [← natCast_zsmul, ← ofs_add_single, rep_ofs, Pi.add_apply, Pi.single_eq_same]
    · rfl
    intro σ
    have := offP_inM h x σ
    simp only [Pi.add_apply, Pi.single_apply]
    split <;> omega
  have hnext := congrFun (StraightExtension.rep_succ hn (line_mem_box hj y μ x ht) μ) μ
  rw [Pi.add_apply, Pi.single_eq_same, hrep] at hnext
  have hx := (x μ).isLt
  rw [crossesBlock_iff hj hn hb]
  constructor
  · rintro ⟨hm, hp⟩
    have hmin := (hm μ).2
    have hplus := ((hp μ).2 rfl).1
    omega
  · intro e
    exact ⟨hb.1.resolve_right fun hp ↦ by have := ((hp μ).2 rfl).1; omega,
      hb.2.resolve_left fun hm ↦ by have := (hm μ).2; omega⟩

/-- The mean `τ_b` of inverse transports (Supplement, `lem:form-lift`(i)). -/
def faceTransport (hj : j < k) (μ : Fin 4) (s : Site Fine) : Mat →L[ℂ] Mat :=
  Lc⁻¹ • ∑ t ∈ range (2 * h + 1), lineBack V μ hj (s - t • unit _ μ) t

/-- At a crossing `𝒯` acts on just one datum (Supplement, `lem:form-lift`(i)). -/
theorem straightStepT_of_crossing (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (hs : CrossesBlock hj μ s) (Z : Form1 N Coarse) :
    straightStepT V Z μ s = faceTransport V hj μ s (Z μ (blockIndex hj s)) := by
  rw [straightStepT_apply V μ hj, faceTransport, _root_.smul_apply, _root_.sum_apply]
  congr 1
  exact sum_congr rfl fun t ht ↦ by rw [blockIndex_sub_of_crossing hj hn hs (mem_range.1 ht)]

variable (μ y)

/-- The diagonal block `N_c` of Supplement `lem:form-lift`(i), evaluated on constant data. -/
def faceN (hj : j < k) : Mat →L[ℂ] Mat :=
  (Qlin V (up h m k j y) μ h).comp
    ((crossMask hj ∘ₗ straightStepT V ∘ₗ
      LinearMap.pi fun _ ↦ LinearMap.pi fun _ ↦ LinearMap.id).toContinuousLinearMap)

theorem faceN_apply (hj : j < k) (W : Mat) :
    faceN V μ y hj W =
      Qlin V (up h m k j y) μ h (crossMask hj (straightStepT V (fun _ _ ↦ W))) := rfl

/-- On a box the masked transpose is the one-face form of Supplement `lem:form-lift`(i). -/
theorem crossMask_straightStepT_box (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (Z : Form1 N Coarse) {ν : Fin 4} {z : Site Fine}
    (hz : BoxBond (up h m k j y) h μ ν z) :
    crossMask hj (straightStepT V Z) ν z =
      faceTransport V hj ν z (crossForm (up h m k j y) μ h (Z μ y) ν z) := by
  classical
  rw [crossMask_apply, crossForm]
  split_ifs with hcross
  · have hc := (crossesBlock_iff hj hn hz).2 hcross
    obtain rfl := eq_of_bm_of_bp hn hcross.1 hcross.2
    rw [Form1.cutOff_apply_of_mem hc, straightStepT_of_crossing V hj hn hc,
      blockIndex_of_bm hj hcross.1]
  · rw [map_zero]
    exact Form1.cutOff_apply_of_notMem (mt (crossesBlock_iff hj hn hz).1 hcross)

/-- The crossing part of the transpose gives a bondwise operator after averaging
(Supplement, `lem:form-lift`(i)). -/
theorem Qstep_crossMask_straightStepT (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (Z : Form1 N Coarse) :
    Qstep h m k j V (crossMask hj (straightStepT V Z)) μ y = faceN V μ y hj (Z μ y) := by
  rw [Qstep_apply, faceN_apply]
  refine Qlin_box' V (by omega) fun ν z hz ↦ ?_
  rw [crossMask_straightStepT_box V μ y hj hn Z hz,
    crossMask_straightStepT_box V μ y hj hn _ hz]

/-- The diagonal block reads the gauge field on its two blocks only
(Supplement, `lem:form-lift`(i)). -/
theorem faceN_congr (hj : j < k) (hn : 4 * h + 4 ≤ Fine) {V' : Config N Fine}
    (hV : ∀ ν z, BoxBond (up h m k j y) h μ ν z → V ν z = V' ν z) :
    faceN V μ y hj = faceN V' μ y hj := by
  refine ContinuousLinearMap.ext fun W ↦ ?_
  rw [faceN_apply, faceN_apply]
  refine Qlin_congr (by omega) hV fun ν z hz ↦ ?_
  by_cases hc : CrossesBlock hj ν z
  · obtain ⟨ha, hb⟩ := (crossesBlock_iff hj hn hz).1 hc
    obtain rfl := eq_of_bm_of_bp hn ha hb
    simp only [crossMask_apply, Form1.cutOff_apply_of_mem hc,
      straightStepT_apply _ ν hj]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    rw [lineBack_congr hj (mem_range.1 ht).le]
    rwa [blockIndex_sub_of_crossing hj hn hc (mem_range.1 ht), blockIndex_of_bm hj ha]
  · exact (Form1.cutOff_apply_of_notMem hc).trans (Form1.cutOff_apply_of_notMem hc).symm

/-- Core `prop:relative-average`(v) on all the coarse bonds. -/
theorem straightStep_one :
    straightStep (1 : Config N Fine) = Qstep h m k j 1 := by
  refine LinearMap.ext fun B ↦ funext fun ν ↦ funext fun z ↦ ?_
  change Lc⁻¹ • Q0L oneC (up h m k j z) ν h B = Qlin oneC (up h m k j z) ν h B
  rw [Q0L_oneC, ← Qlin_oneC, _root_.smul_apply, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]

/-- At the trivial configuration the two transposes coincide
(Supplement, `lem:average-square`). -/
theorem straightStepT_one :
    straightStepT (1 : Config N Fine) = QstepT h m k j 1 := by
  rw [straightStepT, straightStep_one]
  rfl

/-- The masked average at the identity is `L⁻¹` times the mean over the `L³` face bonds
(Supplement, `lem:form-lift`(i) and `lem:divergence-relations`). -/
theorem Qstep_one_crossMask (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (B : Form1 N Fine) :
    Lc • Qstep h m k j 1 (crossMask hj B) μ y = faceAverage h m k j 1 B μ y := by
  rw [Qstep_one_apply_sum, faceAverage_one_eq_sum, sum_product, sum_product,
    smul_comm Lc, smul_sum]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  set i := 2 * h - (x μ : ℕ)
  have hi : i < 2 * h + 1 := by omega
  dsimp only
  rw [sum_eq_single_of_mem i (mem_range.2 hi), sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℂ (M := Mat)]
  · congr 1
    exact Form1.cutOff_apply_of_mem ((crossesBlock_line_iff hj hn μ y x hi).2 rfl)
  · exact fun t ht ht' ↦ Form1.cutOff_apply_of_notMem
      (mt (crossesBlock_line_iff hj hn μ y x (mem_range.1 ht)).1 ht')

/-- At the identity the `L³` transverse bonds contribute exactly `1/L` in total
(Supplement, `lem:form-lift`(i)). -/
theorem faceN_one (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (W : Mat) :
    Lc • faceN (1 : Config N Fine) μ y hj W = W := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [faceN_apply, ← Qstep_apply, Qstep_one_crossMask μ y hj hn, straightStepT_one,
    faceAverage_one_eq_sum]
  simp only [QstepT_one_apply hj, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hL, card_product, card_univ]
  rw [show Fintype.card (Pts h) * (2 * h + 1) = (2 * h + 1) ^ 5 by simp [Pts, pow_succ],
    inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

/-! ### The norm of a diagonal block -/

/-- In the cube gauge each path transport costs at most `8Lα` (Supplement,
proofs of `lem:average-square` and `lem:form-lift`(i)). -/
theorem norm_hol_pathGb_sub_one_le (hj : j < k) {α : ℝ} (hα : 0 ≤ α)
    (ha : 2 ^ 10 * Lr h * α ≤ 1)
    (hA : ∀ ν z, BoxBond (up h m k j y) h μ ν z →
      ∃ A : Mat, V ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α)
    (x : Pts h) (Γ : Ords (offP h x)) {t : ℕ} (ht : t < 2 * h + 1) :
    ‖(V.hol (pathGb (up h m k j y) μ h x Γ t) : Mat) - 1‖ ≤ 8 * Lr h * α := by
  have hlen : (pathGb (up h m k j y) μ h x Γ t).length ≤ 4 * (2 * h + 1) := by
    rw [pathGb, List.length_append, length_seg]
    have := length_stairG h (up h m k j y) x Γ
    omega
  have hle : ((pathGb (up h m k j y) μ h x Γ t).length : ℝ) * α ≤ 4 * Lr h * α :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hα
  have hh := Config.norm_hol_sub_one_le_exp (U := V)
    (S := InBoxB (up h m k j y) h μ) (a := α) (fun ν z hz hz' ↦ by
      obtain ⟨A, e, he⟩ := hA ν z ⟨hz, hz'⟩
      rw [e]
      have he' : Real.exp ‖Complex.I • A‖ - 1 ≤ Real.exp α - 1 := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact sub_le_sub_right (Real.exp_le_exp.2 he) 1
      exact (norm_expU_sub_one_le (Complex.I • A)).imp (·.trans he') (·.trans he'))
    (pathGb_in (four_mul_add_two_le_nn h m k j hj) _ μ x Γ ht.le)
  refine hh.trans ((sub_le_sub_right (Real.exp_le_exp.2 hle) 1).trans ?_)
  exact (exp_sub_one_le_two_mul' (by have := Lr_pos h; positivity) (by linarith)).trans_eq
    (by ring)

/-- Local unitarity suffices along each path in the straight average
(Core, `eq:straight-average`). -/
theorem isU_hol_pathGb (hj : j < k) (μ : Fin 4) (y : Site Coarse)
    (hV : ∀ ρ z, BoxBond (up h m k j y) h μ ρ z → IsU (V ρ z))
    (x : Pts h) (Γ : Ords (offP h x)) {t : ℕ} (ht : t < 2 * h + 1) :
    IsU (V.hol (pathGb (up h m k j y) μ h x Γ t)) := by
  let K : Subgroup Matˣ :=
    { carrier := {g | IsU g}
      mul_mem' := IsU.mul
      one_mem' := IsU.one
      inv_mem' := IsU.inv }
  exact Config.hol_mem_subgroup (U := V) (K := K) (S := InBoxB _ h μ)
    (fun ρ z a b ↦ hV ρ z ⟨a, b⟩)
    (pathGb_in (four_mul_add_two_le_nn h m k j hj) _ μ x Γ ht.le)

/-- The error in one inverse line transport (Supplement, `eq:lift-defect`). -/
theorem norm_lineBack_sub_le (hj : j < k) (μ : Fin 4) (z : Site Fine)
    {α : ℝ} (hα : 0 ≤ α) (ha : 2 ^ 10 * Lr h * α ≤ 1)
    (hV : ∀ ρ w, BoxBond (up h m k j (blockIndex hj z)) h μ ρ w → IsU (V ρ w))
    (hA : ∀ ρ w, BoxBond (up h m k j (blockIndex hj z)) h μ ρ w →
      ∃ A : Mat, V ρ w = expU (Complex.I • A) ∧ ‖A‖ ≤ α)
    {t : ℕ} (ht : t < 2 * h + 1) (W : Mat) :
    ‖lineBack V μ hj z t W - W‖ ≤ 16 * Lr h * α * ‖W‖ := by
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj z
  rw [hx, lineBack_ofs]
  refine norm_inv_smul_sum_sub_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
  have hu := isU_hol_pathGb V hj μ _ hV x Γ ht
  have hh := norm_hol_pathGb_sub_one_le V μ _ hj hα ha hA x Γ ht
  refine (WilsonLoop.norm_Ad_sub_le_of_isU hu.inv W).trans ?_
  rw [norm_inv_sub_one' hu]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The straight transpose is a mean of isometries (Supplement, `lem:average-square`).
Only the coarse bonds reading the given fine bond enter the bound. -/
theorem norm_straightStepT_apply_le (hj : j < k)
    {X : Form1 N Coarse} (ν : Fin 4) (s : Site Fine) {M : ℝ}
    (hV : ∀ y, BoxBond (up h m k j y) h ν ν s →
      ∀ ρ z, BoxBond (up h m k j y) h ν ρ z → IsU (V ρ z))
    (hX : ∀ y, BoxBond (up h m k j y) h ν ν s → ‖X ν y‖ ≤ M) :
    ‖straightStepT V X ν s‖ ≤ M := by
  rw [straightStepT_apply V ν hj]
  refine norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
  have hb := boxBond_blockIndex_sub hj ν s (mem_range.mp ht)
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ ν)
  rw [hx, lineBack_ofs, blockIndex_ofs]
  refine norm_inv_smul_sum_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
  rw [SupportCont.opNorm_Ad_unitary (isU_hol_pathGb V hj ν _ (hV _ hb) x Γ
    (mem_range.mp ht)).inv]
  exact hX _ hb

/-- The masked straight product is a mean of products of two transports
(Supplement, `lem:form-lift`(i)). -/
private theorem norm_Q0L_crossMask_sub_le (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (hV : V.IsGaugeField) {α : ℝ} (hα : 0 ≤ α) (ha : 2 ^ 10 * Lr h * α ≤ 1)
    (hA : ∀ ν z, BoxBond (up h m k j y) h μ ν z →
      ∃ A : Mat, V ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α) (W : Mat) :
    ‖Q0L V (up h m k j y) μ h (crossMask hj (straightStepT V (fun _ _ ↦ W))) - W‖ ≤
      32 * Lr h * α * ‖W‖ := by
  have hh := norm_hol_pathGb_sub_one_le V μ y hj hα ha hA
  have hb (z : Site Fine) (t : ℕ) (ht : t < 2 * h + 1) (hz : blockIndex hj z = y) :
      ‖lineBack V μ hj z t W - W‖ ≤ 16 * Lr h * α * ‖W‖ := by
    refine norm_lineBack_sub_le V hj μ z hα ha (fun ρ w _ ↦ hV ρ w) ?_ ht W
    rw [hz]
    exact hA
  simp only [Q0L, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, AdL_apply,
    evalL_apply, ← Nat.cast_pow]
  refine norm_inv_smul_sum_sub_le (by positivity) (by simp [Pts]) fun x _ ↦ ?_
  refine norm_inv_smul_sum_sub_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
  set i := 2 * h - (x μ : ℕ)
  have hi : i < 2 * h + 1 := by omega
  have hc := (crossesBlock_line_iff hj hn μ y x hi).2 rfl
  rw [sum_eq_single_of_mem i (mem_range.2 hi)]
  · set s := ofs (up h m k j y) (offP h x) + i • unit _ μ
    have hs : blockIndex hj s = y := by
      rw [← blockIndex_sub_of_crossing hj hn hc hi, add_sub_cancel_right, blockIndex_ofs]
    have hT : ‖straightStepT V (fun _ _ ↦ W) μ s - W‖ ≤ 16 * Lr h * α * ‖W‖ := by
      rw [straightStepT_apply V μ hj]
      exact norm_inv_smul_sum_sub_le (Nat.succ_pos _) (card_range _) fun t ht ↦
        hb _ t (mem_range.1 ht) ((blockIndex_sub_of_crossing hj hn hc (mem_range.1 ht)).trans hs)
    have he : crossMask hj (straightStepT V (fun _ _ ↦ W)) μ s =
        straightStepT V (fun _ _ ↦ W) μ s := Form1.cutOff_apply_of_mem hc
    rw [he]
    set g := V.hol (pathGb (up h m k j y) μ h x Γ i)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad g W) W).trans ?_
    rw [← Ad_sub, SupportCont.opNorm_Ad_unitary (hol_isU hV _)]
    have hg := (WilsonLoop.norm_Ad_sub_le_of_isU (hol_isU hV _) W).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh x Γ hi) (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg W))
    linarith only [hT, hg]
  · intro t ht hne
    have hc' := mt (crossesBlock_line_iff hj hn μ y x (mem_range.1 ht)).1 hne
    simp only [crossMask_apply, Form1.cutOff_apply_of_notMem hc']
    simp [Ad]

/-- Supplement `lem:form-lift`(i) in the cube gauge. The first constant of the uniform
Core box estimate controls `L(Q₁ - Q_st)`, so we divide it by `L` for the paper's `C₁`.
Both smallness conditions concern just the two blocks of the given bond. -/
theorem exists_norm_faceN_sub_le (N h : ℕ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1))) {α ω : ℝ},
      (∀ ν z, BoxBond (up h m k j y) h μ ν z → IsU (V ν z)) →
      0 ≤ α → 0 ≤ ω → ω ≤ c → 2 ^ 10 * Lr h * α ≤ 1 → 2 ^ 6 * Lr h * C₁ * ω ≤ 1 →
      (∀ ν z, BoxBond (up h m k j y) h μ ν z →
        ∃ A : Matrix (Fin N) (Fin N) ℂ, V ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α) →
      (∀ ρ ν z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ μ)) ρ ν z →
        hs ((plaq V ρ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ω) →
      ‖((2 * h + 1 : ℕ) : ℂ) • faceN V μ y hj - 1‖ ≤ 32 * Lr h * α + Lr h * C₁ * ω ∧
        32 * Lr h * α + Lr h * C₁ * ω ≤ 1 / 8 := by
  classical
  obtain ⟨c, C, _, _, _, hc, hC, -, -, -, hbox⟩ := relative_average_box_uniform (N := N) h
  have hL := Lr_pos h
  refine ⟨c, C / Lr h, hc, by positivity, ?_⟩
  intro m k j hj hn U μ y α ω hU hα hω hωc ha hsmall hA hPU
  obtain ⟨V, hUV, hV, hP⟩ := exists_config_eq_on_boxBond (by omega) IsU.one hU hPU
  rw [faceN_congr U μ y hj hn hUV]
  have hA' (ν z) (hz : BoxBond (up h m k j y) h μ ν z) :
      ∃ A : Matrix (Fin N) (Fin N) ℂ, V ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α := by
    rw [← hUV ν z hz]
    exact hA ν z hz
  refine ⟨?_, by linarith⟩
  rw [mul_div_cancel₀ _ hL.ne']
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦ ?_
  set B := crossMask hj (straightStepT V (fun _ _ ↦ W))
  have hB : ‖B‖ ≤ ‖W‖ := by
    refine Form1.norm_cutOff_le (norm_nonneg W) fun ν z _ ↦ ?_
    exact norm_straightStepT_apply_le V hj ν z (fun _ _ ρ w _ ↦ hV ρ w) (fun _ _ ↦ le_rfl)
  have hE := (hbox μ V hV hn (up h m k j y) ω 0 hω le_rfl hωc hc.le hP 0
    (fun _ _ _ ↦ by simp) B).1
  rw [RelativeAverage.moveC_zero, add_zero] at hE
  change ‖((2 * h + 1 : ℕ) : ℂ) • Qlin V (up h m k j y) μ h B - W‖ ≤ _
  rw [add_mul, add_comm (_ * ‖W‖)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q0L V (up h m k j y) μ h B) W).trans
    (add_le_add (hE.trans (mul_le_mul_of_nonneg_left ((norm_restrictF_le _ _).trans hB)
      (by positivity))) (norm_Q0L_crossMask_sub_le V μ y hj hn hV hα ha hA' W))

/-- The diagonal block restricts to the complexified Lie algebra under the local ray
condition of Core `prop:relative-average` (Supplement, `lem:form-lift`(i)). -/
theorem faceN_mem_lieC (hj : j < k) {G : GaugeGroup N} (hG : G.LieInput)
    (hV : IsGField G V) (hr : LocalLevels.RayAt G V (up h m k j y) μ h)
    {W : Mat} (hW : W ∈ G.lieC) : faceN V μ y hj W ∈ G.lieC := by
  change Qlin V (up h m k j y) μ h (Form1.cutOff (CrossesBlock hj)
    (straightStepT V (fun _ _ ↦ W))) ∈ G.lieC
  exact LocalLevels.Qlin_mem_at hG hr (Form1.cutOff_apply_mem (S := G.lieC)
    (G.lieCSubmodule hG).zero_mem fun ν z _ ↦
      straightStepT_mem_lieC V hj hG hV (fun _ _ ↦ hW) ν z)

/-- The chart along rays and the diagonal action from small plaquettes (Supplement,
`lem:form-lift`(i)). Both conclusions concern the original configuration. -/
theorem exists_rayAt_faceN_mem_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (μ : Fin 4) :
    ∃ c > 0, ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (y : Site (nn h m k (j + 1))),
      (∀ ν z, BoxBond (up h m k j y) h μ ν z → V ν z ∈ G.carrier) →
      (∀ ρ ν z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ μ)) ρ ν z →
        hs ((plaq V ρ ν z : Mat) - 1) ≤ c) →
      LocalLevels.RayAt G V (up h m k j y) μ h ∧
        ∀ W ∈ G.lieC, faceN V μ y hj W ∈ G.lieC := by
  obtain ⟨c, hc, hr⟩ := rayAt_of_regular G hGc h μ
  refine ⟨c, hc, ?_⟩
  intro m k j hj hn V y hV hP
  obtain ⟨U, he, hU, hP'⟩ := exists_config_eq_on_boxBond (by omega) (p := (· ∈ G.carrier))
    G.carrier.one_mem hV hP
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  have hzero : ∀ ν z, (0 : Form1 N (nn h m k j)) ν z ∈ G.lieC :=
    fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
  have hray := hr U hU hn _ c 0 hc.le le_rfl le_rfl hc.le hP' 0 hzero (fun _ _ _ ↦ by simp)
  rw [RelativeAverage.moveC_zero] at hray
  refine ⟨hray V (fun ν z ha hb ↦ he ν z ⟨ha, hb⟩), ?_⟩
  rw [faceN_congr V μ y hj hn he]
  exact fun _ hW ↦ faceN_mem_lieC U μ y hj hG hU (hray U fun _ _ _ _ ↦ rfl) hW

/-- Local small plaquettes suffice for preservation of `𝔤ᶜ` by `N_c`
(Supplement, `lem:form-lift`(i), Core, `prop:relative-average`). -/
theorem exists_faceN_mem_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (μ : Fin 4) :
    ∃ c > 0, ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (y : Site (nn h m k (j + 1))),
      (∀ ν z, BoxBond (up h m k j y) h μ ν z → V ν z ∈ G.carrier) →
      (∀ ρ ν z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ μ)) ρ ν z →
        hs ((plaq V ρ ν z : Mat) - 1) ≤ c) →
      ∀ W ∈ G.lieC, faceN V μ y hj W ∈ G.lieC := by
  obtain ⟨c, hc, hmem⟩ := exists_rayAt_faceN_mem_lieC G hGc h μ
  exact ⟨c, hc, fun hj hn V y hV hP ↦ (hmem hj hn V y hV hP).2⟩

/-! ### The correction on retained bonds -/

open ContinuousLinearMap

/-- `N_c⁻¹ = L (L N_c)⁻¹` (Supplement, `lem:form-lift`(i)). -/
def faceInv (hj : j < k) : Mat →L[ℂ] Mat :=
  Lc • Ring.inverse (Lc • faceN V μ y hj)

/-- The inverse face map at the identity multiplies by the block side
(Supplement, `lem:form-lift`(i)). -/
theorem faceInv_one (μ : Fin 4) (y : Site Coarse) (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (W : Mat) : faceInv (1 : Config N Fine) μ y hj W = Lc • W := by
  have hN : Lc • faceN (1 : Config N Fine) μ y hj = 1 :=
    ContinuousLinearMap.ext (faceN_one μ y hj hn)
  rw [faceInv, hN, Ring.inverse_one, _root_.smul_apply, one_apply_eq_self]

private theorem norm_faceN_apply_sub_le {hj : j < k}
    (hN : ‖Lc • faceN V μ y hj - 1‖ ≤ 1 / 8) (W : Mat) :
    ‖(Lc • faceN V μ y hj) W - W‖ ≤ 1 / 8 * ‖W‖ := by
  exact (Lc • faceN V μ y hj - 1).le_of_opNorm_le hN W

/-- The inverse bound of Supplement `lem:form-lift`(i). -/
theorem norm_faceInv_le {hj : j < k} (hN : ‖Lc • faceN V μ y hj - 1‖ ≤ 1 / 8)
    (W : Mat) : ‖faceInv V μ y hj W‖ ≤ 2 * Lr h * ‖W‖ := by
  have hI := mul_norm_ringInverse_apply_le (by norm_num) (norm_faceN_apply_sub_le V μ y hN) W
  rw [faceInv, smul_apply, norm_smul, Complex.norm_natCast, mul_comm (2 : ℝ) (Lr h), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg W]) (Lr_pos h).le

/-- Inversion of one diagonal block (Supplement, `lem:form-lift`(i)). -/
theorem faceN_faceInv {hj : j < k} (hN : ‖Lc • faceN V μ y hj - 1‖ ≤ 1 / 8)
    (W : Mat) : faceN V μ y hj (faceInv V μ y hj W) = W := by
  rw [faceInv, smul_apply, map_smul]
  exact apply_ringInverse_apply
    (isUnit_of_norm_apply_sub_le (by norm_num) (norm_faceN_apply_sub_le V μ y hN)) W

/-- The inverse block preserves each complex subspace preserved by the block
(Supplement, `lem:form-lift`(i)). No bound of the block is needed: `Ring.inverse` vanishes at an
operator which is not invertible. -/
theorem faceInv_mem {hj : j < k} (S : Submodule ℂ Mat)
    (hS : ∀ W ∈ S, faceN V μ y hj W ∈ S) {W : Mat} (hW : W ∈ S) : faceInv V μ y hj W ∈ S := by
  rw [faceInv, smul_apply]
  refine S.smul_mem _ ?_
  by_cases hu : IsUnit (Lc • faceN V μ y hj)
  · exact mapsTo_ringInverse (S := S) hu (fun X hX ↦ S.smul_mem _ (hS X hX)) hW
  · rw [Ring.inverse_non_unit _ hu]
    exact S.zero_mem

/-- The inverse block acts on the complexified Lie algebra (Supplement, `lem:form-lift`(i)). -/
theorem faceInv_mem_lieC {hj : j < k} {G : GaugeGroup N} (hG : G.LieInput)
    (hV : IsGField G V) (hr : LocalLevels.RayAt G V (up h m k j y) μ h)
    {W : Mat} (hW : W ∈ G.lieC) : faceInv V μ y hj W ∈ G.lieC :=
  faceInv_mem V μ y (G.lieCSubmodule hG)
    (fun _ hX ↦ faceN_mem_lieC V μ y hj hG hV hr hX) hW

/-- The corrected straight transpose `𝒯 - 1_F 𝒯 N⁻¹ χ_A (Q₁ 𝒯 - 1)`
(Supplement, `lem:form-lift`(ii)). -/
def straightLift (hj : j < k) (D : Site Coarse → Prop) : Form1 N Coarse →ₗ[ℂ] Form1 N Fine :=
  straightStepT V - crossMask hj ∘ₗ straightStepT V ∘ₗ
    (LinearMap.pi fun ν ↦ LinearMap.pi fun z ↦
      (faceInv V ν z hj).toLinearMap ∘ₗ (evalL ν z).toLinearMap) ∘ₗ
    (Form1.restrictOn D).toLinearMap ∘ₗ (Qstep h m k j V ∘ₗ straightStepT V - LinearMap.id)

/-- Pointwise formula for the corrected lift (Supplement, `lem:form-lift`(ii)). -/
theorem straightLift_apply (hj : j < k) (D : Site Coarse → Prop) (X : Form1 N Coarse)
    (ν : Fin 4) (s : Site Fine) :
    straightLift V hj D X ν s = straightStepT V X ν s -
      Form1.cutOff (CrossesBlock hj) (straightStepT V fun κ y ↦ faceInv V κ y hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) κ y)) ν s := rfl

/-- The corrected lift preserves the forms with values in a subspace `S` which is stable under the
transports, the averages and the inverse blocks. The conditions concern the boxes of the input and
of the retained bonds at which the defect `(Q₁ 𝒯 - 1)X` does not vanish (Supplement,
`lem:form-lift`(ii), (iv)). -/
theorem straightLift_mem_of_local (hj : j < k) {S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}
    {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ} (hH : ∀ g ∈ H, ∀ X ∈ S, Ad g X ∈ S)
    (D : Site Coarse → Prop) {X : Form1 N Coarse}
    (hQ : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → (Qstep h m k j V (straightStepT V X) - X) ν z ≠ 0 →
      ∀ B : Form1 N Fine, (∀ κ w, B κ w ∈ S) → Qlin V (up h m k j z) ν h B ∈ S)
    (hi : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → (Qstep h m k j V (straightStepT V X) - X) ν z ≠ 0 →
      ∀ W ∈ S, faceInv V ν z hj W ∈ S)
    (hX : ∀ ν z, X ν z ∈ S)
    (hV : ∀ κ w, ((κ, w) ∈ Form1.bondsIn D ∧
        (Qstep h m k j V (straightStepT V X) - X) κ w ≠ 0) ∨ X κ w ≠ 0 →
      ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ H)
    (ν : Fin 4) (z : Site Fine) : straightLift V hj D X ν z ∈ S := by
  have hT := straightStepT_mem_of_local V hj hH hX (fun κ w he ↦ hV κ w (.inr he))
  have hY (κ : Fin 4) (w : Site Coarse) :
      faceInv V κ w hj (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) κ w) ∈ S := by
    by_cases hw : (κ, w) ∈ Form1.bondsIn D
    · rw [Form1.restrictOn_apply_of_mem _ hw]
      by_cases he : (Qstep h m k j V (straightStepT V X) - X) κ w = 0
      · rw [he, map_zero]
        exact S.zero_mem
      · refine hi κ w hw he _ ?_
        rw [Pi.sub_apply, Pi.sub_apply, Qstep_apply]
        exact S.sub_mem (hQ κ w hw he _ hT) (hX κ w)
    · rw [Form1.restrictOn_apply_of_notMem _ hw, map_zero]
      exact S.zero_mem
  simp only [straightLift, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, crossMask_apply,
    LinearMap.id_apply, coe_coe]
  refine S.sub_mem (hT ν z) ?_
  refine Form1.cutOff_apply_mem (S := (S : Set Mat)) S.zero_mem
    (fun ρ w _ ↦ straightStepT_mem_of_local V hj hH hY ?_ ρ w) ν z
  intro κ x hx
  refine hV κ x (.inl (Classical.byContradiction fun hnot ↦ hx ?_))
  by_cases hw : (κ, x) ∈ Form1.bondsIn D
  · have he : (Qstep h m k j V (straightStepT V X) - X) κ x = 0 :=
      Classical.byContradiction fun he ↦ hnot ⟨hw, he⟩
    change faceInv V κ x hj
      (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) κ x) = 0
    rw [Form1.restrictOn_apply_of_mem _ hw, he, map_zero]
  · rw [Form1.restrictOn_apply_of_notMem _ hw, map_zero]

/-- Local form of Supplement `lem:form-lift`(ii). It suffices that the field takes values in
the group on the boxes of the input and of the retained bonds, and that the retained
inverse blocks act on the complexified Lie algebra. -/
theorem straightLift_mem_lieC_of_local (hj : j < k) {G : GaugeGroup N} (hG : G.LieInput)
    (D : Site Coarse → Prop)
    (hr : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → LocalLevels.RayAt G V (up h m k j z) ν h)
    (hi : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → ∀ W ∈ G.lieC, faceInv V ν z hj W ∈ G.lieC)
    {X : Form1 N Coarse} (hX : ∀ ν z, X ν z ∈ G.lieC)
    (hV : ∀ κ w, (κ, w) ∈ Form1.bondsIn D ∨ X κ w ≠ 0 →
      ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ G.carrier)
    (ν : Fin 4) (z : Site Fine) : straightLift V hj D X ν z ∈ G.lieC :=
  straightLift_mem_of_local V hj (S := G.lieCSubmodule hG)
    (fun _ hg _ hW ↦ Ad_mem_lieC_of_mem G hg hW) D
    (fun κ w hw _ _ hB ↦ LocalLevels.Qlin_mem_at hG (hr κ w hw) hB)
    (fun κ w hw _ ↦ hi κ w hw) hX (fun κ w hw ↦ hV κ w (hw.imp_left And.left)) ν z

/-- The corrected lift preserves values in the complexified Lie algebra
(Supplement, `lem:form-lift`(ii)). Only retained bonds need the ray condition. -/
theorem straightLift_mem_lieC (hj : j < k) {G : GaugeGroup N} (hG : G.LieInput)
    (hV : IsGField G V) (D : Site Coarse → Prop)
    (hr : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → LocalLevels.RayAt G V (up h m k j z) ν h)
    {X : Form1 N Coarse} (hX : ∀ ν z, X ν z ∈ G.lieC) (ν : Fin 4) (z : Site Fine) :
    straightLift V hj D X ν z ∈ G.lieC :=
  straightLift_mem_lieC_of_local V hj hG D hr
    (fun κ w hw _ hW ↦ faceInv_mem_lieC V κ w hG hV (hr κ w hw) hW) hX
    (fun _ _ _ ρ w _ ↦ hV ρ w) ν z

/-- A single small-plaquette threshold for all retained bonds suffices for preservation of
the complexified Lie algebra (Supplement, `lem:form-lift`(ii), (iv)). For data supported
on `D`, the group condition is confined to the boxes of bonds of `D`. -/
theorem exists_straightLift_mem_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c > 0, ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (D : Site (nn h m k (j + 1)) → Prop)
        (X : Form1 N (nn h m k (j + 1))),
      (∀ κ w, (κ, w) ∈ Form1.bondsIn D ∨ X κ w ≠ 0 →
        ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ G.carrier) →
      (∀ κ w, (κ, w) ∈ Form1.bondsIn D →
        ∀ ρ ν z, PlaqIn (boxR (up h m k j w) (loD h) (hiD h κ κ)) ρ ν z →
          hs ((plaq V ρ ν z : Mat) - 1) ≤ c) →
      (∀ κ w, X κ w ∈ G.lieC) → ∀ ν z, straightLift V hj D X ν z ∈ G.lieC := by
  choose c hc hmem using exists_rayAt_faceN_mem_lieC G hGc h
  refine ⟨univ.inf' univ_nonempty c, (lt_inf'_iff _).2 fun κ _ ↦ hc κ, ?_⟩
  intro m k j hj hn V D X hV hP hX
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  have H (κ w) (hw : (κ, w) ∈ Form1.bondsIn D) :=
    hmem κ hj hn V w (hV κ w (.inl hw)) fun ρ ν z hz ↦
      (hP κ w hw ρ ν z hz).trans (inf'_le c (mem_univ κ))
  refine straightLift_mem_lieC_of_local V hj hG D (fun κ w hw ↦ (H κ w hw).1) ?_ hX hV
  exact fun κ w hw _ hW ↦ faceInv_mem V κ w (G.lieCSubmodule hG)
    (H κ w hw).2 hW

/-- The diagonal operator commutes with the Dirichlet restriction
(Supplement, `lem:form-lift`(i)). -/
theorem Qstep_crossMask_restrictOn (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (D : Site Coarse → Prop) (Z : Form1 N Coarse) :
    Qstep h m k j V (crossMask hj (straightStepT V (Form1.restrictOn D Z))) =
      Form1.restrictOn D (Qstep h m k j V (crossMask hj (straightStepT V Z))) := by
  funext ν z
  rw [Qstep_crossMask_straightStepT V ν z hj hn]
  by_cases hz : (ν, z) ∈ Form1.bondsIn D
  · rw [Form1.restrictOn_apply_of_mem _ hz, Form1.restrictOn_apply_of_mem _ hz,
      Qstep_crossMask_straightStepT V ν z hj hn]
  · rw [Form1.restrictOn_apply_of_notMem _ hz, Form1.restrictOn_apply_of_notMem _ hz, map_zero]

/-- The local right inverse of Supplement `lem:form-lift`(ii). Only retained bonds
require a bound on `N_c`. -/
theorem Qstep_straightLift_eq (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (D : Site Coarse → Prop)
    (hN : ∀ ν z, (ν, z) ∈ Form1.bondsIn D → ‖Lc • faceN V ν z hj - 1‖ ≤ 1 / 8)
    (X : Form1 N Coarse) (hX : Form1.restrictOn D X = X) :
    Form1.restrictOn D (Qstep h m k j V (straightLift V hj D X)) = X := by
  refine (Form1.restrictOn_eq_restrictOn_iff.2 ?_).trans hX
  rintro ⟨ν, z⟩ hz
  simp only [straightLift, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Pi.sub_apply,
    Qstep_crossMask_straightStepT V ν z hj hn, LinearMap.pi_apply, coe_coe,
    RelativeAverage.evalL_apply, LinearMap.id_apply, Form1.restrictOn_apply_of_mem _ hz,
    faceN_faceInv V ν z (hN ν z hz), sub_sub_cancel]

/-- The torus right inverse of Supplement `lem:form-lift`(iv). -/
theorem Qstep_straightLift_top (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (hN : ∀ ν z, ‖Lc • faceN V ν z hj - 1‖ ≤ 1 / 8) (X : Form1 N Coarse) :
    Qstep h m k j V (straightLift V hj ⊤ X) = X := by
  simpa using Qstep_straightLift_eq V hj hn ⊤ (fun ν z _ ↦ hN ν z) X (by simp)

/-- The two lifts agree when the mask retains the defect (Supplement, `lem:form-lift`(iv)). -/
theorem straightLift_eq_top (hj : j < k) (D : Site Coarse → Prop) (X : Form1 N Coarse)
    (he : Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) =
      Qstep h m k j V (straightStepT V X) - X) :
    straightLift V hj D X = straightLift V hj ⊤ X := by
  simp only [straightLift, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    coe_coe, he, Form1.restrictOn_top]
  rfl

end CoreLean.MultiscaleAverages
