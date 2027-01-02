module

public import CoreLean.PWDefs
public import CoreLean.WilsonLoop.Core.TwoRunCutoffs
public import CoreLean.WilsonLoop.Core.TwoRunOneCube
import CoreLean.CubeRepCharts
import CoreLean.LocalUnitsIIIFamily
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.FormDefectAveraging
import CoreLean.WilsonLoop.Core.TwoRunDataDefect
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunTransposedAverages
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# The local averages of two runs

The operators `Q h̄²_□`, `Q' h²_□` of two runs and their transposes, each a family over the cubes
`□`, are close in the sense of Supplement `def:two-run-families`: this is
`lem:two-run-one-cube`(b).  The averages have the gain `a₀/a_n`, the transposes the gain zero.

## Main statements

* `exists_close_localAverage`, `exists_close_localBlockAverage`: the averages to the layers and to
  the determining points, with the gain `a₀/a_n`.
* `exists_close_localAverageStar`, `exists_close_localBlockAverageStar`: their transposes, with the
  gain zero.
* `SeqDom.IsLocalShift.rowMap_Qseq`, `pointMap_Qd`: `Q^B = Q^A Q₁` and `Q'^B = Q'^A Q'₁` on
  the torus.
* `TwoRunWalkSetting.exists_norm_averages_le`: the averages of run A near `□` are bounded.

## Implementation notes

* The defect of an average is the average in run A of the commutator `[Q₁, h²_□]`, by
  `Q^B = Q^A Q₁`.  The commutator vanishes off `□̃⁰` and is `O(a₀/a_n)`.
* The gauge group enters only through the smallness of the configurations, which is that for `U(N)`
  (`RetainedUnit.SmallWith.unitary`).  `U(N)` is closed and connected, so the statements hold for
  all gauge groups.

## References

* Supplement `lem:two-run-one-cube`(b), `lem:two-run-averages`(i), `def:two-run-families`.
* Core `lem:average-kernels`, `lem:block-average-transports`, `def:walk-cubes`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies SFBounds
  BlockFormDirichlet.LayerBump RetainedUnit ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- `U(N)` is connected, as a subgroup of the units of the matrices. -/
theorem RetainedUnit.isConnected_unitaryGauge :
    IsConnected ((unitaryGauge (N := N)).carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (Matrix.isPathConnected_unitaryGroup (n := Fin N))
  have hrange : Set.range (Unitary.toUnits (R := Mat)) =
      ((unitaryGauge (N := N)).carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    ext U
    exact ⟨by rintro ⟨V, rfl⟩; exact V.2, fun hU ↦ ⟨⟨U, hU⟩, Units.ext rfl⟩⟩
  rw [← hrange]
  exact (isPathConnected_range (Units.continuous_iff.2 ⟨continuous_subtype_val,
    continuous_star.comp continuous_subtype_val⟩)).isConnected

/-- A configuration which is small for the gauge group `G` is small for `U(N)` (Core
`def:walk-cubes`(iv)). -/
theorem RetainedUnit.SmallWith.unitary {G : GaugeGroup N} {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} (h : SmallWith G S j Q U B α α₁) :
    SmallWith unitaryGauge S j Q U B α α₁ := by
  obtain ⟨A, v, hv, hA, -, h⟩ := h
  exact ⟨A, v, fun x ↦ G.unitary _ (hv x), fun μ x ↦ ⟨(hA μ x).1,
    fun t ↦ G.unitary _ ((hA μ x).2 t)⟩, fun _ _ ↦ lieC_unitaryGauge _, h⟩

/-- **The averages of the two runs to the layers** (Supplement `lem:two-run-averages`(i)): on the
torus `Q^B = Q^A Q₁`. -/
theorem Lattices.SeqDom.IsLocalShift.rowMap_Qseq [NeZero N] {A : SeqDom} (sh : A.IsLocalShift)
    (hE : sh.E = Set.univ) (hRM : 2 * A.L ≤ A.R * A.L ^ A.mM)
    (U : Config N (SequenceAverages.N0 sh.fine)) (w : Form1 N (SequenceAverages.N0 sh.fine)) :
    sh.rowMap hE (Qseq sh.fine (fun _ ↦ True) logM U w) =
      Qseq A (fun _ ↦ True) logM (sh.averageMap U) (sh.fieldMap U w) := by
  funext c
  have hsr : sh.sharedRow c.1.1 c.1.2.1 c.1.2.2 := fun _ ↦ by simp [hE]
  refine (sh.Qseq_shift U hRM w c hsr).trans (congrArg (fun X ↦ Qseq A _ _ _ X c) ?_)
  funext μ x
  exact sh.restrictQ_apply U w (by simp [IsLocalShift.dir, hE]) (by simp [IsLocalShift.dir, hE])

/-- **The averages of the two runs at the determining points** (Supplement
`lem:two-run-averages`(i)): on the torus `Q'^B = Q'^A Q'₁`. -/
theorem Lattices.SeqDom.IsLocalShift.pointMap_Qd [NeZero N] {A : SeqDom} (sh : A.IsLocalShift)
    (hE : sh.E = Set.univ) (U : Config N (SequenceAverages.N0 sh.fine))
    (f : Form0 N (SequenceAverages.N0 sh.fine)) :
    sh.pointMap (Qd sh.fine U f) = Qd A (sh.averageMap U) (sh.scalarMap U f) := by
  funext x
  obtain ⟨z, hz⟩ := sh.exists_fine_ef_eq x
  rw [sh.pointMap_apply _ hz]
  by_cases hx : x ∈ SmallFieldBlocks.detB A.toDomSeq
  · have hx' : x ∈ BD A sh.dir := by
      classical
      exact Finset.mem_filter.2 ⟨hx, fun y _ ↦ by simp [IsLocalShift.dir, hE]⟩
    refine (sh.Qd_fine_eq U hx' hz f).trans (congrArg (fun g ↦ Qd A (sh.averageMap U) g x) ?_)
    exact Set.indicator_eq_self.2 fun y _ ↦ by simp [IsLocalShift.dir, hE]
  · have hz' : z ∉ SmallFieldBlocks.detB sh.fine.toDomSeq := fun h ↦ hx (by
      obtain ⟨y, hy⟩ := IsLocalShift.exists_bp_ef_eq_of_fine hE ⟨z, h⟩
      have : x = y.1 := GridMaps.ef_inj (hz.symm.trans hy)
      exact this ▸ y.2)
    rw [Qd_off _ _ hz', Qd_off _ _ hx]

namespace WilsonLoop

namespace TwoRunWalkSetting

variable {W : TwoRunWalkSetting N} {q : DCube W.hD} {q' : DCube W.hD'}

/-- The block size of the walks is at least `L²`. -/
theorem two_le_mM (W : TwoRunWalkSetting N) : 2 ≤ W.A.mM := by
  have := W.hme
  have := W.heM
  omega

/-- The domains of the quadruple of run A, from those of run B. -/
theorem enl_subset_of_isSameCube (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ}
    (hY : enl q'.1 r ⊆ W.sh.fine.ef ⁻¹' W.Y) : enl q.1 r ⊆ W.A.ef ⁻¹' W.Y := fun x hx ↦ by
  have h := hY ((hq.mem_enl_iff_of_ef_eq r (W.sh.ef_fineBase x)).2 hx)
  rwa [Set.mem_preimage, W.sh.ef_fineBase] at h

/-- A bound of a block norm at the blocks of `□̃⁵` is nonnegative. -/
theorem nonneg_of_blk_le {F : Bp W.sh.fine → ℝ} (hF : ∀ z, 0 ≤ F z)
    (hq : IsSameCube W.sh q.1 q'.1) {y : Bp W.A} (hy : y.1 ∈ enl q.1 5) {M : ℝ}
    (hM : ∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → F z ≤ M) : 0 ≤ M := by
  obtain ⟨z, hz⟩ := W.sh.exists_bp_ef_eq W.torus.E_eq y
  exact (hF z).trans (hM z ((hq.mem_enl_iff_of_ef_eq 5 hz).2 hy))

/-- **The values of a field on `□̃¹`**, from its block norms on `□̃⁵` (Supplement
`lem:two-run-one-cube`). -/
theorem norm_apply_le_of_enl [NeZero N] (hq : IsSameCube W.sh q.1 q'.1) {k : ℕ} {b M : ℝ}
    {U : Config N (SequenceAverages.N0 W.sh.fine)}
    {u : Fin k → Site (SequenceAverages.N0 W.sh.fine) → Mat}
    (hM : ∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → retainedBlockNorm U b (.field k) u z ≤ M)
    {z : Site (SequenceAverages.N0 W.sh.fine)} (hz : z ∈ enl q'.1 1) (i : Fin k) :
    ‖u i z‖ ≤ sp W.A.L W.A.k W.n * M := by
  have e : a0 W.sh.fine * (W.sh.fine.L : ℝ) ^ (W.n + 1) = sp W.A.L W.A.k W.n :=
    (mul_comm _ _).trans (W.A.sp_shift W.n)
  rw [← e]
  refine W.torus.isFull_fine.norm_apply_le_of_blockNorm (y := z) (ρ := 0) (fun z' hz' ↦ hM z' ?_)
    (by rw [Blocks.dinf_self]) i
  rw [mem_enl_fine_iff hq] at hz ⊢
  have h₁ : dist (W.sh.fine.ef z'.1) (W.sh.fine.ef z) ≤ sp W.A.L W.A.k W.n := by
    rw [dist_ef_eq, ← e, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (a0_pos W.sh.fine).le
    exact_mod_cast hz'.trans_eq (Nat.zero_add _)
  have h₂ := dist_triangle (W.sh.fine.ef z'.1) (W.sh.fine.ef z) (centre q)
  have h₃ := W.twelve_mul_sp_le_sM
  have h₄ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  push_cast at hz ⊢
  linarith

variable [NeZero N] {G : GaugeGroup N}

/-- The configuration of run A is small on `□̃⁹` for `U(N)` (Supplement
`lem:two-run-one-cube`). -/
theorem IsAdmissible.exists_smallCfg {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ}
    (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) (q : DCube W.hD)
    (hY : enl q.1 9 ⊆ W.A.ef ⁻¹' W.Y) : ∃ α α₁, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < cc ∧
      smallCfg unitaryGauge q.1.1 (enl q.1 9) W.ΦA.U α α₁ := by
  have h := ((hW.admA β (Or.inl rfl)) q.1 0 q.2 (Nat.zero_le _) hY).1
  rw [QY, ite_eq_left rfl] at h
  obtain ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hS⟩ := h.1
  exact ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hS.unitary⟩

/-- The levels of run A have at least `4h + 4` sites in each direction, for `L = 2h + 1`, as the
averages of Core `lem:average-kernels` require. -/
theorem IsAdmissible.level_size {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ}
    (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) (l : ℕ) :
    4 * hS W.A + 4 ≤ MultiscaleAverages.nn (hS W.A) W.A.mT W.A.k l := by
  refine RetainedSmallField.level_size_all W.A ?_ l
  by_contra h
  have h₁ := hW.ten_mul_lt
  have h₂ : W.A.L ^ W.A.mT ≤ W.A.L ^ W.A.mM :=
    Nat.pow_le_pow_right W.A.Lpos (by have := W.two_le_mM; omega)
  omega

omit [NeZero N] in
/-- `2 ≤ R M_w / L`. -/
theorem two_mul_L_le (W : TwoRunWalkSetting N) : 2 * W.A.L ≤ W.A.R * W.A.L ^ W.A.mM := by
  have := Nat.mul_le_mul W.hR W.hM
  omega

/-- **The averages of run A near `□`** (Core `lem:average-kernels`,
`lem:block-average-transports`, as used in Supplement `lem:two-run-one-cube`(b)): at the rows and
the determining points of `□̃⁴` they are at most a multiple of the supremum. -/
theorem exists_norm_averages_le (G : GaugeGroup N) (L RW RX : ℕ) (hL : 28 ≤ L) :
    ∃ c > 0, ∀ {W : TwoRunWalkSetting N} {m₀ e₀ mM : ℕ} {β cc cE γ : ℝ},
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → cc ≤ c →
      ∀ q : DCube W.hD, enl q.1 9 ⊆ W.A.ef ⁻¹' W.Y →
      (∀ c', (layerInitialCenter c').1 ∈ enl q.1 4 →
        ∀ (g : Form1 N (SequenceAverages.N0 W.A)) (s : ℝ), (∀ μ x, ‖g μ x‖ ≤ s) →
        ‖Qseq W.A (fun _ ↦ True) logM W.ΦA.U g c'‖ ≤ 16 * s) ∧
      ∀ y ∈ SmallFieldBlocks.detB W.A.toDomSeq, y ∈ enl q.1 4 →
        ∀ (g : Form0 N (SequenceAverages.N0 W.A)) (s : ℝ), (∀ x, ‖g x‖ ≤ s) →
        ‖Qd W.A W.ΦA.U g y‖ ≤ 2 * s := by
  obtain ⟨c₁, hc₁, H₁⟩ := WalkLocalTransports.Qat_small_le (unitaryGauge (N := N))
    unitaryGauge_isClosed ((L - 1) / 2) (by omega)
  obtain ⟨c₂, hc₂, H₂⟩ := WalkLocalTransports.Wf_double_small (unitaryGauge (N := N))
    unitaryGauge_isClosed isConnected_unitaryGauge ((L - 1) / 2) (by omega)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro W m₀ e₀ mM β cc cE γ hW hcc q hY
  obtain rfl := hW.L_eq
  obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hW.exists_smallCfg q hY
  have hRM : 2 * (W.A.L : ℝ) ≤ ((W.A.R * W.A.L ^ W.A.mM : ℕ) : ℝ) := by
    exact_mod_cast W.two_mul_L_le
  refine ⟨fun c' hc' g s hg ↦ ?_, fun y hy hy4 g s hg ↦ ?_⟩
  · have h := hQb_of_small W.hD H₁ hW.level_size q.2 hRM W.two_le_mM hα hα₁
      (hlt.le.trans (hcc.trans (min_le_left _ _))) hcfg c' hc' g
    rw [qseq_rowIndex]
    refine h.trans ?_
    have hj : c'.scale ≤ W.A.k := c'.property.1
    have hcard : ((Bq W.A c'.scale (initialFine W.A c') c'.1.2.2).card : ℝ) ≤
        8 * ((W.A.L : ℝ) ^ c'.scale) ^ 4 := by
      exact_mod_cast card_Bq W.A hj (initialFine_inLat W.A c') c'.1.2.2
    have hs : 0 ≤ s := (norm_nonneg _).trans (hg 0 0)
    have hsum := (Finset.sum_le_card_nsmul _ _ s fun b (_ : b ∈
      Bq W.A c'.scale (initialFine W.A c') c'.1.2.2) ↦ hg b.2 b.1)
    rw [nsmul_eq_mul] at hsum
    have hpos : 0 < ((W.A.L : ℝ) ^ c'.scale) ^ 4 := by have := W.A.Lpos; positivity
    calc _ ≤ 2 * (((W.A.L : ℝ) ^ c'.scale) ^ 4)⁻¹ *
          (8 * ((W.A.L : ℝ) ^ c'.scale) ^ 4 * s) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hcard hs))
            (by positivity)
      _ = 16 * s := by field_simp; ring
  · obtain ⟨hsc, hball, -, -⟩ := near_facts W.hD q.2 hy hy4
    obtain ⟨U0, B, hUB, hSW⟩ := hcfg
    rw [Qd_val _ _ hy]
    refine (avgW_norm_le W.A _ ⟨y, hy⟩ (fun x _ Z ↦ (H₂ W.A rfl hW.level_size hα hα₁
      (hlt.le.trans (hcc.trans (min_le_right _ _))) hSW _ hUB y hy hsc hball x Z).1) g).trans ?_
    exact mul_le_mul_of_nonneg_left
      (nrmB_le_of ((norm_nonneg _).trans (hg 0)) fun x _ ↦ hg x) zero_le_two

/-- The average of a form which vanishes outside `□̃⁰`, at a row outside `□̃⁴`. -/
theorem IsAdmissible.Qseq_eq_zero {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ}
    (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) {q : DCube W.hD}
    (U : Config N (SequenceAverages.N0 W.A)) {g : Form1 N (SequenceAverages.N0 W.A)}
    (hg : ∀ μ x, x ∉ enl q.1 0 → g μ x = 0) {c' : LBond W.A}
    (hc : (layerInitialCenter c').1 ∉ enl q.1 4) :
    Qseq W.A (fun _ ↦ True) logM U g c' = 0 := by
  rw [qseq_rowIndex, Qat_congrB W.A hW.level_size U g 0 (rowIndex_mem W.A c') fun b hb ↦ ?_,
    ← qseq_rowIndex, map_zero]
  · rfl
  · refine hg _ _ fun hb0 ↦ hc ?_
    have h₁ := W.torus.isFull.dist_le_of_mem_layerAverageSupport c' hb
    rw [← ef_initialFine] at h₁
    have h₂ := W.torus.isFull.two_mul_dinf_blockPoint_lt (initialFine W.A c')
    have h₃ : dist (W.A.ef (initialFine W.A c')) (W.A.ef (layerInitialCenter c').1) ≤
        sp W.A.L W.A.k W.n := by
      rw [dist_ef_eq]
      refine mul_le_mul_of_nonneg_right ?_ (a0_pos W.A).le
      have : Blocks.dinf (initialFine W.A c') (layerInitialCenter c').1 ≤ W.A.L ^ W.n := by
        change Blocks.dinf _ (blockPoint (initialFine W.A c')).1 ≤ _
        omega
      exact_mod_cast this
    rw [mem_enl_iff] at hb0 ⊢
    have h₄ := dist_triangle (W.A.ef (layerInitialCenter c').1) (W.A.ef (initialFine W.A c'))
      (centre q)
    have h₅ := dist_triangle_left (W.A.ef (initialFine W.A c')) (centre q) (W.A.ef b.1)
    rw [dist_comm] at h₃
    have h₆ := W.twelve_mul_sp_le_sM
    have h₇ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
    push_cast at hb0 ⊢
    linarith

omit [NeZero N] in
/-- **The determining points whose block meets `□̃⁰` lie in `□̃⁴`.** -/
theorem mem_enl_of_mem_Blk {q : DCube W.hD} {y : Bp W.A} {x : Site (SequenceAverages.N0 W.A)}
    (hx : x ∈ SmallFieldBlocks.Blk W.A.toDomSeq (W.A.toDomSeq.sc y.1) y.1) (hx0 : x ∈ enl q.1 0) :
    y.1 ∈ enl q.1 4 := by
  have hb : blockPoint x = y := Subtype.ext (bc_of_mem_blk W.A.toDomSeq y.2 hx)
  have h₂ := W.torus.isFull.two_mul_dinf_blockPoint_lt x
  rw [hb] at h₂
  have h₃ : dist (W.A.ef x) (W.A.ef y.1) ≤ sp W.A.L W.A.k W.n := by
    rw [dist_ef_eq]
    refine mul_le_mul_of_nonneg_right ?_ (a0_pos W.A).le
    exact_mod_cast (by omega : Blocks.dinf x y.1 ≤ W.A.L ^ W.n)
  rw [mem_enl_iff] at hx0 ⊢
  have h₅ := dist_triangle_left (W.A.ef y.1) (centre q) (W.A.ef x)
  have h₆ := W.twelve_mul_sp_le_sM
  have h₇ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  push_cast at hx0 ⊢
  linarith

omit [NeZero N] in
/-- The average of a field which vanishes outside `□̃⁰`, at a point outside `□̃⁴`. -/
theorem Qd_eq_zero {q : DCube W.hD}
    (U : Config N (SequenceAverages.N0 W.A)) {g : Form0 N (SequenceAverages.N0 W.A)}
    (hg : ∀ x, x ∉ enl q.1 0 → g x = 0) {y : Bp W.A} (hy : y.1 ∉ enl q.1 4) :
    Qd W.A U g y.1 = 0 := by
  rw [Qd_val U _ y.2, SmallFieldDecay.avgW_blk W.A.toDomSeq _ y.2]
  refine (congrArg _ (Finset.sum_eq_zero fun x hx ↦ ?_)).trans (smul_zero _)
  rw [hg x fun hx0 ↦ hy (mem_enl_of_mem_Blk hx hx0), Ad, mul_zero, zero_mul]

end TwoRunWalkSetting

open TwoRunWalkSetting

variable [NeZero N] (G : GaugeGroup N) (L : ℕ) (β : ℝ)

/-- **The local averages `Q h²_□` of the two runs are close, with the gain `a₀/a_n`** (Supplement
`lem:two-run-one-cube`(b)). -/
theorem exists_close_localAverage (hL : 28 ≤ L) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose (fieldKind1 (upperExp β)) (dataKind W.A) (W.sh.fieldMap W.Φ.U)
        (W.sh.rowMap W.torus.E_eq) (walkZ W.hD (200 * L)) (tKQ W.hD) (walkZ W.hD' (200 * L))
        (tKQ W.hD') 1 C 1 δ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_commutator_h2D_le G L (200 * L) (50 * L) hL
  obtain ⟨c₂, hc₂, H₂⟩ := exists_norm_averages_le G L (200 * L) (50 * L) hL
  refine ⟨0, 0, 0, min c₁ c₂, 1, lt_min hc₁ hc₂, one_pos, fun mM _ ↦
    ⟨max (Real.exp (48 * (L : ℝ) ^ mM)) (16 * C₁), lt_max_of_lt_left (Real.exp_pos _), 1, one_pos,
      fun cc cE γ hcc₀ hcc _ _ _ _ W hW ↦ ?_⟩⟩
  have hRM := W.two_mul_L_le
  have hE := W.torus.E_eq
  -- the commutator `[Q₁, h²]`, whose average is the defect
  let g (q : DCube W.hD) (q' : DCube W.hD') : Form1 N (SequenceAverages.N0 W.sh.fine) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 W.A) :=
    W.sh.fieldMap W.Φ.U ∘ₗ HL (h2D W.hD' q'.1) - HL (h2D W.hD q.1) ∘ₗ W.sh.fieldMap W.Φ.U
  have hdef (q : DCube W.hD) (q' : DCube W.hD') (f) :
      W.sh.rowMap hE (tKQ W.hD' q' W.Φ f) - tKQ W.hD q W.ΦA (W.sh.fieldMap W.Φ.U f) =
        Qseq W.A (fun _ ↦ True) logM W.ΦA.U (g q q' f) :=
    (congrArg (· - _) (W.sh.rowMap_Qseq hE hRM W.Φ.U _)).trans (map_sub _ _ _).symm
  have hg {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1)
      (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y) {f : Form1 N (SequenceAverages.N0 W.sh.fine)}
      {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z ∈ enl q'.1 1, ∀ μ, ‖f μ z‖ ≤ M) (μ x) :
      (x ∉ enl q.1 0 → g q q' f μ x = 0) ∧ ‖g q q' f μ x‖ ≤ C₁ * (W.gain * M) :=
    have h := H₁ hW hcc₀.le (hcc.trans (min_le_left _ _)) hq hY hM hf μ x
    ⟨fun hx ↦ (h.1 hx).1, h.2.1⟩
  refine isClose_walkZ (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _)
    (fun U f y ↦ field_nonneg U _ f y) (fun q q' hq hY f f' hff ↦ ?_)
    (fun q q' hq hY f y hy ↦ ?_) fun q q' hq hY f y hy M hM ↦ ?_
  · rw [hdef, hdef, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine (congrArg _ (funext₂ fun μ x ↦ ?_)).trans (map_zero _)
    refine norm_le_zero_iff.1 (((hg hq hY le_rfl (fun z hz ν ↦ ?_) μ x).2).trans_eq (by simp))
    have h := congrFun₂ hff ν z
    have hz5 := enl_mono q'.1 (by norm_num : 1 ≤ 5) hz
    simp only [fieldKind1, ite_eq_left hz5] at h
    simp [h]
  · rw [hdef]
    have hM : 0 ≤ ‖f‖ := norm_nonneg _
    have h0 (c') (hc : layerInitialCenter c' = y) :
        Qseq W.A (fun _ ↦ True) logM W.ΦA.U (g q q' f) c' = 0 :=
      hW.Qseq_eq_zero _ (fun μ x hx ↦ (hg hq hY hM (fun z _ μ ↦
        (norm_le_pi_norm (f μ) z).trans (norm_le_pi_norm f μ)) μ x).1 hx)
        fun h ↦ hy (enl_mono q.1 (by norm_num) (hc ▸ h))
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
    · rintro _ ⟨c', hc, rfl⟩
      rw [h0 c' hc, norm_zero]
    · rintro _ ⟨c', hc, rfl⟩
      exact norm_nonneg _
  · rw [hdef]
    have hM₀ := nonneg_of_blk_le (fun z ↦ field_nonneg W.Φ.U _ f z) hq hy hM
    have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
    have hgain := W.gain_pos
    have hb := hg hq hY (by positivity) (fun z hz μ ↦ norm_apply_le_of_enl hq hM hz μ)
    have hle : 16 * (C₁ * (W.gain * (sp W.A.L W.A.k W.n * M))) ≤
        max (Real.exp (48 * (L : ℝ) ^ mM)) (16 * C₁) * W.gain ^ (1 : ℝ) *
          sp W.A.L W.A.k W.n ^ (1 : ℤ) * M := by
      rw [Real.rpow_one, zpow_one]
      calc _ = 16 * C₁ * W.gain * sp W.A.L W.A.k W.n * M := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    refine Real.sSup_le ?_ ((by positivity : (0 : ℝ) ≤ _).trans hle)
    rintro _ ⟨c', hc, rfl⟩
    by_cases h4 : (layerInitialCenter c').1 ∈ enl q.1 4
    · exact ((H₂ hW (hcc.trans (min_le_right _ _)) q (enl_subset_of_isSameCube hq hY)).1 c' h4
        _ _ fun μ x ↦ (hb μ x).2).trans hle
    · rw [hW.Qseq_eq_zero _ (fun μ x hx ↦ (hb μ x).1 hx) h4, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ _).trans hle

/-- **The local averages `Q' h²_□` of the two runs at the determining points are close, with the
gain `a₀/a_n`** (Supplement `lem:two-run-one-cube`(b)). -/
theorem exists_close_localBlockAverage (hL : 28 ≤ L) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose (fieldKind (upperExp β)) pointDataKind (W.sh.scalarMap W.Φ.U) W.sh.pointMap
        (walkZ W.hD (200 * L)) (pwQ W.hD) (walkZ W.hD' (200 * L)) (pwQ W.hD') 1 C 1 δ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_commutator_h2D_le G L (200 * L) (50 * L) hL
  obtain ⟨c₂, hc₂, H₂⟩ := exists_norm_averages_le G L (200 * L) (50 * L) hL
  refine ⟨0, 0, 0, min c₁ c₂, 1, lt_min hc₁ hc₂, one_pos, fun mM _ ↦
    ⟨max (Real.exp (48 * (L : ℝ) ^ mM)) (2 * C₁), lt_max_of_lt_left (Real.exp_pos _), 1, one_pos,
      fun cc cE γ hcc₀ hcc _ _ _ _ W hW ↦ ?_⟩⟩
  have hE := W.torus.E_eq
  -- the commutator `[Q'₁, h²]`, whose average is the defect
  let g (q : DCube W.hD) (q' : DCube W.hD') : Form0 N (SequenceAverages.N0 W.sh.fine) →ₗ[ℂ]
      Form0 N (SequenceAverages.N0 W.A) :=
    W.sh.scalarMap W.Φ.U ∘ₗ hmulL (h2D W.hD' q'.1) - hmulL (h2D W.hD q.1) ∘ₗ W.sh.scalarMap W.Φ.U
  have hdef (q : DCube W.hD) (q' : DCube W.hD') (f) :
      W.sh.pointMap (pwQ W.hD' q' W.Φ f) - pwQ W.hD q W.ΦA (W.sh.scalarMap W.Φ.U f) =
        Qd W.A W.ΦA.U (g q q' f) :=
    (congrArg (· - _) (W.sh.pointMap_Qd hE W.Φ.U _)).trans (map_sub _ _ _).symm
  have hg {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1)
      (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y) {f : Form0 N (SequenceAverages.N0 W.sh.fine)}
      {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z ∈ enl q'.1 1, ‖f z‖ ≤ M) (x) :
      (x ∉ enl q.1 0 → g q q' f x = 0) ∧ ‖g q q' f x‖ ≤ C₁ * (W.gain * M) :=
    have h := H₁ hW hcc₀.le (hcc.trans (min_le_left _ _)) hq hY (w := fun _ ↦ f) hM
      (fun z hz _ ↦ hf z hz) 0 x
    ⟨fun hx ↦ (h.1 hx).2, h.2.2⟩
  refine isClose_walkZ (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _)
    (fun U f y ↦ field_nonneg U _ _ y) (fun q q' hq hY f f' hff ↦ ?_)
    (fun q q' hq hY f y hy ↦ ?_) fun q q' hq hY f y hy M hM ↦ ?_
  · rw [hdef, hdef, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine (congrArg _ (funext fun x ↦ ?_)).trans (map_zero _)
    refine norm_le_zero_iff.1 (((hg hq hY le_rfl (fun z hz ↦ ?_) x).2).trans_eq (by simp))
    have h := congrFun hff z
    have hz5 := enl_mono q'.1 (by norm_num : 1 ≤ 5) hz
    simp only [fieldKind, ite_eq_left hz5] at h
    simp [h]
  · rw [hdef]
    change ‖Qd W.A W.ΦA.U (g q q' f) y.1‖ = 0
    rw [Qd_eq_zero _ (fun x hx ↦ (hg hq hY (norm_nonneg f)
      (fun z _ ↦ norm_le_pi_norm f z) x).1 hx) fun h ↦ hy (enl_mono q.1 (by norm_num) h), norm_zero]
  · rw [hdef]
    change ‖Qd W.A W.ΦA.U (g q q' f) y.1‖ ≤ _
    have hM₀ := nonneg_of_blk_le (fun z ↦ field_nonneg W.Φ.U _ _ z) hq hy hM
    have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
    have hgain := W.gain_pos
    have hb := hg hq hY (by positivity) (fun z hz ↦ norm_apply_le_of_enl hq hM hz 0)
    have hle : 2 * (C₁ * (W.gain * (sp W.A.L W.A.k W.n * M))) ≤
        max (Real.exp (48 * (L : ℝ) ^ mM)) (2 * C₁) * W.gain ^ (1 : ℝ) *
          sp W.A.L W.A.k W.n ^ (1 : ℤ) * M := by
      rw [Real.rpow_one, zpow_one]
      calc _ = 2 * C₁ * W.gain * sp W.A.L W.A.k W.n * M := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    by_cases h4 : y.1 ∈ enl q.1 4
    · exact ((H₂ hW (hcc.trans (min_le_right _ _)) q (enl_subset_of_isSameCube hq hY)).2 y.1 y.2 h4
        _ _ fun x ↦ (hb x).2).trans hle
    · rw [Qd_eq_zero _ (fun x hx ↦ (hb x).1 hx) h4, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ _).trans hle

/-- **The transposed local averages `Q'^* h²_□` of the two runs agree** (Supplement
`lem:two-run-one-cube`(b)): `Q'₁ Q'^{B*} h²_□ = Q'^{A*} h²_□`, so that the families are close
with the gain zero. -/
theorem exists_close_localBlockAverageStar :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      AreCloseFamiliesAt W.sh pointDataKind sourceKind W.sh.pointMap (W.sh.scalarMap W.Φ.U) W.Y
        (walkZ W.hD (200 * L)) (pwQs W.hD) (walkZ W.hD' (200 * L)) (pwQs W.hD') W.ΦA W.Φ 0 C 0
        δ := by
  refine ⟨0, 0, 0, 1, 1, one_pos, one_pos, fun mM _ ↦
    ⟨Real.exp (1 * (48 * (L : ℝ) ^ mM)), Real.exp_pos _, 1, one_pos,
      fun cc cE γ _ _ _ _ _ _ W hW ↦ ?_⟩⟩
  have hdef {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1) (f) :
      W.sh.scalarMap W.Φ.U (pwQs W.hD' q' W.Φ f) - pwQs W.hD q W.ΦA (W.sh.pointMap f) = 0 := by
    refine sub_eq_zero.2 ((W.sh.scalarMap_Qsd W.torus.E_eq W.Φ.U _).trans
      (congrArg (Qsd W.A W.ΦA.U) (funext fun x ↦ ?_)))
    rw [W.sh.pointMap_apply _ (W.sh.ef_fineBase x)]
    change hmul (h2D W.hD' q'.1) f _ = hmul (h2D W.hD q.1) (W.sh.pointMap f) x
    rw [hmul, hmul, h2D_fineBase hq, W.sh.pointMap_apply f (W.sh.ef_fineBase x)]
  have h0 (y : Bp W.A) : (sourceKind (N := N)).blk W.ΦA.U 0 y = 0 :=
    le_antisymm (supSet_le_of _ _ le_rfl fun x _ ↦ by simp) (supSet_nonneg' _ _)
  rw [← hW.L_eq, ← hW.mM_eq]
  refine areCloseFamiliesAt_walkZ W.torus le_rfl zero_le_one (fun f y ↦ norm_nonneg _)
    (fun q q' hq _ f f' _ ↦ by rw [hdef hq, hdef hq]) (fun q q' hq _ f y _ ↦ by rw [hdef hq, h0])
    fun q q' hq _ f y _ M _ ↦ by rw [hdef hq, h0, zero_mul, zero_mul]

/-- **The transposed local averages `Q^* h̄²_□` of the two runs agree** (Supplement
`lem:two-run-one-cube`(b)): `𝓛ᵀ Q^{B*} h̄²_□ = Q^{A*} h̄²_□` where the plaquettes near `□` are
small, so that the families are close with the gain zero. -/
theorem exists_close_localAverageStar (hL : 28 ≤ L) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      AreCloseFamiliesAt W.sh (dataKind W.sh.fine) sourceKind1 (W.sh.rowMap W.torus.E_eq)
        (W.sh.formMap W.Φ.U) W.Y (walkZ W.hD (200 * L)) (tKQs W.hD) (walkZ W.hD' (200 * L))
        (tKQs W.hD') W.ΦA W.Φ 0 C 0 δ := by
  obtain ⟨c, hc, H⟩ := IsLocalShift.exists_formMap_QseqStar N L
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨0, 0, 0, min (c / 10) (1 / (5120 * Real.sqrt N)), 1, by positivity, one_pos, fun mM _ ↦
    ⟨Real.exp (1 * (48 * (L : ℝ) ^ mM)), Real.exp_pos _, 1, one_pos,
      fun cc cE γ hcc₀ hcc _ _ _ _ W hW ↦ ?_⟩⟩
  have hE := W.torus.E_eq
  have hdef {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1)
      (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y) (ν) :
      W.sh.formMap W.Φ.U (tKQs W.hD' q' W.Φ ν) - tKQs W.hD q W.ΦA (W.sh.rowMap hE ν) = 0 := by
    have hh (c' : LBond W.A) :
        hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 (initialFine W.sh.fine (W.sh.layerBond hE c')) =
          hWDir W.A W.hM W.hR W.hD q.1 (initialFine W.A c') :=
      W.torus.hWDir_eq hq ((ef_initialFine W.sh.fine (W.sh.layerBond hE c')).trans
        (ef_initialFine W.A c').symm)
    refine sub_eq_zero.2 ((H W.sh hE hW.L_eq W.two_mul_L_le hW.gauge.gauge
      fun c' hc' i x hx ↦ ?_).trans (congrArg (QseqStar W.A (fun _ ↦ True) logM W.ΦA.U)
        (funext fun c' ↦ ?_)))
    · refine hW.plaqBoundHS_near_centre_le (hL.trans_eq hW.L_eq.symm) hcc₀.le hcc hq hY
        (q := q) ?_
      have h0 : initialFine W.A c' ∈ enl q.1 0 := by
        by_contra h
        refine hc' ?_
        change (((hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1
          (initialFine W.sh.fine (W.sh.layerBond hE c'))) ^ 2 : ℝ) : ℂ) •
            ν (W.sh.layerBond hE c') = 0
        rw [hh, hWDir_zero_of_not_mem0 W.hD h]
        simp
      have h₁ : dist (W.A.ef x) (W.A.ef (initialFine W.A c')) ≤ 2 * sp W.A.L W.A.k W.n := by
        rw [ef_initialFine, ← W.torus.isFull.scale_eq c']
        have hs := SeqDom.sp_pos (k := W.A.k) W.A.Lpos c'.scale
        rcases hx.1 with h | h
        · have h₁ := W.A.mem_Δ_dist h
          change dist (W.A.ef x) c'.1.2.1 ≤ sp W.A.L W.A.k c'.scale / 2 at h₁
          linarith
        · have h₁ := W.A.mem_Δ_dist h
          have h₂ := W.A.dist_bend c'.1.1 c'.1.2.1 c'.1.2.2
          have h₃ := dist_triangle_right (W.A.ef x) c'.1.2.1 (W.A.bend c'.1.1 c'.1.2.1 c'.1.2.2)
          change dist (W.A.ef x) _ ≤ sp W.A.L W.A.k c'.scale / 2 at h₁
          change _ ≤ sp W.A.L W.A.k c'.scale at h₂
          linarith
      rw [mem_enl_iff] at h0 ⊢
      have h₂ := dist_triangle (W.A.ef x) (W.A.ef (initialFine W.A c'))
        (TwoRunWalkSetting.centre q)
      have h₆ := W.twelve_mul_sp_le_sM
      have h₇ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
      push_cast at h0 ⊢
      linarith
    · exact congrArg (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) • ν (W.sh.layerBond hE c')) (hh c')
  have h0 (y : Bp W.A) : (sourceKind1 (N := N)).blk W.ΦA.U 0 y = 0 :=
    le_antisymm (supSet_le_of _ _ le_rfl fun x _ ↦ by simp) (supSet_nonneg' _ _)
  rw [← hW.L_eq, ← hW.mM_eq]
  refine areCloseFamiliesAt_walkZ W.torus le_rfl zero_le_one (fun f y ↦ Real.sSup_nonneg ?_)
    (fun q q' hq hY f f' _ ↦ by rw [hdef hq hY, hdef hq hY])
    (fun q q' hq hY f y _ ↦ by rw [hdef hq hY, h0])
    fun q q' hq hY f y _ M _ ↦ by rw [hdef hq hY, h0, zero_mul, zero_mul]
  rintro _ ⟨c', hc, rfl⟩
  exact norm_nonneg _

end WilsonLoop

end CoreLean
