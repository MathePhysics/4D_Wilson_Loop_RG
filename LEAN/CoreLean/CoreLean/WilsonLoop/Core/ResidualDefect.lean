module

public import CoreLean.WilsonLoop.Core.ProjectionDefect
import CoreLean.WilsonLoop.Core.LocalCubeScalar
import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne
import CoreLean.WilsonLoop.Core.TwoRunScalarGalerkin

/-!
# The defect of the gauge-fixing residuals of two runs

Let `r_B` and `r_A` be the gauge-fixing residuals of the two runs for a one-form `A` of the finer
run B, and let `Q'₁` be the block average. The defect `r_A - Q'₁r_B` is the defect of the two
divergences less that of the two scalar projections. Both carry the shell weight `ϖ`.

## Main definitions

* `Lattices.SeqDom.IsLocalShift.HasProjectionDefectBound`: the bound of `P_A(Q'₁f + e) - Q'₁P_B f`
  for all sources `f` and `e`.
* `Lattices.SeqDom.IsLocalShift.HasResidualDefect`: the bound of `r_A - Q'₁r_B` for all one-forms.

## Main statements

* `Lattices.SeqDom.IsLocalShift.restrictQpLinear_piF0`: the cut average commutes with the
  compressions of the two runs.
* `Lattices.SeqDom.IsLocalShift.coarseResidual_sub_restrictQpLinear_eq`: the identity above.
* `Lattices.SeqDom.IsLocalShift.HasProjectionDefectBound.hasResidualDefect`: the bound for one local
  shift.
* `WilsonLoop.exists_hasProjectionDefectBound`, `WilsonLoop.exists_hasResidualDefect`: the two
  bounds on the local cubes, uniformly.

## Implementation notes

The form `A` is arbitrary: the source takes it in the range of the compression to the Dirichlet
domain, which is not used here. The source of run A is `f_A = Q'₁f_B + e(A)`, where `e(A)` is the
defect of the divergence, so the defect of the projections is needed for these two sources only.

## References

Supplement `prop:form-defect`, `eq:projection-defect-core`, `eq:projection-defect-core-bound`,
`eq:data-operator-conditions`, `lem:divergence-relations`, `def:two-local-sequences`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
  LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

/-- The projection onto `𝔤^c` commutes with the block average over transports in `G` (Supplement
`prop:data-operators`(i)). -/
theorem RelativeAverage.piProj_blockAvg (hG : G.LieInput) {n h : ℕ} [NeZero n] {V : Config N n}
    {y : Site n} (hV : ∀ p, RelativeAverage.trans V y h p ∈ G.carrier) (l : Form0 N n) :
    piProj hG (RelativeAverage.blockAvg V l y h) =
      RelativeAverage.blockAvg V (fun x ↦ piProj hG (l x)) y h := by
  unfold RelativeAverage.blockAvg
  rw [proj_smul]
  congr 1
  refine (map_sum (piProjL hG) _ _).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  exact proj_Ad_of_mem_lieCStabilizer hG (G.carrier_le_lieCStabilizer (hV p)) _

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift) (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
  (D : Set Fine[s.fine])

/-! ### The identity -/

variable {s U D} in
/-- The cut average maps the compression of a field of run B to the compression of its average, if
the one-step transports over the blocks of run A's domain have values in `G` and these blocks lie in
run B's domain (Supplement `prop:data-operators`(i)). -/
theorem restrictQpLinear_piF0
    (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    (f : Form0 N (SequenceAverages.N0 s.fine)) :
    s.restrictQpLinear U (piF0 hG D f) = piF0 hG s.dir (firstQp U f) := by
  refine (restrictQpLinear_indicator hgeo fun x ↦ piProj hG (f x)).trans ?_
  exact Set.indicator_congr fun x hx ↦ (RelativeAverage.piProj_blockAvg hG (ht x hx) f).symm

/-- **The defect of the residuals** (Supplement `eq:projection-defect-core`): with the compressed
source `f` of run B and the compressed defect `e` of the divergences, `r_A - Q'₁r_B` is `e` less the
defect of the scalar projections. -/
theorem coarseResidual_sub_restrictQpLinear_eq (A : Form1 N (SequenceAverages.N0 s.fine))
    {f : Form0 N (SequenceAverages.N0 s.fine)} {e : Form0 N (SequenceAverages.N0 S)}
    (hf : f = piF0 hG D (Ds1 (aC s.fine) U A))
    (he : s.restrictQpLinear U f + e = piF0 hG s.dir
      (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A))) :
    s.coarseResidual hG U A - s.restrictQpLinear U (s.fineResidual hG U D A) =
      e - (PsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
          (s.restrictQpLinear U f + e) -
        s.restrictQpLinear U (PsD s.fine hG (fun _ ↦ True) logM U 1 D f)) := by
  have hA : s.coarseResidual hG U A = (s.restrictQpLinear U f + e) -
      PsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
        (s.restrictQpLinear U f + e) := by
    rw [he, WalkFamilies.PsD_compress]
    rfl
  have hB : s.fineResidual hG U D A = f - PsD s.fine hG (fun _ ↦ True) logM U 1 D f := by
    rw [hf, WalkFamilies.PsD_compress]
    rfl
  rw [hA, hB, map_sub]
  abel

/-! ### The bounds for one local shift -/

/-- The bound of the defect `P_A(Q'₁f + e) - Q'₁P_B f` of the scalar projections in Supplement
`eq:projection-defect-core-bound`, for every source `f` of run B on its domain and every source `e`
of run A with the weight `ϖ`. -/
def HasProjectionDefectBound (β δ₀ C : ℝ) : Prop :=
  ∀ ⦃u : detB s.fine.toDomSeq → ℝ⦄ ⦃K : ℝ⦄, 0 ≤ K → (∀ w, 0 ≤ u w) →
    ∀ ⦃f : Form0 N (SequenceAverages.N0 s.fine)⦄ ⦃e : Form0 N (SequenceAverages.N0 S)⦄,
    (∀ w, ∀ x ∈ s.fineSites w, x ∈ D → ‖f x‖ ≤ K * u w) →
    (∀ w, ∀ x ∈ s.sharedSites w, ‖e x‖ ≤ K * shellWeight S.L β (s.formShell w) * u w) →
    ∀ w, ∀ x ∈ s.sharedSites w,
      ‖PsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
          (s.restrictQpLinear U f + e) x -
        s.restrictQpLinear U (PsD s.fine hG (fun _ ↦ True) logM U 1 D f) x‖ ≤
      K * C * shellWeight S.L β (s.formShell w) *
        weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u w

/-- The bound of the defect `r_A - Q'₁r_B` of the two residuals in Supplement `prop:form-defect`,
with the shell weight and the weighted norm, for every form `A` of run B. -/
def HasResidualDefect (β δ₀ C : ℝ) : Prop :=
  ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w,
      ‖s.coarseResidual hG U A x - firstQp U (s.fineResidual hG U D A) x‖ ≤
        C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w

variable {s hG U D}

/-- **The defect of the residuals for one local shift** (Supplement
`eq:projection-defect-core-bound`), from that of the scalar projections and that of the
divergences. -/
theorem HasProjectionDefectBound.hasResidualDefect {β δ₀ C C₃ : ℝ}
    (h : s.HasProjectionDefectBound hG U D β δ₀ C) (hdef : s.HasDivergenceDefect U β C₃)
    (hC₃ : 0 ≤ C₃) (hR : S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ x ∈ D, ∀ μ, LatticePaths.IsU (U μ (x - unit _ μ)))
    (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier) :
    s.HasResidualDefect hG U D β δ₀ (√N * C₃ + √N * (4 + C₃) * C) := by
  intro A w x hx
  have hN := sqrt_nonneg (N : ℝ)
  have hu (v) : 0 ≤ localFormNorm s.fine U β A v := localFormNorm_nonneg s.fine U β A v
  have hw (v) : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (Nat.cast_nonneg _)
  have hdir {v z} (hz : z ∈ s.sharedSites v) : z ∈ s.dir := by
    obtain ⟨y, hy, -, hzy⟩ := hz
    exact ((mem_BD S).mp hy).2 z hzy
  -- The source of run B, and the defect of the divergences as a source of run A.
  let fB := Ds1 (aC s.fine) U A
  let fA : Form0 N (SequenceAverages.N0 S) :=
    Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A)
  let qB : Form0 N (SequenceAverages.N0 S) := firstQp U fB
  let e := piF0 hG s.dir (fA - qB)
  have hsum : s.restrictQpLinear U (piF0 hG D fB) + e = piF0 hG s.dir fA := by
    have hmap : e = piF0 hG s.dir fA - piF0 hG s.dir qB := map_sub _ _ _
    have hq : s.restrictQpLinear U (piF0 hG D fB) = piF0 hG s.dir qB :=
      restrictQpLinear_piF0 hG hgeo ht fB
    rw [hq, hmap, add_sub_cancel]
  have he (v) (z) (hz : z ∈ s.sharedSites v) :
      ‖e z‖ ≤ √N * C₃ * shellWeight S.L β (s.formShell v) * localFormNorm s.fine U β A v := by
    have hez : e z = piProj hG (fA z - qB z) :=
      Set.indicator_of_mem (hdir hz) fun z ↦ piProj hG ((fA - qB) z)
    rw [hez, mul_assoc, mul_assoc, ← mul_assoc C₃]
    exact (WalkGSeries.norm_piProj_le hG _).trans (mul_le_mul_of_nonneg_left (hdef A v z hz) hN)
  have hf (v) (z) (hz : z ∈ s.fineSites v) (hzD : z ∈ D) :
      ‖piF0 hG D fB z‖ ≤ √N * (4 + C₃) * localFormNorm s.fine U β A v := by
    have hfz : piF0 hG D fB z = piProj hG (fB z) :=
      Set.indicator_of_mem hzD fun z ↦ piProj hG (fB z)
    rw [hfz, mul_assoc]
    refine (WalkGSeries.norm_piProj_le hG _).trans (mul_le_mul_of_nonneg_left ?_ hN)
    exact (s.norm_Ds1_fine_le hR A hz (hU z hzD)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃) (hu v))
  have hP := h (by positivity) hu hf (fun v z hz ↦ (he v z hz).trans (by
    have := hu v; have := hw v
    gcongr
    exact le_add_of_nonneg_left zero_le_four)) w x hx
  have key := congrFun (s.coarseResidual_sub_restrictQpLinear_eq hG U D A rfl hsum) x
  simp only [Pi.sub_apply] at key
  have hq : s.restrictQpLinear U (s.fineResidual hG U D A) x =
      firstQp U (s.fineResidual hG U D A) x := Set.indicator_of_mem (hdir hx) _
  rw [← hq, key]
  have hloc := mul_le_mul_of_nonneg_left (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w)
    (mul_nonneg (mul_nonneg hN hC₃) (hw w))
  refine (norm_sub_le_of_le ((he w x hx).trans hloc) hP).trans_eq ?_
  unfold gaugeFormNorm
  ring

end Lattices.SeqDom.IsLocalShift

/-! ### The local cubes -/

namespace WilsonLoop

variable [CompactSpace G.carrier]

/-- **The defect of the scalar projections on the local cubes** of Supplement `prop:form-defect`
(`eq:projection-defect-core-bound`). The thresholds and the largest rate precede the Hölder
exponent, and the constant depends on it and on the rate. -/
theorem exists_hasProjectionDefectBound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₀ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ C : ℝ, 0 ≤ C ∧
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b s U D ↦ b ≤ 4 →
          s.HasProjectionDefectBound hG U D β δ₀ C := by
  obtain ⟨m₁, a₁, r, C, ha₁, hr, hC, hrun⟩ := exists_dataKernelInputs hG L hodd hL
  obtain ⟨m₂, e₂, d₂, a₂, δ₂, ha₂, hδ₂, hgal⟩ :=
    exists_scalarGalerkin_bound_of_le_four hG L hodd hL
  obtain ⟨m₃, e₃, d₃, a₃, δ₃, ha₃, hδ₃, hdat⟩ := exists_hasDataDefectBound hG L hodd hL
  obtain ⟨a₄, ha₄, htr⟩ := exists_trans_mem_of_onLocalCubes hG L
  let α := min (min a₁ a₂) (min a₃ a₄)
  let δ₁ := min (min 1 r) (min δ₂ δ₃)
  have h₁ : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ₁ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ₁ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ₁ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max (max m₁ m₂) m₃, max (max 2 e₂) e₃, max d₂ d₃, α, δ₁,
    lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    ⟨lt_min (lt_min one_pos hr) (lt_min hδ₂.1 hδ₃.1), h₁⟩, fun β hβ δ₀ hδ ↦ ?_⟩
  obtain ⟨F, hF, hgal⟩ := hgal β hβ δ₀ ⟨hδ.1, hδ.2.trans h₃⟩
  obtain ⟨C₂, hC₂, hdat⟩ := hdat β hβ δ₀ ⟨hδ.1, hδ.2.trans h₄⟩
  refine ⟨SeqDom.IsLocalShift.projectionDefectConst N L β C F C₂ δ₀,
    SeqDom.IsLocalShift.projectionDefectConst_nonneg N L β δ₀ hC.le hF.le hC₂.le, ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  have cubes {P} {m' e' d' : ℕ} {a : ℝ} (hm' : m' ≤ m) (he' : e' ≤ e)
      (hd' : d' ≤ max d₂ d₃) (ha : α ≤ a) (H : OnLocalCubes G L m' e' d' a δ₀ P) :=
    H.mono hm' he' hd' ha S hSL s e m b hme heM j hj hj₀ c U le_rfl le_rfl hd hT hw hl hsU hsV
  obtain ⟨hA, hB, hDB, hWA, hWB, -⟩ := cubes (by omega) (by omega) (Nat.zero_le _)
    ((min_le_left _ _).trans (min_le_left _ _)) (hrun δ₀ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩)
  have hE := cubes (by omega) (by omega) (le_max_left _ _)
    ((min_le_left _ _).trans (min_le_right _ _)) hgal hb
  have hdata := cubes (by omega) (by omega) (le_max_right _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hdat hb
  have ht := cubes (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ((min_le_right _ _).trans (min_le_right _ _)) (htr 0 0 0 δ₀)
  obtain ⟨-, hEq, hΩA⟩ := cubes (Nat.zero_le _) (by omega) (Nat.zero_le _) le_rfl
    (onLocalCubes_isSmallNear G L (by omega) α δ₀)
  have hRM := cubeSpec_RM (b := b) S hme heM hj c
  subst hSL
  have hlog := log_nonneg (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos)
  intro u K hK hu f e' hf he' i x hx
  refine SeqDom.IsLocalShift.HasPairRunBounds.norm_projectionDefect_le
    ⟨hA, hB, hEq ▸ hΩA.wide, hDB, hWA, hWB⟩ hC.le hF.le hC₂.le hE hdata
    (fun y hy ↦ s.cubeShift_regB_subset b hme heM hj c hj₀ hy) ht
    ⟨hβ.1.le, hβ.2.le⟩ ⟨hδ.1, hδ.2.trans h₁⟩ ?_ ?_ ?_ ?_ hK hu hf he' hx
  · linarith [hδ.1, hδ.2.trans h₂]
  · linarith [hδ.1]
  · rw [hRM]
    change 4 * log S.L ≤ _
    linarith
  · rw [hRM]
    refine (summationR1_anti_of_mul_le S.Lpos (by linarith [hδ.1]) ?_).trans
      ((le_max_right _ _).trans hw)
    linarith [hδ.1]

/-- **The defect of the gauge-fixing residuals on the local cubes** of Supplement
`prop:form-defect` (`eq:projection-defect-core-bound`). The thresholds and the largest rate precede
the Hölder exponent, and the constant depends on it and on the rate. -/
theorem exists_hasResidualDefect (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₀ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ C : ℝ, 0 ≤ C ∧
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b s U D ↦ b ≤ 4 →
          s.HasResidualDefect hG U D β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, a₁, δ₁, ha₁, hδ₁, H₁⟩ := exists_hasProjectionDefectBound hG L hodd hL
  obtain ⟨m₂, e₂, d₂, a₂, C₃, ha₂, hC₃, H₂⟩ := exists_hasDivergenceDefect G L hodd hL
  obtain ⟨a₃, ha₃, htr⟩ := exists_trans_mem_of_onLocalCubes hG L
  let α := min a₁ (min a₂ a₃)
  have hα₁ : α ≤ a₁ := min_le_left _ _
  have hα₂ : α ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hα₃ : α ≤ a₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max m₁ (m₂ + 1), max e₁ e₂, max d₁ d₂, α, δ₁, lt_min ha₁ (lt_min ha₂ ha₃), hδ₁,
    fun β hβ δ₀ hδ ↦ ?_⟩
  obtain ⟨C, hC, H₁⟩ := H₁ β hβ δ₀ hδ
  refine ⟨√N * C₃ + √N * (4 + C₃) * C, by positivity, ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  have cubes {P} {m' e' d' : ℕ} {a : ℝ} (hm' : m' ≤ m) (he' : e' ≤ e) (hd' : d' ≤ S.mM)
      (ha : α ≤ a) (H : OnLocalCubes G L m' e' d' a δ₀ P) :=
    H.mono hm' he' hd' ha S hSL s e m b hme heM j hj hj₀ c U le_rfl le_rfl le_rfl hT hw hl hsU hsV
  have h₁ := cubes (by omega) (by omega) (by omega) hα₁ H₁ hb
  have h₂ := cubes (by omega) (by omega) (by omega) hα₂ (H₂ β hβ δ₀ hδ.1) hb
  have ht := cubes (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hα₃ (htr 0 0 0 δ₀)
  obtain ⟨hR, -⟩ := cubes (by omega) (Nat.zero_le _) (Nat.zero_le _) le_rfl
    (onLocalCubes_isSmallNearCut G L α δ₀) hb
  obtain ⟨⟨Ω, hD, hΩ⟩, -⟩ := cubes (Nat.zero_le _) (by omega) (Nat.zero_le _) le_rfl
    (onLocalCubes_isSmallNear G L (by omega) α δ₀)
  exact h₁.hasResidualDefect h₂ hC₃.le hR (fun x hx μ ↦ hΩ.isU_sub_unit (hD ▸ hx) μ)
    (fun y hy ↦ s.cubeShift_regB_subset b hme heM hj c hj₀ hy) ht

end WilsonLoop

end CoreLean
