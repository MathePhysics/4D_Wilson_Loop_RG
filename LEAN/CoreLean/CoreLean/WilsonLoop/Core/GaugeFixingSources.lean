module

public import CoreLean.WilsonLoop.Core.TwoRunResidualBounds
import CoreLean.RetainedFluctuationPropagatorGaugeBound
import CoreLean.WalkFactor
import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.WilsonLoop.Core.DivergenceErrorSources
import CoreLean.WilsonLoop.Core.GaugeFixingDefect
import CoreLean.WilsonLoop.Core.TwoRunDataDefect

/-!
# The sources of the gauge-fixing part at penalty one

The gauge-fixing part of the defect of the one-form operator is
`⟨D*_Ũ χQ₁F, r_A⟩_A - ⟨D*_U F, r_B⟩_B` with the gauge-fixing residuals `r_A`, `r_B` of the two runs.
By the local relations of the divergence, `D*_Ũ χQ₁F = Q'₁D*_U F + e(F)`, it is
`⟨D*_U F, 𝓛'r_A - r_B⟩_B + ⟨e(F), r_A⟩_A`. The second term has the sources of
`IsCollarExtension.exists_pairForm0_divergence_sub_eq`.

## Main statements

* `Lattices.SeqDom.IsLocalShift.gaugeFixingPart_one_eq`: the gauge-fixing part by the residuals.
* `Lattices.SeqDom.IsLocalShift.exists_hasGaugeFixingSources_of_margin`: the gauge-fixing sources on
  one local shift, from the bounds `HasResidualBounds` of the residuals, a hypothesis here.
* `exists_gaugeFixing_sources_one_of_residualBounds`: the same on the local cubes.

## Implementation notes

The bounds of `r_A` and `D_Ũ r_A` at the blocks near a given one are compared with the weighted norm
at that block: these blocks are at distance at most `8L`, hence at most nine shells apart. Of
`HasResidualBounds` only the bounds `coarse`, `lift` and `difference` are used.

## References

Supplement `prop:form-defect`, `eq:gauge-fixing-split-core`, `eq:projection-defect-core-bound`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths PairConcrete
  RetainedUnit Transports ConcretePairing SFBounds SmallFieldBlocks AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-! ### The weighted norms at neighbouring blocks -/

section Weights

variable {ι : Type*} {d : ι → ι → ℝ} {m : ι → ℤ} {L W : ℝ} {y y' : ι}

/-- Two blocks at a distance of at most eight separation widths are at most nine shells apart
([WL] `lem:shell-reduction`). -/
private theorem abs_shell_sub_le (hd : IsShellDist d m W) (hL : 0 < L) (hW : L ≤ W)
    (h : d y y' ≤ 8 * L) : |(m y : ℝ) - m y'| ≤ 9 := by
  by_contra! h'
  nlinarith [hd.crossing y y']

/-- The weight of [WL] `eq:defect-sources` at a block which is at most nine shells apart. -/
private theorem shellWeight_le_of_abs_sub_le {β : ℝ} (hL : 1 ≤ L) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1)
    {n n' : ℤ} (h : |(n : ℝ) - n'| ≤ 9) : shellWeight L β n' ≤ L ^ 9 * shellWeight L β n := by
  have hL₀ : 0 < L := by linarith
  rw [shellWeight, shellWeight, ← Real.rpow_natCast, ← Real.rpow_add hL₀]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have h₁ : max (n : ℝ) 0 - max (n' : ℝ) 0 ≤ 9 :=
    ((le_abs_self _).trans (abs_max_sub_max_le_abs _ _ _)).trans h
  push_cast
  nlinarith

/-- The weighted norm [WL] `eq:weighted-shell-norm` at a block at distance at most `8L`. -/
private theorem weightedShellNorm_le_of_dist_le [Finite ι] (hd : IsShellDist d m W) (hL : 1 ≤ L)
    (hW : L ≤ W) {η ν : ℝ} (hη : 0 < η) {ℓ : ι → ℝ} (hℓ : ∀ w, ℓ w = L ^ (m w : ℝ) * η)
    (hν₀ : 0 ≤ ν) (hν : ν ≤ 1) {u : ι → ℝ} (hu : ∀ w, 0 ≤ u w) (h : d y y' ≤ 8 * L) :
    weightedShellNorm d ℓ ν u y' ≤ Real.exp (8 * L) * L ^ 9 * weightedShellNorm d ℓ ν u y := by
  have hL₀ : 0 < L := by linarith
  have hpos (w) : 0 < ℓ w := by rw [hℓ]; positivity
  have : Nonempty ι := ⟨y⟩
  refine ciSup_le fun v ↦ ?_
  have hy := hpos y
  have hy' := hpos y'
  have hv := hpos v
  have h₁ : Real.exp (-(ν * d y' v)) ≤ Real.exp (8 * L) * Real.exp (-(ν * d y v)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [hd.triangle y y' v, hd.nonneg y y']
  have h₂ : ℓ y' ≤ L ^ 9 * ℓ y := by
    rw [hℓ, hℓ, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hL₀]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL ?_) hη.le
    have := (abs_le.1 (abs_shell_sub_le hd hL₀ hW h)).1
    push_cast
    linarith
  calc _ ≤ Real.exp (8 * L) * Real.exp (-(ν * d y v)) * (L ^ 9 * ℓ y / ℓ v) * u v := by
        have := hu v
        gcongr
    _ = Real.exp (8 * L) * L ^ 9 * (Real.exp (-(ν * d y v)) * (ℓ y / ℓ v) * u v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_weightedShellNorm d ℓ ν u y v) (by positivity)

end Weights

/-! ### The sources on a local shift -/

/-- The divergence error and the residual of run A, in the coordinates before a site cast. -/
private theorem pairForm0_Ds1_sub_castₗ {r n : ℕ} [NeZero r] [NeZero n] (e : r = n) (b : ℂ)
    (W : Config N r) (D : Set (Site n)) (A : Form1 N r) (g : Form0 N r) (f : Form0 N n) :
    pairForm0 b (Ds1 b (W.cast e) (Form1.restrictOn (· ∈ D) (Form1.castₗ e A)) -
        Form0.castₗ e g) f =
      pairForm0 b (Ds1 b W (Form1.restrictOn (· ∈ Site.cast e ⁻¹' D) A) - g)
        ((Form0.castₗ e).symm f) := by
  subst e
  rfl

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0
local notation "D₁" => Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
local notation "up₁" => up (hS S) S.mT (S.k + 1) 0
local notation "W₁" U => Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U

/-- The residual of run A vanishes off the cut-off domain (Supplement `prop:form-defect`). -/
theorem coarseResidual_apply_of_notMem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 s.fine)) (A : Form1 N (SequenceAverages.N0 s.fine))
    {x : Site (SequenceAverages.N0 S)} (hx : x ∉ s.dir) : s.coarseResidual hG U A x = 0 := by
  have h := retainedFluctuation_RsD_supported hG s.E (firstAverage (fun _ ↦ True) logM U)
    (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A))
  exact (congrFun h x).symm.trans (Set.indicator_of_notMem (s := s.dir) (f := fun z ↦ piProj hG
    (s.coarseResidual hG U A z)) hx)

/-- The gauge-fixing part at penalty one by the residuals of the two runs (Supplement
`eq:gauge-fixing-split-core`), with the divergence error on the lattice of the average. -/
theorem gaugeFixingPart_one_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 s.fine)) (D : Set (Site (SequenceAverages.N0 s.fine)))
    (F A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.gaugeFixingPart U D hG 1 F A =
      pairForm0 (aC s.fine) (Ds1 (aC s.fine) U F)
          (firstLift U (s.coarseResidual hG U A) - s.fineResidual hG U D A) +
        pairForm0 (aC S) (Ds1 (aC S) (W₁ U) (Form1.restrictOn (· ∈ D₁)
            (Qstep (hS S) S.mT (S.k + 1) 0 U F)) -
          QpStep (hS S) S.mT (S.k + 1) 0 U (Ds1 (aC s.fine) U F))
          ((Form0.castₗ e₀).symm (s.coarseResidual hG U A)) := by
  have h₁ := pairForm0_Ds1_sub_castₗ e₀ (aC S) (W₁ U) s.dir
    (Qstep (hS S) S.mT (S.k + 1) 0 U F)
    (QpStep (hS S) S.mT (S.k + 1) 0 U (Ds1 (aC s.fine) U F)) (s.coarseResidual hG U A)
  let dA : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
    (Ds1L (aC S) (firstAverage (fun _ ↦ True) logM U) ∘ₗ
      (Form1.restrictOn (· ∈ s.dir)).toLinearMap) ∘ₗ firstQ U
  let Q : Form0 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) := firstQp U
  have hQ : LinearMap.IsAdjointPair (pairForm0 (aC s.fine)) (pairForm0 (aC S)) Q (firstLift U) :=
    fun g f ↦ (wpair_symm _ _ _).trans
      ((s.pairForm0_firstLift_fine U f g).symm.trans (wpair_symm _ _ _))
  rw [← h₁]
  exact GaugeFixing.pairing_sub_pairing_eq_add _ _ Q (firstLift U) hQ dA (Ds1L (aC s.fine) U)
    (dA - Q ∘ₗ Ds1L (aC s.fine) U) (add_sub_cancel _ _).symm F _ _

/-- A block of the average near a site of a block of run B lies in a shared block at distance at
most `8L` (Supplement `def:two-local-sequences`, [WL] `eq:shell-norm`). -/
theorem exists_mem_sharedSites_of_dinf_up (hR : S.L ≤ S.R * S.L ^ S.mM)
    {w : detB s.fine.toDomSeq} {x : Site (SequenceAverages.N0 s.fine)} (hx : x ∈ s.fineSites w)
    {y : Site (nn (hS S) S.mT (S.k + 1) 1)} (hy : y ∈ D₁)
    (hxy : dinf x (up₁ y) ≤ 4 * hS S + 1) :
    ∃ w', y.cast e₀ ∈ s.sharedSites w' ∧ s.formDist w w' ≤ 8 * S.L := by
  obtain ⟨w', hw'⟩ := s.exists_mem_sharedSites hy
  refine ⟨w', hw', (s.formDist_le w w').trans ?_⟩
  have hL := L_eq S
  have hyx : dinf (up₁ y) x ≤ 4 * hS S + 1 := (dinf_comm _ _).trans_le hxy
  obtain ⟨z, hz, hd, hyz⟩ := mem_shellSites_of_dinf s.fine hR w.2 hx (z := up₁ y)
    (hyx.trans (by change _ ≤ 2 * S.L; omega)) (.inl (hyx.trans_lt (by change _ < 2 * S.L; omega)))
  have h₁ := bc_of_mem_blk s.fine.toDomSeq hz hyz
  have h₂ := bc_of_mem_blk s.fine.toDomSeq w'.2 (s.mem_dir_and_up_mem_fineSites hw').2
  rwa [← h₂, h₁]

/-- The separation width of a shift as a multiple of the spacing. -/
private theorem le_RM (hR : S.L ≤ S.R * S.L ^ S.mM) : (S.L : ℝ) ≤ S.toContSeq.RM := by
  change (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  exact_mod_cast hR

/-- The weighted norm of Supplement `prop:form-defect` at a block at distance at most `8L`. -/
theorem gaugeFormNorm_le_of_formDist_le (hR : S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 s.fine)) (β : ℝ) {δ₀ : ℝ} (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (A : Form1 N (SequenceAverages.N0 s.fine)) {w w' : detB s.fine.toDomSeq}
    (h : s.formDist w w' ≤ 8 * S.L) :
    gaugeFormNorm s U β A δ₀ w' ≤
      Real.exp (8 * S.L) * (S.L : ℝ) ^ 9 * gaugeFormNorm s U β A δ₀ w :=
  weightedShellNorm_le_of_dist_le s.isShellDist_form_sc (by exact_mod_cast S.Lpos) (le_RM hR)
    (eta_pos S.Lpos) (fun v ↦ by rw [Int.cast_natCast, Real.rpow_natCast]; rfl)
    (by linarith [hδ.1]) (by linarith [hδ.2]) (fun v ↦ localFormNorm_nonneg s.fine U β A v) h

/-- The weight `ϖ` of [WL] `eq:defect-sources` at a block at distance at most `8L`. -/
theorem shellWeight_formShell_le_of_formDist_le (hR : S.L ≤ S.R * S.L ^ S.mM) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {w w' : detB s.fine.toDomSeq} (h : s.formDist w w' ≤ 8 * S.L) :
    shellWeight S.L β (s.formShell w') ≤ (S.L : ℝ) ^ 9 * shellWeight S.L β (s.formShell w) :=
  shellWeight_le_of_abs_sub_le (by exact_mod_cast S.Lpos) hβ.1.le hβ.2.le
    (abs_shell_sub_le s.isShellDist_form (by exact_mod_cast S.Lpos) (le_RM hR) h)

/-- The size `q` of the value source near a block of run B (Supplement `prop:form-defect`): on the
shells of index at least two of run B all nearby blocks belong to the cut-off domain and `q` is the
curvature bound `ω`, and on the first two shells the weight is one. -/
private theorem exists_cut_weight (hh : 4 ≤ hS S) (hR : S.L ≤ S.R * S.L ^ S.mM) {β : ℝ}
    (hβ : β ≤ 1) {j : ℕ} {w : detB s.fine.toDomSeq} (hw : s.fine.toDomSeq.sc w ≤ j + 1) {ω : ℝ}
    (hω₁ : ω ≤ 1) (hω : ω ≤ 6 / ((S.L : ℝ) ^ j) ^ 2) {x : Site (SequenceAverages.N0 s.fine)}
    (hx : x ∈ s.fineSites w) :
    ∃ q, ω ≤ q ∧ ((∀ y, dinf x (up₁ y) ≤ 4 * hS S + 1 → y ∈ D₁) ∨ 1 ≤ q) ∧
      q * (S.L : ℝ) ^ s.fine.toDomSeq.sc w ≤ 6 * S.L * shellWeight S.L β (s.formShell w) := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rcases Nat.lt_or_ge 1 (s.fine.toDomSeq.sc w) with h₂ | h₁
  · refine ⟨ω, le_rfl, .inl fun y hy ↦ ?_, mul_pow_le_shellWeight hL₁ hβ hw hω⟩
    refine s.mem_cast_dir_of_dinf_up hh hR ((sc_of_mem_blk s.fine w.2 hx).symm ▸ h₂) ?_
    have hL := L_eq S
    exact ((dinf_comm _ _).trans_le hy).trans (by omega)
  · refine ⟨1, hω₁, .inr le_rfl, ?_⟩
    rw [shellWeight_of_nonpos (by rw [formShell]; omega), one_mul, mul_one]
    have := pow_le_pow_right₀ hL₁ h₁
    rw [pow_one] at this
    linarith

/-- **The gauge-fixing sources at penalty one on one local shift** (Supplement `prop:form-defect`,
“The gauge-fixing part: the sources”), for a field of run B which is small near the cut, provided
the shell indices of run B are at most one above the smallness scale. The bounds of the residuals
of the two runs are a hypothesis, which `WilsonLoop.exists_hasResidualBounds` proves on the local
cubes. The threshold `α` and the factor `C₀` depend on `N` and
`L = 2h + 1` only. -/
theorem exists_hasGaugeFixingSources_of_margin (N h : ℕ) [NeZero N] (hh : 4 ≤ h) :
    ∃ α C₀ : ℝ, 0 < α ∧ 0 < C₀ ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ C : ℝ, 0 ≤ C → ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine))
        (D : Set (Site (SequenceAverages.N0 s.fine))),
        s.IsSmallNearCut G U j α → (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
        s.HasResidualBounds hG U D β δ₀ C → s.HasGaugeFixingSources U D hG 1 β δ₀ (C₀ * C) := by
  obtain ⟨c, C₁, hc, hC₁, hsrc⟩ := IsCollarExtension.exists_pairForm0_divergence_sub_eq N h
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL₀ : 0 < L := by unfold L; exact_mod_cast Nat.succ_pos (2 * h)
  let K := Real.exp (8 * L) * L ^ 9
  have hK : 0 < K := by positivity
  refine ⟨min (1 / 6) (c / 6), 1 + C₁ * (L ^ 9 * K) + C₁ * (6 * L) * K, by positivity,
    by positivity, ?_⟩
  intro β hβ δ₀ hδ C hC S hS' s hR G hG j U D hU hsc hres A hA
  subst hS'
  set α := min (1 / 6 : ℝ) (c / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 / 6 := min_le_left ..
  have hα₂ : α ≤ c / 6 := min_le_right ..
  have hLL : L = S.L := congrArg Nat.cast (L_eq S).symm
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨V, Y, -, H⟩ := s.exists_isCollarExtension hU.one_le (by linarith) hs hQ
  set ω := 6 * α / ((S.L : ℝ) ^ j) ^ 2 with hωd
  have hω₀ : 0 ≤ ω := by positivity
  have hωα : ω ≤ 6 * α := div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))
  have hω₆ : ω ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by rw [hωd]; gcongr; linarith
  let M := gaugeFormNorm s U β A δ₀
  have hab : aC s.fine * (2 * hS S + 1 : ℕ) = aC S := by rw [s.aC_eq_mul_aC_fine, mul_comm]
  obtain ⟨t, v, hid, hb⟩ := hsrc (Nat.succ_pos S.k) (hU.four_le 0) H hω₀ (by linarith)
    (aC_ne s.fine) (r := (Form0.castₗ (nn_succ_succ (hS S) S.mT S.k 0)).symm
      (s.coarseResidual hG U A)) fun y hy ↦ s.coarseResidual_apply_of_notMem hG U A hy
  rw [hab] at hid hb
  refine ⟨firstLift U (s.coarseResidual hG U A) - s.fineResidual hG U D A, t, v, fun F _ ↦ ?_, ?_⟩
  · rw [s.gaugeFixingPart_one_eq, hid F]
    rfl
  intro w x hx μ ν ρ
  obtain ⟨ht, hv⟩ := hb x
  let ϖ := shellWeight S.L β (s.formShell w)
  have hϖ : 0 ≤ ϖ := shellWeight_nonneg (Nat.cast_nonneg _)
  have hM : 0 ≤ M w := s.gaugeFormNorm_nonneg U β δ₀ A w
  have ha : 0 < ‖aC s.fine‖ := norm_pos_iff.2 (aC_ne s.fine)
  have hη : ‖aC s.fine‖ = eta S.L s.fine.k := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos _).le]
  have hη₀ : ‖aC s.fine‖ ≤ sp S.L S.k 0 := by
    rw [← S.sp_shift 0, hη, sp, pow_one]
    exact le_mul_of_one_le_left (hη ▸ ha.le) hL₁
  have hnorm {w'} (h : s.formDist w w' ≤ 8 * S.L) : M w' ≤ K * M w := by
    unfold K
    rw [hLL]
    exact s.gaugeFormNorm_le_of_formDist_le hR U β hδ A h
  -- the gradient source
  have h₁ : ‖t μ ν x‖ ≤ C₁ * (L ^ 9 * K) * (C * ϖ * M w) := by
    have hsp : 0 < sp S.L S.k 0 := Lattices.sp_pos S.Lpos 0
    refine (ht ((sp S.L S.k 0)⁻¹ * (L ^ 9 * K * (C * ϖ * M w))) (by positivity)
      (fun κ y hy hxy ↦ ?_) μ ν).trans ?_
    · obtain ⟨w', hw', hd⟩ := s.exists_mem_sharedSites_of_dinf_up hR hx hy hxy
      have h₀ := hres.difference A hA w' _ hw' κ
      rw [← le_inv_mul_iff₀ hsp] at h₀
      refine h₀.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc _ ≤ C * (L ^ 9 * ϖ) * (K * M w) := by
            have := hnorm hd
            have := s.shellWeight_formShell_le_of_formDist_le hR hβ hd
            have := s.gaugeFormNorm_nonneg U β δ₀ A w'
            rw [hLL]
            gcongr
        _ = _ := by ring
    · calc _ = ‖aC s.fine‖ * (sp S.L S.k 0)⁻¹ * (C₁ * (L ^ 9 * K) * (C * ϖ * M w)) := by ring
        _ ≤ 1 * (C₁ * (L ^ 9 * K) * (C * ϖ * M w)) := by
          gcongr
          rwa [← div_eq_mul_inv, div_le_one₀ hsp]
        _ = _ := one_mul _
  -- the value source
  have h₂ : sp S.L s.fine.k (s.fine.toDomSeq.sc w) * ‖v ρ x‖ ≤
      C₁ * (6 * L) * K * (C * ϖ * M w) := by
    obtain ⟨q, hq, hcut, hqL⟩ := s.exists_cut_weight hh hR hβ.2.le (hsc w) (by linarith) hω₆ hx
    have hq₀ := hω₀.trans hq
    have h₀ := hv (C * (K * M w)) q (by positivity) hq hcut (fun y hy hxy ↦ by
      obtain ⟨w', hw', hd⟩ := s.exists_mem_sharedSites_of_dinf_up hR hx hy hxy
      exact (hres.coarse A hA w' _ hw').trans (mul_le_mul_of_nonneg_left (hnorm hd) hC)) ρ
    rw [sp, ← hη]
    calc _ ≤ (S.L : ℝ) ^ s.fine.toDomSeq.sc w * ‖aC s.fine‖ *
          (C₁ * q * ‖aC s.fine‖⁻¹ * (C * (K * M w))) := by gcongr
      _ = C₁ * (q * (S.L : ℝ) ^ s.fine.toDomSeq.sc w) * K * (C * M w) := by field_simp
      _ ≤ C₁ * (6 * S.L * ϖ) * K * (C * M w) := by gcongr
      _ = _ := by rw [hLL]; ring
  have h₃ := hres.lift A hA w x hx
  calc _ ≤ C * ϖ * M w + C₁ * (L ^ 9 * K) * (C * ϖ * M w) +
        C₁ * (6 * L) * K * (C * ϖ * M w) := add_le_add (add_le_add h₃ h₁) h₂
    _ = (1 + C₁ * (L ^ 9 * K) + C₁ * (6 * L) * K) * C * ϖ * M w := by ring

end Lattices.SeqDom.IsLocalShift

/-- **The gauge-fixing sources at penalty one on the local cubes** (Supplement `prop:form-defect`,
“The gauge-fixing part: the sources”). The bounds of the residuals of the two runs on the same
family of cubes are a hypothesis. `WilsonLoop.exists_hasResidualBounds` proves it for a compact
group and `28 ≤ L`, which gives `exists_gaugeFixing_sources_one`. Only the bound of the field is
lowered. -/
theorem exists_gaugeFixing_sources_one_of_residualBounds [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 9 ≤ L)
    (hres : ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasResidualBounds hG U D β δ₀ C) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasGaugeFixingSources U D hG 1 β δ₀ C := by
  obtain ⟨m₀, e₀, d₀, α, δ₀, hα, hδ, hres⟩ := hres
  obtain ⟨α', C₀, hα', hC₀, H⟩ :=
    Lattices.SeqDom.IsLocalShift.exists_hasGaugeFixingSources_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨m₀, e₀, d₀, min α α', δ₀, by positivity, hδ, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, hres⟩ := hres β hβ
  refine ⟨C₀ * C, by positivity, ?_⟩
  have h₁ := hres.mono le_rfl le_rfl le_rfl (min_le_left α α')
  have h₂ := (onLocalCubes_isSmallNearCut G L α' δ₀).mono (Nat.le_add_left 1 m₀) (Nat.zero_le e₀)
    (Nat.zero_le d₀) (min_le_right α α')
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  obtain ⟨hR, j', hU, hsc⟩ := h₂ S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  exact H β hβ δ₀ hδ C hC.le _ (by subst hSL; rfl) _ hR G hG j' U _ hU hsc
    (h₁ S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb)

end CoreLean
