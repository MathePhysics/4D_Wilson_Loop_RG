module

public import CoreLean.WilsonLoop.Core.TwoRunResidualBounds
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.BlockLiftOscillation
import CoreLean.WilsonLoop.Core.GaugeFixingSources
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.ResidualDifference
import CoreLean.WilsonLoop.Core.SmallOnTransports
import CoreLean.WilsonLoop.Lattice.PathIncrement

/-!
# The lift of the gauge-fixing residual of the coarser run

The first source of the gauge-fixing part of the form defect is `s₂ = 𝓛'r_A - r_B`, where `r_A`,
`r_B` are the residuals of the two runs and `𝓛'` is the transported block-constant lift. By
`s₂ = 𝓛'(r_A - Q'₁r_B) - (1 - 𝓛'Q'₁)r_B` it is bounded by the defect of the residuals and the
oscillation of `r_B` over the blocks of one step, which carry the weight `ϖ_n` of the shell.

## Main statements

* `Lattices.SeqDom.IsLocalShift.cast_mem_dir_of_mem_fineSites`: the blocks of one step which meet a
  block of run B of a positive shell lie over the domain of run A.
* `Lattices.SeqDom.IsLocalShift.cast_mem_sharedSites_of_mem_fineSites`: over this domain, a block of
  one step which meets a block of run B lies over the shared block.
* `Lattices.SeqDom.IsLocalShift.HasOneRunResidualBounds.norm_Ad_hol_fineResidual_sub_le`: the
  oscillation of `r_B` over a block of one step.
* `Lattices.SeqDom.IsLocalShift.exists_norm_firstLift_coarseResidual_sub_le`: the bound of `s₂` for
  one local shift.

## Implementation notes

The bound of `r_A - Q'₁r_B` (`eq:projection-defect-core-bound`) is a hypothesis of the last
statement, for the same form. `WilsonLoop.exists_hasResidualDefect` proves it on the local
cubes. Off the domain of run A the lift vanishes and `s₂ = -r_B`.

The position of the blocks `B¹(y)` (`ofs_up_mem_fineSites`) is pure geometry. It uses the nesting of
the block centres and no estimate of the two runs.

## References

Supplement `prop:form-defect`, `eq:gauge-fixing-split-core`, `eq:projection-defect-core-bound`,
`def:two-local-sequences`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal WilsonLoop LatticePaths Blocks BlockHolonomies RelativeAverage BlockPaths
  Transports

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
  LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The blocks of one step and the blocks of a sequence -/

/-- The sites of the block `B¹(y)` have the centre `Ly` in the lattice of the first step (Core
`def:lattices`). -/
theorem Lattices.SeqDom.cen_one_ofs_up (T : SeqDom) (hk : 0 < T.k)
    (y : Site (nn (hS T) T.mT T.k 1)) (q : Pts (hS T)) :
    cen T.L 1 (ofs (up (hS T) T.mT T.k 0 y) (offP (hS T) q)) = up (hS T) T.mT T.k 0 y := by
  funext ν
  have hL := L_eq T
  refine (eq_cen1 T.L_odd (T.toDomSeq.dvd_N hk) ⟨(y ν).val, ?_⟩ ?_).symm
  · rw [pow_one, hL]
    simp only [up]
    push_cast
    rfl
  · rw [show ofs (up (hS T) T.mT T.k 0 y) (offP (hS T) q) ν - up (hS T) T.mT T.k 0 y ν =
      (offP (hS T) q ν : ZMod _) from add_sub_cancel_left _ _]
    have := offP_inM (hS T) q ν
    refine (cd_intCast_le _).trans ?_
    simp only [half, pow_one]
    omega

/-- Sites with the same centre in the lattice of the first step have the same centre in the lattice
of each later step (Core `def:lattices`). -/
theorem Lattices.SeqDom.cen_eq_of_cen_one_eq (T : SeqDom) {x z : Site (SequenceAverages.N0 T)}
    (h : cen T.L 1 x = cen T.L 1 z) : ∀ {j : ℕ}, 1 ≤ j → j ≤ T.k → cen T.L j x = cen T.L j z := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ ↦ h
  | succ j _ ih => intro hk; rw [← cen_nest T hk x, ← cen_nest T hk z, ih (by omega)]

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0
local notation "up₁" => up (hS S) S.mT (S.k + 1) 0
local notation "C₁" => Site (nn (hS S) S.mT (S.k + 1) 1)

/-- Blocks of run B of a positive shell lie over the domain of run A (Supplement
`def:two-local-sequences`). -/
theorem cast_mem_dir_of_mem_fineSites (hh : 4 ≤ hS S) (hR : S.L ≤ S.R * S.L ^ S.mM)
    {w : detB s.fine.toDomSeq} {y : C₁} {q : Pts (hS S)}
    (hx : ofs (up₁ y) (offP (hS S) q) ∈ s.fineSites w) (hw : 0 < s.formShell w) :
    y.cast e₀ ∈ s.dir := by
  have hsc := sc_of_mem_blk s.fine w.2 hx
  have hd : dinf (ofs (up₁ y) (offP (hS S) q)) (up₁ y) ≤ hS S :=
    GridMaps.dinf_ofs_self_le _ fun σ ↦ abs_le.2 (offP_inM _ q σ)
  refine s.mem_cast_dir_of_dinf_up hh hR (x := ofs (up₁ y) (offP (hS S) q)) (w := y)
    (le_of_le_of_eq ?_ hsc.symm) (((dinf_comm _ _).trans_le hd).trans ?_)
  · unfold formShell at hw
    omega
  · have := L_eq S
    omega

/-- The block `B¹(y)` over a site of a shared block lies in the same block of run B (Supplement
`def:two-local-sequences`(i)). -/
theorem ofs_up_mem_fineSites {w : detB s.fine.toDomSeq} {y : C₁}
    (hy : y.cast e₀ ∈ s.sharedSites w) (q : Pts (hS S)) :
    ofs (up₁ y) (offP (hS S) q) ∈ s.fineSites w := by
  have hu := (Finset.mem_filter.1 (s.mem_dir_and_up_mem_fineSites hy).2).2
  have hsc : 1 ≤ s.fine.toDomSeq.sc w := by
    have h := s.formShell_eq_sc hy
    unfold formShell at h
    omega
  have h₁ := s.fine.cen_one_ofs_up (Nat.succ_pos S.k) y
  have h₂ : ofs (up₁ y) (offP (hS S) (fun _ ↦ ⟨hS S, by omega⟩)) = up₁ y := by
    rw [show offP (hS S) (fun _ ↦ ⟨hS S, by omega⟩) = 0 from funext fun _ ↦ sub_self _, ofs_zero]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  refine (s.fine.cen_eq_of_cen_one_eq ((h₁ q).trans ?_) hsc (s.fine.toDomSeq.sc_le w)).trans hu
  exact (h₁ _).symm.trans (congrArg (cen S.L 1) h₂)

/-- Over the domain of run A, the block `B¹(y)` which meets a block of run B lies over the block of
run A shared with it (Supplement `def:two-local-sequences`). -/
theorem cast_mem_sharedSites_of_mem_fineSites {w : detB s.fine.toDomSeq} {y : C₁} {q : Pts (hS S)}
    (hx : ofs (up₁ y) (offP (hS S) q) ∈ s.fineSites w) (hy : y.cast e₀ ∈ s.dir) :
    y.cast e₀ ∈ s.sharedSites w := by
  obtain ⟨v, hv⟩ := s.exists_mem_sharedSites hy
  obtain rfl : v = w := Subtype.ext <|
    (bc_of_mem_blk s.fine.toDomSeq v.2 (s.ofs_up_mem_fineSites hv q)).symm.trans
      (bc_of_mem_blk s.fine.toDomSeq w.2 hx)
  exact hv

/-- The spacing of run B is at most the shell weight times the spacing of the block (Supplement
`prop:form-defect`, the bound of the oscillation of `φ_B`). -/
theorem sp_zero_le_shellWeight_mul_formSpacing {β : ℝ} (hβ : β ≤ 1) (w : detB s.fine.toDomSeq) :
    sp S.L (S.k + 1) 0 ≤ shellWeight S.L β (s.formShell w) * s.formSpacing w := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h₀ := (SeqDom.sp_pos (k := S.k + 1) S.Lpos 0).le
  have e : s.formSpacing w = (S.L : ℝ) ^ s.fine.toDomSeq.sc w * sp S.L (S.k + 1) 0 := by
    simp only [formSpacing, sp, pow_zero, one_mul]
  rw [e, ← mul_assoc]
  refine le_mul_of_one_le_left h₀ ?_
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ s.fine.toDomSeq.sc w := one_le_pow₀ hL
  rcases le_total (s.formShell w) 0 with hn | hn
  · rwa [shellWeight_of_nonpos hn, one_mul]
  rw [shellWeight_of_nonneg hn, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
  refine Real.one_le_rpow hL ?_
  have h₁ : ((s.formShell w : ℤ) : ℝ) = (s.fine.toDomSeq.sc w : ℝ) - 1 := by simp [formShell]
  have h₂ : (0 : ℝ) ≤ s.formShell w := by exact_mod_cast hn
  nlinarith

/-- The lift on the block `B¹(y)` reads the value of the field of run A at `y` (Supplement
`def:two-local-sequences`(iv)). -/
theorem firstLift_apply_ofs (U : Config N (SequenceAverages.N0 s.fine))
    (g : Form0 N (SequenceAverages.N0 S)) (y : C₁) (q : Pts (hS S)) :
    firstLift U g (ofs (up₁ y) (offP (hS S) q)) =
      Ad (trans U (up₁ y) (hS S) q)⁻¹ (g (y.cast e₀)) :=
  blockLift_apply_ofs (Nat.succ_pos _) U _ y q

/-- The second expression for the source `s₂` in Supplement `eq:gauge-fixing-split-core`, on the
block `B¹(y)`: the defect `g - Q'₁f` at `y`, moved to the block, less `(1 - 𝓛'Q'₁)f`. -/
theorem firstLift_apply_ofs_sub (U : Config N (SequenceAverages.N0 s.fine))
    (g : Form0 N (SequenceAverages.N0 S)) (f : Form0 N (SequenceAverages.N0 s.fine)) (y : C₁)
    (q : Pts (hS S)) :
    firstLift U g (ofs (up₁ y) (offP (hS S) q)) - f (ofs (up₁ y) (offP (hS S) q)) =
      Ad (trans U (up₁ y) (hS S) q)⁻¹ (g (y.cast e₀) - firstQp U f (y.cast e₀)) -
        (f (ofs (up₁ y) (offP (hS S) q)) - blockLift (hS S) S.mT (S.k + 1) 0 U
          (QpStep (hS S) S.mT (S.k + 1) 0 U f) (ofs (up₁ y) (offP (hS S) q))) := by
  have h₁ := blockLift_apply_ofs (Nat.succ_pos S.k) U (QpStep (hS S) S.mT (S.k + 1) 0 U f) y q
  have h₂ : firstQp U f (y.cast e₀) = QpStep (hS S) S.mT (S.k + 1) 0 U f y :=
    Form0.castₗ_apply_cast e₀ _ _
  have key {T : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b c X : Matrix (Fin N) (Fin N) ℂ}
      (hX : X = Ad T c) : Ad T a - b = Ad T (a - c) - (b - X) := by
    rw [hX, Ad_sub]
    abel
  exact (congrArg (· - f (ofs (up₁ y) (offP (hS S) q))) (s.firstLift_apply_ofs U g y q)).trans
    (key (h₁.trans (congrArg _ h₂.symm)))

/-! ### The residual of run B over a block of one step -/

section Residual

variable [NeZero N] {G : GaugeGroup N}

/-- The residual of run B on its domain is the source less its projection (Supplement
`prop:form-defect`). -/
theorem fineResidual_apply_of_mem (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    {D : Set (Site (SequenceAverages.N0 s.fine))} (A : Form1 N (SequenceAverages.N0 s.fine))
    {x : Site (SequenceAverages.N0 s.fine)} (hx : x ∈ D) :
    s.fineResidual hG U D A x = piProj hG (Ds1 (aC s.fine) U A x) - s.fineProjection hG U D A x :=
  congrArg (· - s.fineProjection hG U D A x)
    (Set.indicator_of_mem hx fun z ↦ piProj hG (Ds1 (aC s.fine) U A z))

variable {s} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set (Site (SequenceAverages.N0 s.fine))} {β δ₀ C K : ℝ}

/-- The projection `φ_B` changes by at most the shell weight along a bond which starts on a block
of run B (Supplement `prop:form-defect`). -/
theorem HasOneRunResidualBounds.norm_Ad_fineProjection_sub_le
    (h : s.HasOneRunResidualBounds hG U D β δ₀ C) (hβ : β ≤ 1)
    (A : Form1 N (SequenceAverages.N0 s.fine)) {w : detB s.fine.toDomSeq}
    {x : Site (SequenceAverages.N0 s.fine)} (hx : x ∈ s.fineSites w) (μ : Fin 4) :
    ‖Ad (U μ x) (s.fineProjection hG U D A (x + unit _ μ)) - s.fineProjection hG U D A x‖ ≤
      C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w := by
  have hw : 0 ≤ shellWeight S.L β (s.formShell w) := shellWeight_nonneg (Nat.cast_nonneg _)
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (h.fineProjection A w x hx μ)
  refine (sp_mul_norm_D0 (S := s.fine) U (s.fineProjection hG U D A) μ x).symm.trans_le ?_
  calc _ ≤ shellWeight S.L β (s.formShell w) * s.formSpacing w * _ :=
        mul_le_mul_of_nonneg_right (s.sp_zero_le_shellWeight_mul_formSpacing hβ w) (norm_nonneg _)
    _ ≤ shellWeight S.L β (s.formShell w) * (C * gaugeFormNorm s U β A δ₀ w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb hw
    _ = _ := by ring

/-- **The oscillation of the residual `r_B` over a block `B¹(y)`** of the domain of run A
(Supplement `prop:form-defect`, “The gauge-fixing part: the sources”), along the shortest paths
from the centre: that of `f_B` is a bound of the divergence, that of `φ_B` the sum of its covariant
differences. The links of the field in the block have values in the gauge group. -/
theorem HasOneRunResidualBounds.norm_Ad_hol_fineResidual_sub_le
    (h : s.HasOneRunResidualBounds hG U D β δ₀ C) (hK : s.HasDivergenceBounds U β K)
    (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K) (hβ : β ≤ 1) (hn : 8 * hS S < nn (hS S) S.mT (S.k + 1) 0)
    {w : detB s.fine.toDomSeq} {y : C₁} (hy : y.cast e₀ ∈ s.sharedSites w)
    (hD : RegB (up₁ y) (hS S) ⊆ D)
    (hU : ∀ μ x, x ∈ RegB (up₁ y) (hS S) → x + unit _ μ ∈ RegB (up₁ y) (hS S) →
      U μ x ∈ G.carrier)
    (A : Form1 N (SequenceAverages.N0 s.fine)) {z : Site (SequenceAverages.N0 s.fine)}
    (hz : z ∈ RegB (up₁ y) (hS S)) {γ : List (Bond (SequenceAverages.N0 s.fine))}
    (hγ : IsShortest (up₁ y) z γ) :
    ‖Ad (U.hol γ) (s.fineResidual hG U D A z) - s.fineResidual hG U D A (up₁ y)‖ ≤
      (√N * K + 4 * hS S * C) * shellWeight S.L β (s.formShell w) *
        gaugeFormNorm s U β A δ₀ w := by
  set ϖ := shellWeight S.L β (s.formShell w)
  set g := gaugeFormNorm s U β A δ₀ w
  have hϖ : 0 ≤ ϖ := shellWeight_nonneg (Nat.cast_nonneg _)
  have hg : 0 ≤ g := s.gaugeFormNorm_nonneg U β δ₀ A w
  let R := RegB (up₁ y) (hS S)
  have ho : up₁ y ∈ R := ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  have hR : R ⊆ s.fineSites w := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨q, rfl⟩ := offP_surj _ hv
    exact s.ofs_up_mem_fineSites hy q
  have hd : dinf z (up₁ y) ≤ hS S := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact GridMaps.dinf_ofs_self_le _ fun σ ↦ abs_le.2 (hv σ)
  have hγR : ∀ b ∈ γ, b.site ∈ R ∧ b.plus ∈ R :=
    hγ.mem_boxR (lo := fun _ ↦ -(hS S : ℤ)) (hi := fun _ ↦ hS S) (K := 2 * hS S)
      (fun _ ↦ by push_cast; linarith) (lt_of_eq_of_lt (by ring) hn) ho hz
  have hpos : ∀ b ∈ γ, b.posCoord.2 ∈ R ∧ U b.posCoord.1 b.posCoord.2 ∈ G.carrier := by
    rintro ⟨x, μ, t⟩ hb
    obtain ⟨h₁, h₂⟩ := hγR _ hb
    cases t
    · exact ⟨h₂, hU μ (x - unit _ μ) h₂ (Set.mem_of_eq_of_mem (sub_add_cancel x _) h₁)⟩
    · exact ⟨h₁, hU μ x h₁ h₂⟩
  have hhol : U.hol γ ∈ G.carrier := hol_mem_of_forall_bond fun b hb ↦ (hpos b hb).2
  have hlen : (γ.length : ℝ) ≤ 4 * hS S := by
    have h₁ : γ.length ≤ 4 * hS S := hγ.2.2.trans_le ((Blocks.d1_le_four_dinf _ _).trans
      (Nat.mul_le_mul_left 4 ((dinf_comm _ _).trans_le hd)))
    exact_mod_cast h₁
  -- The source, whose projection commutes with the transport.
  have hf : ‖piProj hG (Ad (U.hol γ) (Ds1 (aC s.fine) U A z) - Ds1 (aC s.fine) U A (up₁ y))‖ ≤
      √N * (K * ϖ * g) := by
    refine (WalkGSeries.norm_piProj_le hG _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (hK.oscillation A w y hy _ z (by simp) (hd.trans (by omega)) γ hγ).trans
      (mul_le_mul_of_nonneg_left (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w) (by positivity))
  -- The projection, by its covariant differences along the path.
  have hφ : ‖Ad (U.hol γ) (s.fineProjection hG U D A z) - s.fineProjection hG U D A (up₁ y)‖ ≤
      4 * hS S * (C * ϖ * g) := by
    have hp := norm_transport_sub_le_of_forall_bond hγ (fun b hb ↦ (hpos b hb).2)
      (f := s.fineProjection hG U D A) fun b hb ↦
        h.norm_Ad_fineProjection_sub_le hβ A (hR (hpos b hb).1) b.dir
    rw [← hγ.2.2] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have e : Ad (U.hol γ) (s.fineResidual hG U D A z) - s.fineResidual hG U D A (up₁ y) =
      piProj hG (Ad (U.hol γ) (Ds1 (aC s.fine) U A z) - Ds1 (aC s.fine) U A (up₁ y)) -
        (Ad (U.hol γ) (s.fineProjection hG U D A z) - s.fineProjection hG U D A (up₁ y)) := by
    rw [s.fineResidual_apply_of_mem hG U A (hD hz), s.fineResidual_apply_of_mem hG U A (hD ho),
      Ad_sub, WalkFamilies.proj_sub', proj_Ad_of_mem_lieCStabilizer hG
        (GaugeGroup.carrier_le_lieCStabilizer hhol)]
    abel
  rw [e]
  refine (norm_sub_le_of_le hf hφ).trans_eq ?_
  ring

/-- **The term `(1 - 𝓛'Q'₁)r_B`** of Supplement `eq:gauge-fixing-split-core` on a block `B¹(y)` of
the domain of run A, for a field with a unitary extension `V` whose plaquettes `ω` are small. -/
theorem HasOneRunResidualBounds.norm_fineResidual_sub_blockLift_QpStep_le
    (h : s.HasOneRunResidualBounds hG U D β δ₀ C) (hK : s.HasDivergenceBounds U β K)
    (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K) (hβ : β ≤ 1) (hn : 8 * hS S + 2 ≤ nn (hS S) S.mT (S.k + 1) 0)
    {V : Config N (nn (hS S) S.mT (S.k + 1) 0)} {W : Config N (nn (hS S) S.mT (S.k + 1) 1)}
    {Y : Finset (Site (nn (hS S) S.mT (S.k + 1) 0))} {ω : ℝ}
    (H : IsCollarExtension (h := hS S) (m := S.mT) (k := S.k + 1) (j := 0) U V W
      (Site.cast e₀ ⁻¹' s.dir) Y ω) (hω₀ : 0 ≤ ω)
    (hω : √N * (4 * (2 * hS S + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024)
    {w : detB s.fine.toDomSeq}
    (hωw : ω ≤ 6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w))
    {y : C₁} (hy : y.cast e₀ ∈ s.sharedSites w) (hD : RegB (up₁ y) (hS S) ⊆ D)
    (hU : ∀ μ x, x ∈ RegB (up₁ y) (hS S) → x + unit _ μ ∈ RegB (up₁ y) (hS S) →
      U μ x ∈ G.carrier) (A : Form1 N (SequenceAverages.N0 s.fine)) (q : Pts (hS S)) :
    ‖s.fineResidual hG U D A (ofs (up₁ y) (offP (hS S) q)) -
        blockLift (hS S) S.mT (S.k + 1) 0 U
          (QpStep (hS S) S.mT (S.k + 1) 0 U (s.fineResidual hG U D A))
          (ofs (up₁ y) (offP (hS S) q))‖ ≤
      (2 * (√N * K + 4 * hS S * C) + 288 * √N * (2 * hS S + 1 : ℕ) ^ 3 * C) *
        shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w := by
  have hg : 0 ≤ gaugeFormNorm s U β A δ₀ w := s.gaugeFormNorm_nonneg U β δ₀ A w
  refine (H.norm_sub_blockLift_QpStep_le (Nat.succ_pos S.k) (le_trans (by omega) hn) hω₀ hω
    (s.mem_dir_and_up_mem_fineSites hy).1 (M := C * gaugeFormNorm s U β A δ₀ w) ?_
    (fun z hz γ hγ ↦ h.norm_Ad_hol_fineResidual_sub_le hK hC₀ hK₀ hβ (by omega) hy hD hU A hz hγ)
    q).trans ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p, rfl⟩ := offP_surj _ hv
    exact h.fine A w _ (s.ofs_up_mem_fineSites hy p)
  calc _ ≤ 2 * ((√N * K + 4 * hS S * C) * shellWeight S.L β (s.formShell w) *
          gaugeFormNorm s U β A δ₀ w) + 48 * √N * (2 * hS S + 1 : ℕ) ^ 2 *
        (6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w)) *
          (C * gaugeFormNorm s U β A δ₀ w) := by gcongr
    _ = _ := by ring

end Residual

/-! ### The source `s₂` -/

variable (N) in
/-- **The source `s₂ = 𝓛'r_A - r_B`** of Supplement `prop:form-defect`,
`eq:gauge-fixing-split-core`, for one local shift and a field small near the cut. On every block of
run B, the extra shell included, it is at most the shell weight times the weighted norm of the form.
The bounds of each run and the oscillation of the divergence are hypotheses, and so is the bound of
the defect `r_A - Q'₁r_B` for the same form (`eq:projection-defect-core-bound`), which
`WilsonLoop.exists_hasResidualDefect` proves on the local cubes. The threshold `α` and the number
`c` depend on `N` and `L = 2h + 1` only. -/
theorem exists_norm_firstLift_coarseResidual_sub_le (h : ℕ) [NeZero N] (hh : 4 ≤ h) :
    ∃ α c : ℝ, 0 < α ∧ 0 ≤ c ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine))
        (D : Set (Site (SequenceAverages.N0 s.fine))) {δ₀ C K Kd : ℝ},
        s.IsSmallNearCut G U j α → (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
        (∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
          y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
            RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D) →
        s.HasOneRunResidualBounds hG U D β δ₀ C → s.HasDivergenceBounds U β K →
        0 ≤ C → 0 ≤ K → 0 ≤ Kd →
      ∀ A : Form1 N (SequenceAverages.N0 s.fine),
        (∀ (w : detB s.fine.toDomSeq), ∀ x ∈ s.sharedSites w,
          ‖s.coarseResidual hG U A x - firstQp U (s.fineResidual hG U D A) x‖ ≤
            Kd * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w) →
      ∀ (w : detB s.fine.toDomSeq), ∀ x ∈ s.fineSites w,
        ‖firstLift U (s.coarseResidual hG U A) x - s.fineResidual hG U D A x‖ ≤
          (Kd + c * (K + C)) * shellWeight S.L β (s.formShell w) *
            gaugeFormNorm s U β A δ₀ w := by
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let a : ℝ := 24576 * √N * (2 * h + 1 : ℕ) ^ 2
  have ha : 0 < a := by positivity
  let c : ℝ := 2 * √N + 8 * h + 288 * √N * (2 * h + 1 : ℕ) ^ 3 + 1
  refine ⟨min 1 a⁻¹, c, by positivity, by positivity, ?_⟩
  intro β hβ S hS' s hR G hG j U D δ₀ C K Kd hU hsc hgeo h₁ hK hC₀ hK₀ hKd A hdef w x hx
  subst hS'
  set α := min 1 a⁻¹
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hg : 0 ≤ gaugeFormNorm s U β A δ₀ w := s.gaugeFormNorm_nonneg U β δ₀ A w
  have hϖ : 0 ≤ shellWeight S.L β (s.formShell w) := shellWeight_nonneg (Nat.cast_nonneg _)
  have hB := h₁.fine A w x hx
  obtain ⟨⟨y, q⟩, rfl⟩ :=
    (RetainedUnit.blockDec_bijective (hS S) S.mT (S.k + 1) 0 (Nat.succ_pos _)).2 x
  have hc : 0 ≤ c := by positivity
  by_cases hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir
  swap
  · -- Off the domain of run A the lift vanishes and the shell is at most zero.
    have hϖ₁ : shellWeight S.L β (s.formShell w) = 1 :=
      shellWeight_of_nonpos (not_lt.1 fun hw ↦ hy (s.cast_mem_dir_of_mem_fineSites hh hR hx hw))
    have hlift : firstLift U (s.coarseResidual hG U A)
        (ofs (up (hS S) S.mT (S.k + 1) 0 y) (offP (hS S) q)) = 0 := by
      refine (s.firstLift_apply_ofs U _ y q).trans ?_
      rw [s.coarseResidual_apply_of_notMem hG U A hy, BlockAverageTransports.Ad_zero]
    refine (congrArg norm (congrArg (· - _) hlift)).trans_le ?_
    rw [zero_sub, norm_neg, hϖ₁, mul_one]
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ hg)
    have hc₁ : 1 ≤ c := le_add_of_nonneg_left (by positivity)
    nlinarith
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨V, Y, hYQ, H⟩ := s.exists_isCollarExtension hU.one_le (hα₁.trans one_le_two) hs hQ
  set ω := 6 * α / ((S.L : ℝ) ^ j) ^ 2
  have hω₀ : 0 ≤ ω := by positivity
  have hω : ω ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by
    unfold ω
    gcongr
    linarith
  have hω₁ : √N * (4 * (2 * hS S + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024 := by
    have h₂ : ω ≤ 6 * a⁻¹ :=
      (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))).trans
        (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
    calc _ ≤ √N * (4 * (2 * hS S + 1 : ℕ) ^ 2 * (6 * a⁻¹)) := by gcongr
      _ = a * a⁻¹ / 1024 := by unfold a; ring
      _ = 1 / 1024 := by rw [mul_inv_cancel₀ ha.ne']
  have hωw : ω ≤ 6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w) := by
    rw [← L_eq S]
    exact (le_mul_of_one_le_right hω₀ (one_le_pow₀ hL₁)).trans
      (mul_pow_le_shellWeight hL₁ hβ.2.le (hsc w) hω)
  have hn : 8 * hS S + 2 ≤ nn (hS S) S.mT (S.k + 1) 0 := by
    rw [nn_succ _ _ _ 0 (Nat.succ_pos S.k)]
    have := hU.four_le 1
    nlinarith
  have hblock {z} (hz : z ∈ RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S)) : z ∈ Q :=
    (hYQ _).1 (H.mem_of_mem_regB hy hz)
  have hyw := s.cast_mem_sharedSites_of_mem_fineSites hx hy
  have hosc := h₁.norm_fineResidual_sub_blockLift_QpStep_le hK hC₀ hK₀ hβ.2.le hn H hω₀ hω₁ hωw
    hyw (hgeo y hy) (fun μ z h₂ h₃ ↦ hs.mem_carrier (hblock h₂) (hblock h₃)) A q
  have hlift := (SupportCont.opNorm_Ad_unitary (H.isU_trans (by omega) hω₁ hy q).inv _).trans_le
    (hdef w _ hyw)
  refine (congrArg norm (s.firstLift_apply_ofs_sub U (s.coarseResidual hG U A)
    (s.fineResidual hG U D A) y q)).trans_le ((norm_sub_le_of_le hlift hosc).trans ?_)
  have hconst : 2 * (√N * K + 4 * hS S * C) + 288 * √N * (2 * hS S + 1 : ℕ) ^ 3 * C ≤
      c * (K + C) := by
    have e : c * (K + C) = 2 * (√N * K + 4 * hS S * C) +
        288 * √N * (2 * hS S + 1 : ℕ) ^ 3 * C +
      ((8 * hS S + 288 * √N * (2 * hS S + 1 : ℕ) ^ 3 + 1) * K + (2 * √N + 1) * C) := by
      unfold c
      ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hϖ) hg
  exact (add_le_add le_rfl hfin).trans_eq (by ring)

end Lattices.SeqDom.IsLocalShift

end CoreLean
