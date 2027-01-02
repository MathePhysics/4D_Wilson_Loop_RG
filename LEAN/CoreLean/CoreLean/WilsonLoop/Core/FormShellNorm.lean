module

public import CoreLean.WilsonLoop.Core.FormDefect
public import CoreLean.WilsonLoop.Core.SmallFieldShellNorm
import CoreLean.PropagatorsCorGaugeTrivialVector
import CoreLean.WalkVecLocalD
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.OneRunShellNorm
import CoreLean.WilsonLoop.Core.ReblockInvariance
import CoreLean.WilsonLoop.Core.SmallFieldNormGauge
import CoreLean.WilsonLoop.Core.StabilizerCovariance

/-!
# The shell norm of the one-form propagator at a small field near a wide domain

## Main statements

* `shellNorm1_gauge`: the shell norm of a one-form is invariant under unitary gauge transformations.
* `localFormNorm_eq_of_eqOn_layerNbhd`, `localFormNorm_cfgX_le_mul_truncD`: the local shell norm of
  a one-form supported in a Dirichlet domain reads the configuration near the domain only, and
  changes by a factor at most two when a regular exponential field is truncated to the domain.
* `exists_localFormNorm_GsD_le`: the local shell norm of `G_D f`, for a source `f` on one block and
  for every field which is small near a wide domain.

## Implementation notes

The steps are those for the scalar propagator in `exists_shellNorm_Gp_le`, with the sixteen
components of the covariant gradient of a one-form for the four of a function. The bound contains
the pointwise estimates of `G_D f` and `∇_V G_D f` on the blocks of the shell, by
`norm_le_mul_shellNorm1` and `norm_gradU_le_shellNorm1`.

## References

[WL] `eq:shell-norm`, Core `thm:propagators`(iii), (iv), (v), (viii), `lem:holder-transports`,
`lem:cube-small-field`, Supplement `prop:form-galerkin`, `prop:data-operators`,
`def:two-local-sequences`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBox SFBox.SeqDomBox
  SFBounds Transports WalkLocal RetainedSmallField PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

/-! ### The shell norm of a one-form -/

section Shell

variable {S : SeqDom} {D : Set Fine[S]} {V W : Config N (SequenceAverages.N0 S)}
  {A : Form1 N (SequenceAverages.N0 S)}

/-- Invariance of [WL] `eq:shell-norm` for one-forms under a unitary gauge transformation. -/
theorem shellNorm1_gauge (V : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) (j : ℕ) (X : Set Fine[S])
    {u : Fine[S] → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    shellNorm1 S (V.gauge u) β (AdF1 u A) j X = shellNorm1 S V β A j X := by
  have hg : gradU (aC S) (V.gauge u) (AdF1 u A) = fun q x ↦ Ad (u x) (gradU (aC S) V A q x) :=
    funext₂ fun q x ↦ gradU_gauge _ u q x
  rw [shellNorm1, shellNorm1, hg, holderNormOn_gauge_of_unitary _ _ _ _ _ fun _ x _ _ ↦ hu x]
  simp only [AdF1, SupportCont.opNorm_Ad_unitary (hu _)]

/-- The covariant gradient of a one-form supported in a Dirichlet domain reads the configuration on
the bonds that start next to the domain (Core `def:current`). -/
theorem gradU_eq_of_eqOn_nearD (a : ℂ) (he : ∀ μ x, x ∈ nearD S D → V μ x = W μ x)
    (hA : ∀ μ, ∀ x ∉ D, A μ x = 0) : gradU a V A = gradU a W A :=
  funext fun q ↦ congrFun (D0_eq_of_eqOn_nearD a he (hA q.2)) q.1

/-- The local shell norm of a one-form supported in a Dirichlet domain reads the configuration on
the bonds of `layerNbhd` ([WL] `eq:shell-norm`, Core `lem:cube-small-field`(iii)). -/
theorem localFormNorm_eq_of_eqOn_layerNbhd
    (he : ∀ μ x, x ∈ layerNbhd S D → x + unit _ μ ∈ layerNbhd S D → V μ x = W μ x)
    (hA : ∀ μ, ∀ x ∉ D, A μ x = 0) (β : ℝ) (v : detB S.toDomSeq) :
    localFormNorm S V β A v = localFormNorm S W β A v := by
  have hg := gradU_eq_of_eqOn_nearD (aC S) (fun μ x hx ↦
    he μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)) hA
  rw [localFormNorm, localFormNorm, shellNorm1, shellNorm1, hg,
    holderNormOn_eq_of_eqOn_layerNbhd he fun q x hx ↦
      D0_eq_zero_of_notMem_nearD (aC S) (hA q.2) q.1 hx]

/-- The local shell norm with the transports of a regular field `e^{iB}` is at most twice the one
with the transports of its truncation to a wide Dirichlet domain, for a one-form supported in the
domain ([WL] `eq:shell-norm`, Core `lem:holder-transports`). -/
theorem localFormNorm_cfgX_le_mul_truncD {B : Form1 N (SequenceAverages.N0 S)} {b β : ℝ}
    (hD : WideDom S D) (hB : RegField S B b) (hb : 32 * (S.L : ℝ) ^ 2 * b ≤ 1)
    (hm : 1 ≤ S.mM) (hR : 9 * S.L ≤ S.R) (hβ : β ≤ 1) (hA : ∀ μ, ∀ x ∉ D, A μ x = 0)
    (v : detB S.toDomSeq) :
    localFormNorm S (cfgX B) β A v ≤ 2 * localFormNorm S (cfgX (truncD S D B)) β A v := by
  have hg := gradU_eq_of_eqOn_nearD (aC S)
    (fun μ x hx ↦ (cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)).symm) hA
  have h := holderNormOn_shellSites_cfgX_le_truncD_add hD hB hb hm hR hβ
    (localFormNorm_nonneg S (cfgX (truncD S D B)) β A v)
    fun q x hx ↦ norm_gradU_le_shellNorm1 S (cfgX (truncD S D B)) β A (S.toDomSeq.sc v) hx q
  rw [two_mul]
  conv_lhs => rw [localFormNorm, shellNorm1, hg]
  exact (add_le_add_right h _).trans_eq (add_assoc _ _ _).symm

end Shell

/-! ### The one-form propagator -/

section Propagator

variable [NeZero N] {G : GaugeGroup N}

/-- The estimate of [WL] `eq:shell-norm` for the one-form propagator of one run and sources on one
block, for a configuration which is unitary near the Dirichlet domain. -/
private def HasFormShellBound (β r C : ℝ) : RunEstimate N := fun S _ hG V D ↦
  IsUnitaryOn V (layerNbhd S D) →
  ∀ w ∈ detB S.toDomSeq, ∀ f : Form1 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    (∀ μ, Function.support (f μ) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w)) →
    (∀ μ z, ‖f μ z‖ ≤ M) → ∀ v (hv : v ∈ detB S.toDomSeq),
    localFormNorm S V β (GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) f) ⟨v, hv⟩ ≤
      C * M * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w))

/-- The estimate of [WL] `eq:shell-norm` for one-forms satisfies the conditions of the transfer in
the proof of Supplement `prop:data-operators`. -/
private theorem isLocalCovariant_hasFormShellBound (β r C : ℝ) :
    IsLocalCovariant (HasFormShellBound (N := N) β r C) where
  of_reblock h hV w hw f M hM hs hf v hv := by
    have h' := h (by rwa [layerNbhd_retainedBaseReblock]) w hw f M hM hs hf v hv
    simp only [toDomSeq_retainedBaseReblock, dF_retainedBaseReblock, GsD_retainedBaseReblock] at h'
    exact h'
  congr_lieC {S G G' hG hG' V D} e h := by
    unfold HasFormShellBound at h ⊢
    rwa [GsD_congr S hG hG' e] at h
  gauge {S G hG V D u} hu hy hb h hV w hw f M hM hs hf v hv := by
    have hv' (x) := G.carrier.inv_mem (hu x)
    have huU (x) := G.unitary _ (hu x)
    rw [← AdF1_inv u f, GsD_gauge_loc_of_mem_carrier S hG V u hb hy hu 1 D (aC_ne S),
      localFormNorm, shellNorm1_gauge V β _ _ _ huU]
    exact h ((isUnitaryOn_gauge_iff huU).1 hV) w hw _ M hM
      (fun μ ↦ (support_AdF0_subset _ (f μ)).trans (hs μ)) (fun μ ↦ norm_AdF0_le hv' (hf μ)) v hv
  of_agree {S G hG V W D} he hq' hq h hV w hw f M hM hs hf v hv := by
    rw [GsD_local hG (fun μ x hx ↦ he μ x (nearD_subset_layerNbhd hx)
        (add_unit_mem_layerNbhd hx μ)) hq' hq 1 (aC_ne S),
      localFormNorm_eq_of_eqOn_layerNbhd he fun μ x hx ↦ GsD_out hG S W 1 D (aC_ne S) f μ hx]
    exact h (isUnitaryOn_iff.2 fun μ x hx hx' ↦ he μ x hx hx' ▸ isUnitaryOn_iff.1 hV μ x hx hx')
      w hw f M hM hs hf v hv

/-- [WL] `eq:shell-norm` for the one-form propagator at the truncation of a regular field, from Core
`thm:propagators`(iv), (v) in the case (viii) of one-forms. The truncated field must be unitary.
The thresholds and the rate are independent of the Hölder exponent. -/
private theorem exists_localFormNorm_GsD_le_truncD [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a r : ℝ, 0 < a ∧ 0 < r ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → 21 * L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' Ω) →
      ∀ (B : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a → (∀ μ x, B μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B α →
      (cfgX (truncD S (S.ef ⁻¹' Ω) B)).IsGaugeField →
      ∀ w ∈ detB S.toDomSeq, ∀ f : Form1 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
        (∀ μ, Function.support (f μ) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w)) →
        (∀ μ z, ‖f μ z‖ ≤ M) → ∀ v (hv : v ∈ detB S.toDomSeq),
        localFormNorm S (cfgX (truncD S (S.ef ⁻¹' Ω) B)) β
            (GsD S hG (fun _ ↦ True) logM (cfgX (truncD S (S.ef ⁻¹' Ω) B)) 1 (S.ef ⁻¹' Ω) (aC_ne S)
              f) ⟨v, hv⟩ ≤
          C * M * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w)) := by
  obtain ⟨m₀, hm₀, a, r, B₀, ha, hr, hB₀, H⟩ := retained_vector_physical_of_gauge_trivial
    (SeqDom.torus L hodd hL) G G.isClosed_mats hG G.isConnected_carrier
  refine ⟨m₀, hm₀, a, r, ha, hr, fun β hβ ↦ ?_⟩
  obtain ⟨B₁, hB₁, H⟩ := H β hβ.1.le hβ.2
  obtain ⟨_, _, -, -, H⟩ := H 1 one_pos le_rfl
  obtain ⟨C, hC, hshell⟩ := exists_shell_bound_of_cutoff (N := N) L hr.le hr.le hB₀
    (by positivity : 0 ≤ B₁ * (1 + 4)) (β := β) ⟨hβ.1.le, hβ.2.le⟩
  refine ⟨C, hC, fun S hSL hm hR Ω hW B α hα haα hB hreg hU w hw f M hM hs hf v hv ↦ ?_⟩
  rw [← Config.gauge_one RelativeAverage.oneC] at hreg
  have h := H S hSL hm hR Ω hW 1 (fun _ ↦ G.carrier.one_mem) B α hα haα (fun μ x _ ↦ hB μ x) hreg
  dsimp only at h
  rw [Config.gauge_one, ← cfgX_eq_moveC_oneC] at h
  let p : Bp S := ⟨w, hw⟩
  have hsupp (μ) (z : Fine[S]) (hz : aB S p ≤ (Blocks.dinf z w : ℝ)) : f μ z = 0 :=
    Function.support_subset_iff'.1 (hs μ) z fun hz' ↦
      (half_lt_self (aB_pos S p)).not_ge (hz.trans (dinf_le_half_aB_of_mem (y := p) hz'))
  have key := hshell S hSL (by rwa [hSL]) _ hU ⟨v, hv⟩ p M hM
    (fun q : Fin 4 × (Fin 4 × Fin 4) × Fine[S] ↦ q.2.2) (fun q ↦ q.2.1)
    (fun q ↦ GsD S hG (fun _ ↦ True) logM (cfgX (truncD S (S.ef ⁻¹' Ω) B)) 1 (S.ef ⁻¹' Ω) (aC_ne S)
      f q.1 q.2.2)
    (gradU (aC S) (cfgX (truncD S (S.ef ⁻¹' Ω) B))
      (GsD S hG (fun _ ↦ True) logM (cfgX (truncD S (S.ef ⁻¹' Ω) B)) 1 (S.ef ⁻¹' Ω) (aC_ne S) f))
    (fun y q hx ↦ (h.pointwise y p q.2.2 hx true q.1 0 f M hM hf
      fun μ ↦ Function.support_subset_iff'.1 (hs μ)).1)
    fun y i ζ hζ ↦ by
      have h' := (h.outputHolder y p β hβ.1.le le_rfl ζ 1 4 zero_le_one (by norm_num) hζ true i.2
        i.1 f M hM hsupp hf).1
      simp only [vectorSignedDiff_apply] at h'
      exact h'.trans_eq (by ring)
  rwa [min_self] at key

/-- **The shell norm of the one-form propagator of one run**, [WL] `eq:shell-norm` with Core
`thm:propagators`(iv), (v) in the case (viii) of one-forms, for every field which is small near a
wide Dirichlet domain (Supplement `def:two-local-sequences`(iii)), as used in `prop:form-galerkin`.
The source lies on one block. The thresholds and the rate do not depend on the Hölder exponent. No
connectedness of the group is required. -/
theorem exists_localFormNorm_GsD_le [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α r : ℝ), 0 < α ∧ 0 < r ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → ∀ Ω V, IsSmallNear S G V Ω α →
      ∀ w : detB S.toDomSeq, ∀ f : Fine[S] → Fin 4 → Mat,
        Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → ∀ v : detB S.toDomSeq,
        localFormNorm S V β (GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' Ω) (aC_ne S)
            (Function.swap f)) v ≤
          C * ‖f‖ * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w)) := by
  have h₀ := G.lieInput_identityComponent_iff.mpr hG
  obtain ⟨m, hm, a, r, ha, hr, H⟩ := exists_localFormNorm_GsD_le_truncD h₀ L hodd (by omega)
  have hL₀ : (0 : ℝ) < L := by positivity
  let b := min a (1 / (32 * (L : ℝ) ^ 2))
  have hb : 0 < b := by unfold b; positivity
  have hbL : 32 * (L : ℝ) ^ 2 * b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨m₀, α, hα, transfer⟩ := exists_forall_isLocalCovariant_of_isSmallNear hG L hL m hb
  refine ⟨m₀, α, r, hα, hr, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := H β hβ
  refine ⟨2 * C, by positivity, fun S hSL hmS Ω V hV w f hf v ↦
    transfer _ (isLocalCovariant_hasFormShellBound β r (2 * C)) ?_ S hSL hmS Ω V hV
      hV.isUnitaryOn_layerNbhd w w.2 (Function.swap f) ‖f‖ (norm_nonneg _)
      (fun μ x hx ↦ hf fun h ↦ hx (congrFun h μ))
      (fun μ z ↦ (norm_le_pi_norm (f z) μ).trans (norm_le_pi_norm f z)) v v.2⟩
  intro _ S hSL hmS hR Ω hW B hB hreg hU w hw f M hM hs hf v hv
  obtain ⟨hq', hq⟩ := averages_cfgX_truncD (hm.trans hmS) (by omega) hW B
  rw [GsD_local h₀ (ΩD := S.ef ⁻¹' Ω)
    (fun μ x hx ↦ (cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)).symm) hq' hq 1 (aC_ne S)]
  refine (localFormNorm_cfgX_le_mul_truncD hW hreg (by rwa [hSL]) (by omega) (by omega) hβ.2.le
    (fun μ x hx ↦ GsD_out h₀ S _ 1 _ (aC_ne S) f μ hx) ⟨v, hv⟩).trans ?_
  have h := hc S hSL hmS hR Ω hW B b hb.le (min_le_left _ _) hB (hreg.regCovFieldOn_oneC _)
    (isGaugeField_cfgX_truncD hU) w hw f M hM hs hf v hv
  exact (mul_le_mul_of_nonneg_left h two_pos.le).trans_eq (by ring)

end Propagator

end CoreLean.WilsonLoop
