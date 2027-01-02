module

public import CoreLean.WilsonLoop.Core.OneRunTransfer
public import CoreLean.WilsonLoop.Core.ReblockBlockInverse
import CoreLean.GridRDtrans
import CoreLean.PropagatorsCorGaugeTrivialPointwise
import CoreLean.WilsonLoop.Core.BlockInverseForm
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.FinerNumbers
import CoreLean.WilsonLoop.Core.StabilizerCovariance

/-!
# Scalar propagator and data bounds for one run

## Main statements

* `HasScalarRunBounds` collects the two invertibilities and the physical estimates for
  the value, gradient, divergence source and inverse on the data.
* `exists_hasScalarRunBounds` chooses the thresholds, rate and constant before the sequence
  and the field, for a compact gauge group.

## Implementation notes

The bounds are local and covariant (`IsLocalCovariant`), so that
`exists_forall_isLocalCovariant_of_isSmallNear` reduces them to a regular exponential field and
the identity component of the group. On point data the input block measure cancels the
corresponding factor in the kernel.

## References

Supplement `prop:data-operators`, “The bounds of one run”, Core `thm:propagators`(iv), (vii)
and `lem:cube-small-field`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators CompressedInverse
  PairConcrete SmallFieldBlocks SFBox SFBounds WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

variable (S : SeqDom)

/-- The scalar and data estimates of one run in Supplement `prop:data-operators` at penalty
one. The last estimate acts on a single datum, including its block measure. -/
structure HasScalarRunBounds (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (D : Set Fine[S]) (r C : ℝ) : Prop where
  /-- The scalar Dirichlet operator is invertible on the compressed space. -/
  unit : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM V 1))
  /-- The operator `Q'G'²Q'^*` is invertible on the compressed data. -/
  dataUnit : IsUnit (CompressedInverse.ckern (piB S hG D)
    (CompressedInverse.Mop (Gp S hG (fun _ ↦ True) logM V 1 D)
      (Qpseq S (fun _ ↦ True) logM V) (QpseqStar S (fun _ ↦ True) logM V)))
  /-- The value on the output block gains two powers of its spacing. -/
  value : ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → (∀ z, ‖f z‖ ≤ M) →
    ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
    ‖Gp S hG (fun _ ↦ True) logM V 1 D f x‖ ≤
      C * sp S.L S.k (S.toDomSeq.sc y) ^ 2 * Real.exp (-(r * S.dF y w)) * M
  /-- The covariant gradient gains one power of the output spacing. -/
  gradient : ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → (∀ z, ‖f z‖ ≤ M) →
    ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ,
    ‖D0 (aC S) V (Gp S hG (fun _ ↦ True) logM V 1 D f) μ x‖ ≤
      C * sp S.L S.k (S.toDomSeq.sc y) * Real.exp (-(r * S.dF y w)) * M
  /-- The same gain holds for a source in divergence form. -/
  divergence : ∀ w ∈ detB S.toDomSeq, ∀ f : Form1 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    (∀ μ, Function.support (f μ) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w)) → (∀ μ z, ‖f μ z‖ ≤ M) →
    ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
    ‖Gp S hG (fun _ ↦ True) logM V 1 D (Ds1 (aC S) V f) x‖ ≤
      C * sp S.L S.k (S.toDomSeq.sc y) * Real.exp (-(r * S.dF y w)) * M
  /-- The inverse on a single datum costs four powers of the output spacing. -/
  data : ∀ y ∈ detB S.toDomSeq, ∀ w ∈ detB S.toDomSeq, ∀ Z : Mat,
    ‖blockSiteInverse hG S D V (Pi.single w Z) y‖ ≤
      C * (sp S.L S.k (S.toDomSeq.sc y))⁻¹ ^ 4 * Real.exp (-(r * S.dF y w)) * ‖Z‖

variable {S} {V W : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]}
  {Ω : Set (Tor (ellT S.L S.mT))} {α r C : ℝ} {hG : G.LieInput}

open Classical in
/-- Point entries of the compressed data inverse on sites, as used in Supplement
`prop:data-operators`, are the corresponding entries on the determining indices. -/
theorem blockSiteInverse_apply_single {y w : Fine[S]} (hy : y ∈ detB S.toDomSeq)
    (hw : w ∈ detB S.toDomSeq) (Z : Mat) :
    blockSiteInverse hG S D V (Pi.single w Z) y =
      blockInvD S hG (fun _ ↦ True) logM V 1 D (Pi.single (toBP S w hw) Z) (toBP S y hy) :=
  blockOnSites_single_apply (S := S) (blockInvD S hG (fun _ ↦ True) logM V 1 D)
    ⟨y, hy⟩ ⟨w, hw⟩ Z

namespace HasScalarRunBounds

/-- Reblocking does not change either operator or the distance in `prop:data-operators`. -/
private theorem of_reblock {m : ℕ} {hm : m ≤ S.mM} {hc : RetainedBaseCells S m}
    (h : HasScalarRunBounds (retainedBaseReblock S m hm hc) hG V D r C) :
    HasScalarRunBounds S hG V D r C := by
  obtain ⟨hi, hj, hv, hg, hd, hb⟩ := h
  rw [piB_retainedBaseReblock] at hj
  simp only [toDomSeq_retainedBaseReblock, dF_retainedBaseReblock,
    blockSiteInverse_retainedBaseReblock] at hv hg hd hb
  exact ⟨hi, hj, hv, hg, hd, hb⟩

/-- Both inverses in `prop:data-operators` use only the complexified Lie algebra. -/
private theorem congr_lieC {G' : GaugeGroup N} {hG' : G'.LieInput} (e : G'.lieC = G.lieC)
    (h : HasScalarRunBounds S hG' V D r C) : HasScalarRunBounds S hG V D r C := by
  obtain ⟨hi, hj, hv, hg, hd, hb⟩ := h
  rw [piF0_congr hG hG' e] at hi
  rw [piB_congr S hG hG' e] at hj
  rw [Gp_congr S hG hG' e] at hj hv hg hd
  rw [blockSiteInverse_congr hG S hG' e] at hb
  exact ⟨hi, hj, hv, hg, hd, hb⟩

/-- Locality in Core `lem:cube-small-field`(iii), including the differences on the boundary. -/
private theorem of_agree (h : HasScalarRunBounds S hG W D r C)
    (he : ∀ μ x, x ∈ nearD S D → V μ x = W μ x)
    (hq : Qpseq S (fun _ ↦ True) logM V = Qpseq S (fun _ ↦ True) logM W) :
    HasScalarRunBounds S hG V D r C := by
  have hgp := Gp_local hG he hq 1
  constructor
  · unfold ckern
    rw [DeltaP_local hG he hq]
    exact h.unit
  · rw [Mop_local hG he hq]
    exact h.dataUnit
  · rw [hgp]
    exact h.value
  · intro w hw f M hM hs hf y hy x hx μ
    rw [hgp]
    rw [D0_eq_of_eqOn_nearD _ he fun z hz ↦ GridMaps.Gp_supp S hG _ _ W 1 D f hz]
    exact h.gradient w hw f M hM hs hf y hy x hx μ
  · intro w hw f M hM hs hf y hy x hx
    have hp : piF0 hG D (Ds1 (aC S) V f) = piF0 hG D (Ds1 (aC S) W f) :=
      Set.indicator_congr (s := D) (f := fun z ↦ piProj hG (Ds1 (aC S) V f z))
        (g := fun z ↦ piProj hG (Ds1 (aC S) W f z))
        fun _ hz ↦ congrArg (piProj hG) (WalkFamilies.Ds1_local_at S he _ f hz)
    have hc := fun g ↦ (Gp_supp S hG W 1 D (fun _ ↦ True) logM g).2
    rw [hgp, ← hc, hp, hc]
    exact h.divergence w hw f M hM hs hf y hy x hx
  · intro y hy w hw Z
    rw [blockSiteInverse_apply_single hy hw, blockInvD_local hG he hq,
      ← blockSiteInverse_apply_single hy hw]
    exact h.data y hy w hw Z

variable {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The point datum in `prop:data-operators` transforms at its own block centre. -/
private theorem norm_blockSiteInverse_gauge (hG : G.LieInput)
    (hu : ∀ x, u x ∈ G.carrier)
    (hc : ∀ f : BPt S → Mat,
      blockInvD S hG (fun _ ↦ True) logM (W.gauge u) 1 D
          (fun b ↦ Ad (SFCov.uB S u b) (f b)) =
        fun b ↦ Ad (SFCov.uB S u b) (blockInvD S hG (fun _ ↦ True) logM W 1 D f b))
    (y w : Bp S) (Z : Mat) :
    ‖blockSiteInverse hG S D (W.gauge u) (Pi.single w.val Z) y.val‖ =
      ‖blockSiteInverse hG S D W (Pi.single w.val (Ad (u w.val)⁻¹ Z)) y.val‖ := by
  classical
  let b := toBP S w.val w.property
  let X := Ad (u w.val)⁻¹ Z
  have hsingle : (fun c ↦ Ad (SFCov.uB S u c) ((Pi.single b X : BPt S → Mat) c)) =
      Pi.single b Z := by
    funext c
    by_cases h : c = b
    · subst c
      rw [Pi.single_eq_same, Pi.single_eq_same, WalkFamilies.uB_toBP u w.property]
      simp only [X, ← Ad_mul, mul_inv_cancel, Ad_one]
    · simp [Pi.single_eq_of_ne h, Ad]
  have he := hc (Pi.single b X)
  rw [hsingle] at he
  rw [blockSiteInverse_apply_single y.property w.property,
    blockSiteInverse_apply_single y.property w.property, he]
  simp only [b, X, WalkFamilies.uB_toBP u y.property, GaugeGroup.opNorm_Ad (hu y.val)]

/-- Transport the scalar bounds of `prop:data-operators` by Core `thm:propagators`(iii). -/
private theorem gauge (h : HasScalarRunBounds S hG W D r C)
    (hu : ∀ x, u x ∈ G.carrier)
    (hy : ∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k W y.1.1 (crd S y.1.1 y.1.2)) :
    HasScalarRunBounds S hG (W.gauge u) D r C := by
  have hu' (x) := GaugeGroup.carrier_le_lieCStabilizer (hu x)
  have hnorm (x) (X : Mat) : ‖Ad (u x) X‖ ≤ 2 * ‖X‖ := by
    rw [GaugeGroup.opNorm_Ad (hu x), two_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hgp (f : Form0 N (SequenceAverages.N0 S)) :
      Gp S hG (fun _ ↦ True) logM (W.gauge u) 1 D (AdF0 u f) =
        AdF0 u (Gp S hG (fun _ ↦ True) logM W 1 D f) :=
    SFCov.Gp_gauge_loc_of_mem_carrier S hG W u hy hu 1 D f
  let v := fun x ↦ (u x)⁻¹
  have hv (x) := G.carrier.inv_mem (hu x)
  constructor
  · exact (isUnit_ckern_DeltaP_gauge_loc_iff_of_mem_lieCStabilizer
      S hG W u hu' hnorm hy 1 D).2 h.unit
  · exact (isUnit_ckern_Mop_gauge_loc_iff_of_mem_lieCStabilizer
      S hG W u hu' hnorm hy 1 D).2 h.dataUnit
  · intro w hw f M hM hs hf y hY x hx
    rw [← AdF0_inv u f, hgp, AdF0, GaugeGroup.opNorm_Ad (hu x)]
    exact h.value w hw _ M hM ((support_AdF0_subset v f).trans hs)
      (norm_AdF0_le hv hf) y hY x hx
  · intro w hw f M hM hs hf y hY x hx μ
    rw [← AdF0_inv u f, hgp, D0_gauge, AdF1, GaugeGroup.opNorm_Ad (hu x)]
    exact h.gradient w hw _ M hM ((support_AdF0_subset v f).trans hs)
      (norm_AdF0_le hv hf) y hY x hx μ
  · intro w hw f M hM hs hf y hY x hx
    rw [← AdF1_inv u f, Ds1_gauge, hgp, AdF0, GaugeGroup.opNorm_Ad (hu x)]
    exact h.divergence w hw (AdF1 v f) M hM
      (fun μ ↦ (support_AdF0_subset v _).trans (hs μ)) (fun μ ↦ norm_AdF0_le hv (hf μ)) y hY x hx
  · intro y hY w hw Z
    have hc := blockInvD_gauge_loc_of_mem_lieCStabilizer S hG W u hu' hnorm hy 1 D
    rw [norm_blockSiteInverse_gauge hG hu hc ⟨y, hY⟩ ⟨w, hw⟩ Z]
    simpa only [GaugeGroup.opNorm_Ad (hv w)] using h.data y hY w hw (Ad (u w)⁻¹ Z)

/-- Remove the input block weight from Core `eq:block-inverse-bound`. -/
private theorem data_bound
    (hk : RetainedProjectionKernelClaims hG W Ω r C) (y w : Bp S) (Z : Mat) :
    ‖blockSiteInverse hG S (S.ef ⁻¹' Ω) W (Pi.single w.val Z) y.val‖ ≤
      C * (sp S.L S.k (S.toDomSeq.sc y.val))⁻¹ ^ 4 *
        Real.exp (-(r * S.dF y.val w.val)) * ‖Z‖ := by
  have hw := zpow_pos (mul_pos (a0_pos S) (aB_pos S w)) (-4 : ℤ)
  have h := hk.1 y w Z
  rw [projectionMiddleKernel_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le] at h
  apply (mul_le_mul_iff_right₀ hw).mp
  refine h.trans_eq ?_
  rw [sp_eq, zpow_neg, zpow_ofNat, ← inv_pow]
  unfold aB dB
  ring

/-- The scalar and data bounds satisfy the conditions of the transfer in the proof of Supplement
`prop:data-operators`. -/
private theorem isLocalCovariant (r C : ℝ) :
    IsLocalCovariant fun S (_ : GaugeGroup N) hG V D ↦ HasScalarRunBounds S hG V D r C where
  of_reblock h := h.of_reblock
  congr_lieC e h := h.congr_lieC e
  gauge hu hy _ h := h.gauge hu hy
  of_agree he hq _ h := h.of_agree (fun μ x hx ↦
    he μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)) hq

end HasScalarRunBounds

/-- Core `thm:small-field` for the truncated perturbation at the trivial field, with
the same rate and constant in the scalar estimates and the data estimate. -/
private theorem exists_bounds_truncD [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a r C : ℝ, 0 < a ∧ 0 < r ∧ 0 < C ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' Ω) →
      ∀ (B : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
      (∀ μ x, B μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B α →
      HasScalarRunBounds S hG (cfgX (truncD S (S.ef ⁻¹' Ω) B)) (S.ef ⁻¹' Ω) r C := by
  obtain ⟨m₁, hm₁, a₁, r₁, C₁, ha₁, hr₁, -, hF⟩ :=
    scalar_propagator_pointwise_of_gauge_trivial R G G.isClosed_mats hG G.isConnected_carrier
  obtain ⟨m₂, -, a₂, r₂, C₂, ha₂, hr₂, -, hK⟩ :=
    retained_projection_kernels_of_gauge_trivial R G G.isClosed_mats hG G.isConnected_carrier
  obtain ⟨m₃, -, a₃, ha₃, hI⟩ := retained_propagator_invertible_of_gauge_trivial
    G G.isClosed_mats hG G.isConnected_carrier R.L R.three_le_L
  let C := max 1 (max C₁ C₂)
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max m₁ (max m₂ m₃), hm₁.trans (le_max_left _ _), min a₁ (min a₂ a₃),
    min r₁ r₂, C, lt_min ha₁ (lt_min ha₂ ha₃), lt_min hr₁ hr₂, hC, ?_⟩
  intro S hL hm hR Ω hw B α hα ha hB hreg
  obtain ⟨hmF, hmK, hmI⟩ := (max_le_iff.mp hm).imp_right max_le_iff.mp
  obtain ⟨haF, haK, haI⟩ := (le_min_iff.mp ha).imp_right le_min_iff.mp
  have hu (x : Fine[S]) : (1 : Fine[S] → Matˣ) x ∈ G.carrier := G.carrier.one_mem
  have hb := fun μ x (_ : x ∈ nearD S (S.ef ⁻¹' Ω)) ↦ hB μ x
  rw [← Config.gauge_one RelativeAverage.oneC] at hreg
  have hi := hI S hL hmI hR Ω hw 1 hu B α hα haI hb hreg
  have hf := hF S hL hmF hR Ω hw 1 hu B α hα haF hb hreg
  have hk := hK S hL hmK hR Ω hw 1 hu B α hα haK hb hreg
  rw [Config.gauge_one, ← cfgX_eq_moveC_oneC] at hi hf hk
  have hscale (y w : Bp S) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) :
      C₁ * Real.exp (-(r₁ * dB S y w)) * (s * M) ≤
        C * s * Real.exp (-(min r₁ r₂ * S.dF y.val w.val)) * M := by
    have hc : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    rw [mul_right_comm C, mul_assoc (C * _)]
    exact mul_le_mul_of_nonneg_right (weight_mul_le y w (min_le_left _ _) hc hC.le)
      (mul_nonneg hs hM)
  refine ⟨hi.1, hi.2.1, ?_, ?_, ?_, ?_⟩
  · intro w hw f M hM hs hfm y hy x hx
    have h := (hf ⟨y, hy⟩ ⟨w, hw⟩ x hx M hM).1 f hfm (Function.support_subset_iff'.1 hs)
    rw [sp_eq]
    exact h.1.trans (hscale ⟨y, hy⟩ ⟨w, hw⟩ (sq_nonneg _) hM)
  · intro w hw f M hM hs hfm y hy x hx μ
    have h := (hf ⟨y, hy⟩ ⟨w, hw⟩ x hx M hM).1 f hfm (Function.support_subset_iff'.1 hs)
    have hg := h.2.1 true μ
    rw [physicalScalarDifference_apply, ite_eq_left rfl] at hg
    rw [sp_eq]
    exact hg.trans (hscale ⟨y, hy⟩ ⟨w, hw⟩ (mul_pos (a0_pos S) (aB_pos _ _)).le hM)
  · intro w hw f M hM hs hfm y hy x hx
    have hd := (hf ⟨y, hy⟩ ⟨w, hw⟩ x hx M hM).2 false f hfm
      (fun μ ↦ Function.support_subset_iff'.1 (hs μ))
    rw [physicalScalarDivergence_backward] at hd
    rw [sp_eq]
    exact hd.trans (hscale ⟨y, hy⟩ ⟨w, hw⟩ (mul_pos (a0_pos S) (aB_pos _ _)).le hM)
  · intro y hy w hw Z
    have hc : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact HasScalarRunBounds.data_bound
      (hk.weaken (min_le_right _ _) hc hC.le) ⟨y, hy⟩ ⟨w, hw⟩ Z

/-- Uniform scalar and data bounds near a wide domain, as used in the proof of
Supplement `prop:data-operators`. No connectedness of the group is required. -/
theorem exists_hasScalarRunBounds [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α r C : ℝ), 0 < α ∧ 0 < r ∧ 0 < C ∧ ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM →
      ∀ Ω V, IsSmallNear S G V Ω α → HasScalarRunBounds S hG V (S.ef ⁻¹' Ω) r C := by
  have h₀ := G.lieInput_identityComponent_iff.mpr hG
  obtain ⟨m, hm, a, r, C, ha, hr, hC, hbounds⟩ :=
    exists_bounds_truncD h₀ (SeqDom.torus L hodd (by omega))
  obtain ⟨m₀, α, hα, transfer⟩ :=
    exists_forall_isLocalCovariant_of_isSmallNear hG L hL m ha
  refine ⟨m₀, α, r, C, hα, hr, hC,
    transfer _ (HasScalarRunBounds.isLocalCovariant r C) ?_⟩
  intro _ S hSL hmS hR Ω hW B hB hreg
  refine (hbounds S hSL hmS hR Ω hW B a ha.le le_rfl hB (hreg.regCovFieldOn_oneC _)).of_agree
    (fun μ x hx ↦ (cfgX_agree (truncD_of_mem hx)).symm)
    (averages_cfgX_truncD (hm.trans hmS) (by omega) hW B).1

end CoreLean.WilsonLoop
