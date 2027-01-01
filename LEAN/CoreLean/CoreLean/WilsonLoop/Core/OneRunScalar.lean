module

public import CoreLean.WilsonLoop.Core.LocalCubeWide
public import CoreLean.WilsonLoop.Core.ReblockBlockInverse
import CoreLean.CubeRepCharts
import CoreLean.GWC2
import CoreLean.GridRDtrans
import CoreLean.LocalUnitsAverages
import CoreLean.PropagatorsCorGaugeTrivialPointwise
import CoreLean.PropagatorsCorParameterOrder
import CoreLean.SFGaugeOps
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.FinerNumbers
import CoreLean.WilsonLoop.Core.GaugeIdentityComponent
import CoreLean.WilsonLoop.Core.StabilizerCovariance
import CoreLean.WilsonLoop.Core.SupportedTheorems
import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# Scalar propagator and data bounds for one run

## Main statements

* `HasScalarRunBounds` collects the two invertibilities and the physical estimates for
  the value, gradient, divergence source and inverse on the data.
* `exists_hasScalarRunBounds` chooses the thresholds, rate and constant before the sequence
  and the field, for a compact gauge group.

## Implementation notes

Reblock the sequence without changing its domains. In the gauge of the cube apply the
estimates to the identity component, then use covariance and locality. On point data the
input block measure cancels the corresponding factor in the kernel.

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

omit [NeZero N] in
/-- Reblocking preserves the hypotheses of one run in Supplement `prop:data-operators`. -/
theorem IsSmallNear.retainedBaseReblock (h : IsSmallNear S G V Ω α)
    {m : ℕ} (hm : m ≤ S.mM) (hc : RetainedBaseCells S m) :
    IsSmallNear (WalkLocal.retainedBaseReblock S m hm hc) G V Ω α := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  refine ⟨h.wide, j, Q, hs, ?_, hQ⟩
  rw [sc_toDomSeq_retainedBaseReblock]
  exact hj

/-- The local gauge of Core `lem:cube-small-field`(i) gives the covariant bounds against
the identity and, after truncation, the ordinary bounds on the torus. The difference
estimate uses the smallness at scale `j` even on the layer `j + 1`. -/
theorem IsSmallNear.exists_regular_gauge (h : IsSmallNear S G V Ω α) (hG : G.LieInput)
    (hα : 0 ≤ α) (ha : α ≤ 1 / 32) :
    ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Fine[S] → Matˣ),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' Ω) →
        V μ x = (cfgX (truncD S (S.ef ⁻¹' Ω) B)).gauge u μ x) ∧
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B
        (18 * (S.L : ℝ) ^ 2 * α) ∧
      SeqDomBox.RegField S (truncD S (S.ef ⁻¹' Ω) B) (18 * (S.L : ℝ) ^ 2 * α) := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  obtain ⟨B, u, hu, hB, he, hv, hd⟩ :=
    small_field_B G hG hα le_rfl (by rwa [add_zero]) hs
  simp only [add_zero] at hv hd
  let D := S.ef ⁻¹' Ω
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp := Lattices.sp_pos (k := S.k) S.Lpos (j + 1)
  have inside (x : Fine[S]) (hx : x ∈ nearD S D) (μ : Fin 4) :
      x ∈ Q ∧ x + unit _ μ ∈ Q := by
    refine ⟨hQ x hx x (by rw [dist_self]; positivity), hQ x hx _ ?_⟩
    have ht := dist_ef_le_of_dinf_le (S := S) (dinf_add_unit x μ)
    rw [Nat.cast_one, one_mul] at ht
    exact ht.trans ((S.sp_mono (Nat.zero_le _)).trans (by linarith only [hp]))
  have hpow (x : Fine[S]) (i : ℕ) (hi : S.ef x ∈ S.Ω i) :
      (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ j * S.L := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL (((S.toDomSeq.mem_iff x i).mp hi).trans (hj x))
  have val (i μ x) (hx : x ∈ nearD S D) (hi : S.ef x ∈ S.Ω i) :
      (S.L : ℝ) ^ i * ‖B μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * α := by
    obtain ⟨hx₀, hx₁⟩ := inside x hx μ
    calc
      _ ≤ ((S.L : ℝ) ^ j * S.L) * ‖B μ x‖ :=
        mul_le_mul_of_nonneg_right (hpow x i hi) (norm_nonneg _)
      _ = (S.L : ℝ) * ((S.L : ℝ) ^ j * ‖B μ x‖) := by ring
      _ ≤ (S.L : ℝ) * (9 * α) := mul_le_mul_of_nonneg_left (hv μ x hx₀ hx₁) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hL]) hα
  have diff (i μ ν x) (hx : x ∈ nearD S D) (hx' : x + unit _ μ ∈ nearD S D)
      (hi : S.ef x ∈ S.Ω i) :
      ((S.L : ℝ) ^ i) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 18 * (S.L : ℝ) ^ 2 * α := by
    obtain ⟨hx₀, hx₁⟩ := inside x hx ν
    obtain ⟨hx₂, hx₃⟩ := inside _ hx' ν
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (hpow x i hi) 2) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_right_comm, mul_right_comm 18]
    exact mul_le_mul_of_nonneg_right (hd μ ν x hx₀ hx₁ hx₂ hx₃) (by positivity)
  refine ⟨B, u, hu, hB, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro μ x hx
    obtain ⟨hx₀, hx₁⟩ := inside x hx μ
    rw [he μ x hx₀ hx₁]
    simp only [Config.gauge, cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)]
  · exact fun i μ x hx hi _ ↦ val i μ x hx hi
  · intro i μ ν x hx hx' hi _ _ _
    rw [RelativeAverage.oneC, Ad_one]
    exact diff i μ ν x hx hx' hi
  · apply regField_truncD (fun x hx ↦ (h.wide.hwide x hx).1) _ (by positivity)
    constructor
    · intro i x μ hx hi _
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact val i μ x hx hi
    · intro i x ν μ hx hx' hi _
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
        Nat.mul_comm 2 i, pow_mul]
      exact diff i μ ν x hx hx' hi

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
private theorem of_component (hG : G.LieInput) {h₀ : G.identityComponent.LieInput}
    (h : HasScalarRunBounds S h₀ V D r C) : HasScalarRunBounds S hG V D r C := by
  obtain ⟨hi, hj, hv, hg, hd, hb⟩ := h
  rw [piF0_congr hG h₀ G.lieC_identityComponent] at hi
  rw [piB_identityComponent S hG] at hj
  rw [Gp_identityComponent S hG h₀] at hj hv hg hd
  rw [blockSiteInverse_identityComponent hG] at hb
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
    refine le_trans (le_of_eq (congrArg norm ?_)) (h.gradient w hw f M hM hs hf y hy x hx μ)
    by_cases hz : x + CoreLean.unit _ μ ∈ D
    · have hn : x ∈ nearD S D :=
        ⟨_, hz, by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ⟩
      simp only [D0, Dfw, he μ x hn]
    · simp [D0, Dfw, GridMaps.Gp_supp S hG _ _ W 1 D f hz, Ad]
  · intro w hw f M hM hs hf y hy x hx
    have hp : piF0 hG D (Ds1 (aC S) V f) = piF0 hG D (Ds1 (aC S) W f) :=
      Set.indicator_congr (s := D) (f := fun z ↦ piProj hG (Ds1 (aC S) V f z))
        (g := fun z ↦ piProj hG (Ds1 (aC S) W f z))
        fun _ hz ↦ congrArg (piProj hG) (WalkFamilies.Ds1_local_at S he _ f hz)
    have hc := fun g ↦ (Gp_supp S hG W 1 D (fun _ ↦ True) logM g).2
    rw [hgp, ← hc, hp, hc]
    exact h.divergence w hw f M hM hs hf y hy x hx
  · unfold blockSiteInverse
    rw [blockInvD_local hG he hq]
    exact h.data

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
  change ‖extB S (blockInvD S hG (fun _ ↦ True) logM (W.gauge u) 1 D
    (RpL S (Pi.single w.val Z))) y.val‖ =
    ‖extB S (blockInvD S hG (fun _ ↦ True) logM W 1 D (RpL S (Pi.single w.val X))) y.val‖
  rw [restrict_single_det S _ w.property, restrict_single_det S _ w.property, he]
  simp only [b, extB, dite_eq_left y.property, WalkFamilies.uB_toBP u y.property,
    GaugeGroup.opNorm_Ad (hu y.val)]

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
  have src (f : Fine[S] → Mat) {E : Set Fine[S]} (hs : Function.support f ⊆ E) :
      Function.support (AdF0 v f) ⊆ E := by
    refine Function.support_subset_iff'.2 fun z hz ↦ ?_
    simp [AdF0, Function.support_subset_iff'.1 hs z hz, Ad]
  have bound (f : Fine[S] → Mat) {M : ℝ} (hf : ∀ z, ‖f z‖ ≤ M) (z) :
      ‖AdF0 v f z‖ ≤ M := (GaugeGroup.opNorm_Ad (hv z) (f z)).le.trans (hf z)
  constructor
  · exact (isUnit_ckern_DeltaP_gauge_loc_iff_of_mem_lieCStabilizer
      S hG W u hu' hnorm hy 1 D).2 h.unit
  · exact (isUnit_ckern_Mop_gauge_loc_iff_of_mem_lieCStabilizer
      S hG W u hu' hnorm hy 1 D).2 h.dataUnit
  · intro w hw f M hM hs hf y hY x hx
    rw [← AdF0_inv u f, hgp, AdF0, GaugeGroup.opNorm_Ad (hu x)]
    exact h.value w hw _ M hM (src f hs) (bound f hf) y hY x hx
  · intro w hw f M hM hs hf y hY x hx μ
    rw [← AdF0_inv u f, hgp, D0_gauge, AdF1, GaugeGroup.opNorm_Ad (hu x)]
    exact h.gradient w hw _ M hM (src f hs) (bound f hf) y hY x hx μ
  · intro w hw f M hM hs hf y hY x hx
    rw [← AdF1_inv u f, Ds1_gauge, hgp, AdF0, GaugeGroup.opNorm_Ad (hu x)]
    exact h.divergence w hw (AdF1 v f) M hM (fun μ ↦ src _ (hs μ))
      (fun μ ↦ bound _ (hf μ)) y hY x hx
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
  let R := SeqDom.torus L hodd (by omega)
  obtain ⟨m, hm, a, r, C, ha, hr, hC, hbounds⟩ := exists_bounds_truncD h₀ R
  obtain ⟨c, hc, hgood⟩ := QGood_torus ((L - 1) / 2) (by omega) G G.isClosed_mats (NeZero.pos N)
  have hLpos : (0 : ℝ) < L := by positivity
  let α := min (1 / 32) (min a (c / L) / (18 * (L : ℝ) ^ 2))
  have hα : 0 < α := by unfold α; positivity
  have ha' : 18 * (L : ℝ) ^ 2 * α ≤ min a (c / L) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨m + 2, α, r, C, hα, hr, hC, ?_⟩
  intro S hSL hM Ω V hV
  -- Refining the grid supplies the separation required by the small-field theorem.
  have hmS : m ≤ S.mM := by omega
  let cells := retained_base_cells hmS
  let T := retainedBaseReblock S m hmS cells
  have hTL : T.L = L := hSL
  have hTR : 21 * L ≤ T.R := by
    change 21 * L ≤ S.R * S.L ^ (S.mM - m)
    rw [hSL]
    calc
      21 * L ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (S.mM - m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ S.one_le_R
  have hs : IsSmallNear T G V Ω α := hV.retainedBaseReblock hmS cells
  have hw := hs.wide
  let D := T.ef ⁻¹' Ω
  obtain ⟨B, u, hu, hB, he, hreg, htr⟩ :=
    hs.exists_regular_gauge hG hα.le (min_le_left _ _)
  let W := cfgX (truncD T D B)
  have hb (μ x) : B μ x ∈ G.identityComponent.lieC := by
    rw [G.lieC_identityComponent]
    exact hB μ x
  have hsmall : 18 * (T.L : ℝ) ^ 2 * α ≤ min a (c / T.L) := by rwa [hTL]
  have hpos : 0 ≤ 18 * (T.L : ℝ) ^ 2 * α := by positivity
  have hW₀ : HasScalarRunBounds T h₀ W D r C :=
    hbounds T hTL le_rfl hTR Ω hw B _ hpos (le_min_iff.mp hsmall).1 hb hreg
  -- The gauge need only take values in the full group.
  have hW := HasScalarRunBounds.of_component hG hW₀
  have hn := RetainedSmallField.level_size_all T (hm.trans T.mM_le)
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₂ : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hY := hgood T (by rw [hS, hTL]) hRM hn htr hpos
    ((le_div_iff₀ (SeqDomBox.L_pos' T)).mp (le_min_iff.mp hsmall).2)
  have hq := Qpseq_local' (S := T) (U := V) (U' := W.gauge u) hRM hn
    (fun x hx ↦ (hw.hwide x hx).1) hw (fun μ x hx _ ↦ he μ x (mem_nearD_of_mem hx))
  exact HasScalarRunBounds.of_reblock (hm := hmS) (hc := cells)
    ((hW.gauge hu hY).of_agree he hq)

end CoreLean.WilsonLoop
