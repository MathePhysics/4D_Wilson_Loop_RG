module

public import CoreLean.WilsonLoop.Core.FormSourceMap
public import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.GridVecGreen
import CoreLean.PropagatorsCorGaugeTrivialVector
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.FinerNumbers
import CoreLean.WilsonLoop.Core.OneRunTransfer
import CoreLean.WilsonLoop.Core.ReblockInvariance
import CoreLean.WilsonLoop.Core.StabilizerCovariance

/-!
# One-form propagator bounds for one run

## Main definitions

* `HasFormRunBounds` collects the invertibility of `Δ_{𝖺,D}` at penalty one and the pointwise
  estimates of its inverse `G_D`, for bounded sources and for sources `∇_V^* t`.

## Main statements

* `exists_hasFormRunBounds` chooses the thresholds, rate and constant before the sequence
  and the field, for a compact gauge group.

## Implementation notes

The bounds are local and covariant (`IsLocalCovariant`), so that
`exists_forall_isLocalCovariant_of_isSmallNear` reduces them to a regular exponential field and
the identity component of the group, where they are the physical vector bounds of the Core. The
`ν`-component of `gradUT t` is the backward covariant divergence of `μ ↦ t μ ν`, the source in
divergence form of those bounds.

## References

Core `thm:propagators`(i), (iii), (viii) and `lem:cube-small-field`, Supplement
`prop:data-operators`, “The bounds of one run”, and `prop:form-galerkin`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators CompressedInverse
  PairConcrete SmallFieldBlocks SFBox SFBounds WalkLocal Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

variable (S : SeqDom)

/-- One-form estimates of one run at penalty one, for the propagator of a Dirichlet domain and a
source on one block: the invertibility of Core `thm:propagators`(i) and, of the bounds (viii), the
value and the source in divergence form. -/
structure HasFormRunBounds (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (D : Set Fine[S]) (r C : ℝ) : Prop where
  /-- The gauge-fixed Dirichlet operator is invertible on the compressed space. -/
  unit : IsUnit (CompressedInverse.ckern (piF1 hG D)
    (DeltaAD S hG (fun _ ↦ True) logM V 1 D (aC_ne S)))
  /-- The value on the output block gains two powers of its spacing. -/
  value : ∀ w ∈ detB S.toDomSeq, ∀ f : Form1 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    (∀ μ, Function.support (f μ) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w)) → (∀ μ z, ‖f μ z‖ ≤ M) →
    ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ,
    ‖GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) f μ x‖ ≤
      C * sp S.L S.k (S.toDomSeq.sc y) ^ 2 * Real.exp (-(r * S.dF y w)) * M
  /-- A source in divergence form, the transpose of the full covariant gradient, gains one power
  of the output spacing. -/
  divergence : ∀ w ∈ detB S.toDomSeq, ∀ t : Form2 N (SequenceAverages.N0 S), ∀ M : ℝ, 0 ≤ M →
    (∀ μ ν, Function.support (t μ ν) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w)) →
    (∀ μ ν z, ‖t μ ν z‖ ≤ M) →
    ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ,
    ‖GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) (gradUT (aC S) V t) μ x‖ ≤
      C * sp S.L S.k (S.toDomSeq.sc y) * Real.exp (-(r * S.dF y w)) * M

variable {S} {V W : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]} {r C : ℝ}
  {hG : G.LieInput}

namespace HasFormRunBounds

/-- Reblocking changes neither the operator of Core `thm:propagators`(viii) nor the distance. -/
private theorem of_reblock {m : ℕ} {hm : m ≤ S.mM} {hc : RetainedBaseCells S m}
    (h : HasFormRunBounds (retainedBaseReblock S m hm hc) hG V D r C) :
    HasFormRunBounds S hG V D r C := by
  obtain ⟨hi, hv, hd⟩ := h
  rw [DeltaAD_retainedBaseReblock] at hi
  simp only [toDomSeq_retainedBaseReblock, dF_retainedBaseReblock, GsD_retainedBaseReblock]
    at hv hd
  exact ⟨hi, hv, hd⟩

/-- The inverse in Core `thm:propagators`(viii) uses only the complexified Lie algebra. -/
private theorem congr_lieC {G' : GaugeGroup N} {hG' : G'.LieInput} (e : G'.lieC = G.lieC)
    (h : HasFormRunBounds S hG' V D r C) : HasFormRunBounds S hG V D r C := by
  obtain ⟨hi, hv, hd⟩ := h
  rw [piF1_congr hG hG' e, DeltaAD_congr S hG hG' e] at hi
  rw [GsD_congr S hG hG' e] at hv hd
  exact ⟨hi, hv, hd⟩

/-- Locality in Core `lem:cube-small-field`(iii), including the differences on the boundary. -/
private theorem of_agree (h : HasFormRunBounds S hG W D r C)
    (he : ∀ μ x, x ∈ nearD S D → V μ x = W μ x)
    (hq' : Qpseq S (fun _ ↦ True) logM V = Qpseq S (fun _ ↦ True) logM W)
    (hq : Qseq S (fun _ ↦ True) logM V = Qseq S (fun _ ↦ True) logM W) :
    HasFormRunBounds S hG V D r C := by
  have hgs := GsD_local hG he hq' hq 1 (aC_ne S)
  refine ⟨?_, ?_, ?_⟩
  · unfold ckern
    rw [DeltaAD_local hG he hq' hq]
    exact h.unit
  · rw [hgs]
    exact h.value
  · intro w hw t M hM hs ht y hy x hx μ
    have hp : piF1 hG D (gradUT (aC S) V t) = piF1 hG D (gradUT (aC S) W t) := by
      funext ν z
      rw [GridMaps.piF1_apply, GridMaps.piF1_apply]
      split_ifs with hz
      · exact congrArg (piProj hG) (WalkFamilies.Ds1_local_at S he _ (fun μ ↦ t μ ν) hz.1)
      · rfl
    have hc (g : Form1 N (SequenceAverages.N0 S)) :
        GsD S hG (fun _ ↦ True) logM W 1 D (aC_ne S) (piF1 hG D g) =
          GsD S hG (fun _ ↦ True) logM W 1 D (aC_ne S) g :=
      cinv_P (piF1_idem hG D) g
    rw [hgs, ← hc, hp, hc]
    exact h.divergence w hw t M hM hs ht y hy x hx μ

/-- Transport the one-form bounds by Core `thm:propagators`(iii). -/
private theorem gauge {u : Fine[S] → Matˣ} (h : HasFormRunBounds S hG W D r C)
    (hu : ∀ x, u x ∈ G.carrier)
    (hy : ∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k W y.1.1 (crd S y.1.1 y.1.2))
    (hb : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k W c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    HasFormRunBounds S hG (W.gauge u) D r C := by
  have hgs (f : Form1 N (SequenceAverages.N0 S)) :
      GsD S hG (fun _ ↦ True) logM (W.gauge u) 1 D (aC_ne S) (AdF1 u f) =
        AdF1 u (GsD S hG (fun _ ↦ True) logM W 1 D (aC_ne S) f) :=
    GsD_gauge_loc_of_mem_carrier S hG W u hb hy hu 1 D (aC_ne S) f
  let v := fun x ↦ (u x)⁻¹
  have hv (x) := G.carrier.inv_mem (hu x)
  refine ⟨?_, ?_, ?_⟩
  · refine (isUnit_ckern_DeltaAD_gauge_loc_iff_of_mem_lieCStabilizer S hG W u
      (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)) (fun x X ↦ ?_) hb hy 1 D
      (aC_ne S)).2 h.unit
    rw [GaugeGroup.opNorm_Ad (hu x), two_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · intro w hw f M hM hs hf y hY x hx μ
    rw [← AdF1_inv u f, hgs, AdF1, GaugeGroup.opNorm_Ad (hu x)]
    exact h.value w hw (AdF1 v f) M hM (fun μ ↦ (support_AdF0_subset v _).trans (hs μ))
      (fun μ ↦ norm_AdF0_le hv (hf μ)) y hY x hx μ
  · intro w hw t M hM hs ht y hY x hx μ
    have hinv : AdF2 u (AdF2 v t) = t := funext fun μ ↦ AdF1_inv u (t μ)
    rw [← hinv, gradUT_gauge, hgs, AdF1, GaugeGroup.opNorm_Ad (hu x)]
    exact h.divergence w hw (AdF2 v t) M hM
      (fun μ ν ↦ (support_AdF0_subset v _).trans (hs μ ν)) (fun μ ν ↦ norm_AdF0_le hv (ht μ ν))
      y hY x hx μ

/-- The one-form bounds satisfy the conditions of the transfer in the proof of Supplement
`prop:data-operators`. -/
private theorem isLocalCovariant (r C : ℝ) :
    IsLocalCovariant fun S (_ : GaugeGroup N) hG V D ↦ HasFormRunBounds S hG V D r C where
  of_reblock h := h.of_reblock
  congr_lieC e h := h.congr_lieC e
  gauge hu hy hb h := h.gauge hu hy hb
  of_agree he hq' hq h := h.of_agree (fun μ x hx ↦
    he μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)) hq' hq

end HasFormRunBounds

/-- Core `thm:small-field` for the one-forms and the truncated perturbation at the trivial
field. -/
private theorem exists_formBounds_truncD [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a r C : ℝ, 0 < a ∧ 0 < r ∧ 0 < C ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' Ω) →
      ∀ (B : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
      (∀ μ x, B μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B α →
      HasFormRunBounds S hG (cfgX (truncD S (S.ef ⁻¹' Ω) B)) (S.ef ⁻¹' Ω) r C := by
  obtain ⟨m₁, hm₁, a₁, r, C₁, ha₁, hr, hC₁, hF⟩ :=
    retained_vector_physical_of_gauge_trivial R G G.isClosed_mats hG G.isConnected_carrier
  obtain ⟨_, -, hF⟩ := hF 0 le_rfl one_pos
  obtain ⟨_, _, -, -, hF⟩ := hF 1 one_pos le_rfl
  obtain ⟨m₂, -, a₂, ha₂, hI⟩ := retained_propagator_invertible_of_gauge_trivial
    G G.isClosed_mats hG G.isConnected_carrier R.L R.three_le_L
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), min a₁ a₂, r, C₁ + 1, lt_min ha₁ ha₂, hr,
    by positivity, ?_⟩
  intro S hL hm hR Ω hw B α hα ha hB hreg
  obtain ⟨hmF, hmI⟩ := max_le_iff.mp hm
  obtain ⟨haF, haI⟩ := le_min_iff.mp ha
  have hu (x : Fine[S]) : (1 : Fine[S] → Matˣ) x ∈ G.carrier := G.carrier.one_mem
  have hb := fun μ x (_ : x ∈ nearD S (S.ef ⁻¹' Ω)) ↦ hB μ x
  rw [← Config.gauge_one RelativeAverage.oneC] at hreg
  have hi := hI S hL hmI hR Ω hw 1 hu B α hα haI hb hreg
  have hf := hF S hL hmF hR Ω hw 1 hu B α hα haF hb hreg
  dsimp only at hf
  rw [Config.gauge_one, ← cfgX_eq_moveC_oneC] at hi hf
  have hscale (y w : Bp S) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) :
      C₁ * Real.exp (-(r * dB S y w)) * (s * M) ≤
        (C₁ + 1) * s * Real.exp (-(r * S.dF y.val w.val)) * M := by
    rw [mul_right_comm (C₁ + 1), mul_assoc (_ * _)]
    exact mul_le_mul_of_nonneg_right
      (weight_mul_le y w le_rfl (le_add_of_nonneg_right zero_le_one) (by positivity))
      (mul_nonneg hs hM)
  refine ⟨hi.2.2, ?_, ?_⟩
  · intro w hw f M hM hs hfm y hy x hx μ
    have h := (hf.pointwise ⟨y, hy⟩ ⟨w, hw⟩ x hx false μ 0 f M hM hfm
      fun ν ↦ Function.support_subset_iff'.1 (hs ν)).1
    rw [sp_eq]
    exact h.trans (hscale ⟨y, hy⟩ ⟨w, hw⟩ (sq_nonneg _) hM)
  · intro w hw t M hM hs htm y hy x hx μ
    have h := (hf.sourcePointwise ⟨y, hy⟩ ⟨w, hw⟩ x hx false false μ 0 t M hM htm).1
      fun ν ρ ↦ Function.support_subset_iff'.1 (hs ν ρ)
    rw [show physicalVectorDivergence false (aC S) _ t = gradUT (aC S) _ t from
      funext (physicalVectorDivergence_backward _ _ t)] at h
    rw [sp_eq]
    exact h.trans (hscale ⟨y, hy⟩ ⟨w, hw⟩ (mul_pos (a0_pos S) (aB_pos _ _)).le hM)

/-- Uniform one-form bounds near a wide domain, Core `thm:propagators`(i), (viii) for the fields of
Supplement `def:two-local-sequences`(iii), as used in `prop:form-galerkin`. No connectedness of the
group is required. -/
theorem exists_hasFormRunBounds [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α r C : ℝ), 0 < α ∧ 0 < r ∧ 0 < C ∧ ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM →
      ∀ Ω V, IsSmallNear S G V Ω α → HasFormRunBounds S hG V (S.ef ⁻¹' Ω) r C := by
  have h₀ := G.lieInput_identityComponent_iff.mpr hG
  obtain ⟨m, hm, a, r, C, ha, hr, hC, hbounds⟩ :=
    exists_formBounds_truncD h₀ (SeqDom.torus L hodd (by omega))
  obtain ⟨m₀, α, hα, transfer⟩ :=
    exists_forall_isLocalCovariant_of_isSmallNear hG L hL m ha
  refine ⟨m₀, α, r, C, hα, hr, hC, transfer _ (HasFormRunBounds.isLocalCovariant r C) ?_⟩
  intro _ S hSL hmS hR Ω hW B hB hreg
  obtain ⟨hq', hq⟩ := averages_cfgX_truncD (hm.trans hmS) (by omega) hW B
  exact (hbounds S hSL hmS hR Ω hW B a ha.le le_rfl hB (hreg.regCovFieldOn_oneC _)).of_agree
    (fun μ x hx ↦ (cfgX_agree (truncD_of_mem hx)).symm) hq' hq

end CoreLean.WilsonLoop
