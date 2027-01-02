module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
public import CoreLean.WilsonLoop.Core.FormDefectCurlSources
public import CoreLean.WilsonLoop.Core.FormDefectCurvature
public import CoreLean.WilsonLoop.Core.FormDefectCurvatureSources
public import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.GWB2c
import CoreLean.QLieC
import CoreLean.WilsonLoop.Core.FormDefectAveragingBound
import CoreLean.WilsonLoop.Core.LocalCubeMargin

/-!
# The defect of the one-form operator

## Main definitions and statements

* `shellNorm1` measures a one-form and its covariant gradient on a set of sites.
* `formDefect_eq` splits the defect into the four terms of the operator.
* `hasFormDefectSources_of_parts` combines the four source estimates on a local shift.

## Implementation notes and references

Supplement `prop:form-defect`, `def:two-local-sequences`, [WL] `eq:defect-sources`.
Run B supplies the blocks. Run A supplies the extended distance in the gauge-fixing norm.
The Dirichlet domains are proper, so we use `DeltaAD` and `RsD` (Core `def:operators`(iii), (iv)).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  Blocks Transports WilsonLoop LatticePaths WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SequenceOperators

variable (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
  (A : Form1 N (SequenceAverages.N0 S))

/-- [WL] `eq:shell-norm` for one-forms. The distance in `holderNormOn` is already scaled. -/
def shellNorm1 (j : ℕ) (X : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  supOn (fun p : Fin 4 × (Fin 4 × Fin 4) × Site (SequenceAverages.N0 S) ↦ p.2.2 ∈ X)
    (fun p ↦ (sp S.L S.k j)⁻¹ * ‖A p.1 p.2.2‖ + ‖gradU (aC S) U A p.2.1 p.2.2‖) +
  holderNormOn S.L j U β (gradU (aC S) U A) (fun _ x z ↦ x ∈ X ∧ z ∈ X)

variable (j : ℕ) {X : Set (Site (SequenceAverages.N0 S))}
  {x z : Site (SequenceAverages.N0 S)}

/-- The value term of [WL] `eq:shell-norm` for one-forms. -/
theorem norm_le_mul_shellNorm1 (hx : x ∈ X) (μ : Fin 4) :
    ‖A μ x‖ ≤ sp S.L S.k j * shellNorm1 S U β A j X := by
  rw [← inv_mul_le_iff₀ (SeqDom.sp_pos S.Lpos j), shellNorm1]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  refine le_trans ?_ (le_supOn (a := (μ, (μ, μ), x)) hx)
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The gradient term of [WL] `eq:shell-norm` for one-forms. -/
theorem norm_gradU_le_shellNorm1 (hx : x ∈ X) (q : Fin 4 × Fin 4) :
    ‖gradU (aC S) U A q x‖ ≤ shellNorm1 S U β A j X := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos j
  rw [shellNorm1]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  refine le_trans ?_ (le_supOn (a := (q.1, q, x)) hx)
  exact le_add_of_nonneg_left (by positivity)

/-- The Hölder term of [WL] `eq:shell-norm` along a shortest comparison path. -/
theorem norm_sub_le_shellNorm1 (hx : x ∈ X) (hz : z ∈ X) (q : Fin 4 × Fin 4)
    (hne : x ≠ z) (hd : d1 x z ≤ S.L ^ j) {γ : List (Bond (SequenceAverages.N0 S))}
    (hg : IsShortest x z γ) :
    ‖Ad (U.hol γ) (gradU (aC S) U A q z) - gradU (aC S) U A q x‖ ≤
      shellNorm1 S U β A j X * ((d1 x z : ℝ) * eta S.L S.k / sp S.L S.k j) ^ β := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos j
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hpos : 0 < (d1 x z : ℝ) := by exact_mod_cast d1_pos hne
  rw [sp, mul_div_mul_right _ _ (eta_pos S.Lpos).ne', mul_comm, ← inv_mul_le_iff₀
    (by positivity), ← Real.rpow_neg (by positivity), shellNorm1]
  refine le_add_of_nonneg_of_le (supOn_nonneg fun _ ↦ by positivity) ?_
  exact (holderNormOn_le_iff holderNormOn_nonneg).mp le_rfl q x z γ ⟨hx, hz⟩ hne hd hg

local notation "BlocksB" => (detB S.toDomSeq)

/-- The local majorant in Supplement `prop:form-defect`, before multiplication by ϖ. -/
def localFormNorm (y : BlocksB) : ℝ :=
  shellNorm1 S U β A (S.toDomSeq.sc y) (shellSites S y)

theorem localFormNorm_nonneg (y : BlocksB) : 0 ≤ localFormNorm S U β A y := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  exact add_nonneg (supOn_nonneg fun _ ↦ by positivity) holderNormOn_nonneg

/-- The local shell norm of a form, [WL] `eq:shell-norm`, is a majorant on the sites read by
the block. -/
theorem isShellMajorant_localFormNorm (y : BlocksB) :
    IsShellMajorant S U β A y (localFormNorm S U β A y) where
  value μ _ hz := norm_le_mul_shellNorm1 S U β A _ hz μ
  gradient q _ hz := norm_gradU_le_shellNorm1 S U β A _ hz q
  holder q _ hx _ hz hne hd _ hγ := norm_sub_le_shellNorm1 S U β A _ hx hz q hne hd hγ

/-- The gauge-fixing majorant of Supplement `prop:form-defect`. Use the extended
distance of A on the determining blocks of B, as in [WL] `lem:shell-reduction`. -/
def gaugeFormNorm {T : SeqDom} (s : T.IsLocalShift) (V : Config N (SequenceAverages.N0 s.fine))
    (β : ℝ) (F : Form1 N (SequenceAverages.N0 s.fine)) (δ₀ : ℝ)
    (y : detB s.fine.toDomSeq) : ℝ :=
  weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) (localFormNorm s.fine V β F) y

/-- Decreasing the rate increases the majorant in [WL] `eq:weighted-shell-norm`. -/
theorem gaugeFormNorm_anti {T : SeqDom} (s : T.IsLocalShift)
    (V : Config N (SequenceAverages.N0 s.fine))
    (β : ℝ) (F : Form1 N (SequenceAverages.N0 s.fine)) {δ δ' : ℝ} (h : δ' ≤ δ)
    (y : detB s.fine.toDomSeq) : gaugeFormNorm s V β F δ y ≤ gaugeFormNorm s V β F δ' y := by
  unfold gaugeFormNorm weightedShellNorm
  refine ciSup_mono (Set.finite_range _).bddAbove fun v ↦ ?_
  have hd := s.isShellDist_form.nonneg y v
  have hu := localFormNorm_nonneg s.fine V β F v
  have hℓ (w) : 0 < s.formSpacing w := SeqDom.sp_pos T.Lpos _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by norm_num)) hd))) (div_nonneg (hℓ y).le (hℓ v).le)) hu

/-- The gradient and value terms in Supplement `prop:form-defect`. -/
def actionPair (F : Form1 N (SequenceAverages.N0 S)) (t : Form2 N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  (∑ μ, ∑ ν, pair0 (aC S) (gradU (aC S) U F (μ, ν)) (t μ ν)) + pairForm1 (aC S) F v

/-- Pointwise version of the sum under the supremum in [WL] `eq:defect-sources`. -/
def SourceBound (C : ℝ) (M : BlocksB → ℝ) (w : Form0 N (SequenceAverages.N0 S))
    (t : Form2 N (SequenceAverages.N0 S)) (v : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ y : BlocksB, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ ν ρ,
    ‖w x‖ + ‖t μ ν x‖ + sp S.L S.k (S.toDomSeq.sc y) * ‖v ρ x‖ ≤
      C * shellWeight S.L β ((S.toDomSeq.sc y : ℤ) - 1) * M y

private theorem actionPair_add (F : Form1 N (SequenceAverages.N0 S))
    (t t' : Form2 N (SequenceAverages.N0 S)) (v v' : Form1 N (SequenceAverages.N0 S)) :
    actionPair S U F (t + t') (v + v') =
      actionPair S U F t v + actionPair S U F t' v' := by
  simp only [actionPair, Pi.add_apply, pair0, mul_add, ntr_add', sum_add_distrib, map_add]
  abel

private theorem SourceBound.mono {C C' : ℝ} {M : BlocksB → ℝ} {w t v}
    (h : SourceBound (N := N) S β C M w t v) (hC : C ≤ C') (hM : ∀ y, 0 ≤ M y) :
    SourceBound S β C' M w t v := by
  intro y x hx μ ν ρ
  exact (h y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (shellWeight_nonneg (by positivity))) (hM y))

private theorem SourceBound.add_action {C C' : ℝ} {M : BlocksB → ℝ} {t t' v v'}
    (hb : SourceBound (N := N) S β C M 0 t v) (hb' : SourceBound S β C' M 0 t' v') :
    SourceBound S β (C + C') M 0 (t + t') (v + v') := by
  intro y x hx μ ν ρ
  have hsum := add_le_add (hb y x hx μ ν ρ) (hb' y x hx μ ν ρ)
  rw [add_mul, add_mul]
  refine le_trans ?_ hsum
  simp only [Pi.zero_apply, norm_zero, zero_add, Pi.add_apply]
  rw [add_add_add_comm, ← mul_add]
  exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (SeqDom.sp_pos S.Lpos _).le)

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))
  (D : Set (Site (SequenceAverages.N0 s.fine))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
  (aa β δ₀ C : ℝ)

local notation "B₁" => Form1 N (SequenceAverages.N0 s.fine)
local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "a" => aC s.fine

/-- The bilinear defect β of Supplement `prop:form-defect`. Both operators are those of
Core `def:operators`(iv) with the inverses taken on the forms which vanish outside the
Dirichlet domain. -/
def formDefect (F A : B₁) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F)
      (DeltaAD S hG (fun _ ↦ True) logM V aa s.dir (aC_ne S) (s.restrictQ U A)) -
    pairForm1 a F (DeltaAD s.fine hG (fun _ ↦ True) logM U aa D (aC_ne s.fine) A)

/-- The two source fields for an action or averaging term in Supplement `prop:form-defect`. -/
def HasActionSources (B : B₁ → B₁ → ℂ) : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
    ∃ t v, (∀ F ∈ Form1.supportedOn (· ∈ D), B F A = actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v

omit [NeZero N] in
private theorem supported_of_piF1 {A : B₁} (h : piF1 hG D A = A) :
    A ∈ Form1.supportedOn (· ∈ D) := by
  rw [← h]
  apply Form1.mem_supportedOn_iff_forall.mpr
  intro μ x hx
  simp [piF1, show x ∉ bondsOf D μ from hx]

/-- The two parts of the three sources of Supplement `prop:form-defect` on the
range of the Dirichlet compression, as in `HasCompressedFormSources`. -/
def HasFormDefectSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A →
    ∃ t v w t' v', (∀ F, piF1 hG D F = F →
      s.formDefect U D hG aa F A = pairForm0 a (Ds1 a U F) w +
        actionPair s.fine U F (t + t') (v + v')) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v ∧
      SourceBound s.fine β C (gaugeFormNorm s U β A δ₀) w t' v'

/-- The part coming from the covariant curl, Supplement `prop:form-defect`. -/
def curlPart (F A : B₁) : ℂ :=
  pair2 (aC S) (D1 (aC S) V (s.restrictQ U F)) (D1 (aC S) V (s.restrictQ U A)) -
    pair2 a (D1 a U F) (D1 a U A)

/-- The gauge-fixing term of Supplement `eq:gauge-fixing-split-core`. -/
def gaugeFixingPart (F A : B₁) : ℂ :=
  pairForm0 (aC S) (Ds1 (aC S) V (s.restrictQ U F))
      (RsD S hG (fun _ ↦ True) logM V aa s.dir (Ds1 (aC S) V (s.restrictQ U A))) -
    pairForm0 a (Ds1 a U F) (RsD s.fine hG (fun _ ↦ True) logM U aa D (Ds1 a U A))

private theorem pair_DeltaAD (T : SeqDom) (W : Config N (SequenceAverages.N0 T))
    (E : Set (Site (SequenceAverages.N0 T))) (F A : Form1 N (SequenceAverages.N0 T)) :
    pairForm1 (aC T) F (DeltaAD T hG (fun _ ↦ True) logM W aa E (aC_ne T) A) =
      pair2 (aC T) (D1 (aC T) W F) (D1 (aC T) W A) +
      pairForm1 (aC T) F (hessOp' (aC T) hG W A) +
      pairForm0 (aC T) (Ds1 (aC T) W F)
        (RsD T hG (fun _ ↦ True) logM W aa E (Ds1 (aC T) W A)) +
      pairForm1 (aC T) F (constraintOp T (fun _ ↦ True) logM W aa A) := by
  rw [DeltaAD, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    LinearMap.comp_apply, pairForm1_symm _ F (D0L _ _ _), D0L_transpose, wpair_symm]
  change pairForm1 (aC T) F (Ds2 _ W (D1 _ W A) + hessOp' _ hG W A) + _ + _ = _
  rw [map_add, pairForm1_apply, ← pair2_D1 _ _ _ _ (fun μ ν _ ↦ D1_antisymm _ _ _ μ ν)]
  rfl

/-- The four contributions to Supplement `prop:form-defect`. -/
theorem formDefect_eq (F A : B₁) :
    s.formDefect U D hG aa F A =
      s.averagingPart U aa F A + s.curlPart U F A + s.curvaturePart U hG F A +
        s.gaugeFixingPart U D hG aa F A := by
  rw [formDefect, pair_DeltaAD, pair_DeltaAD, averagingPart, curlPart, curvaturePart,
    gaugeFixingPart, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, add_comm]
  simp only [add_assoc]
  rfl

/-- The gradient and value sources for the curvature term on the compressed one-forms
of Supplement `prop:form-defect`. -/
def HasCurvatureSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A → ∃ t v,
    (∀ F, piF1 hG D F = F → s.curvaturePart U hG F A = actionPair s.fine U F t v) ∧
    SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v

/-- The three gauge-fixing sources in Supplement `prop:form-defect`. -/
def HasGaugeFixingSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A →
    ∃ w t v, (∀ F, piF1 hG D F = F →
      s.gaugeFixingPart U D hG aa F A =
        pairForm0 a (Ds1 a U F) w + actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (gaugeFormNorm s U β A δ₀) w t v

variable {s U D hG aa β δ₀ C} in
/-- The sources of Supplement `prop:form-defect` depend on the penalty only through the
gauge-fixing part. -/
theorem HasGaugeFixingSources.congr_part {aa' : ℝ}
    (h : s.HasGaugeFixingSources U D hG aa β δ₀ C)
    (heq : s.gaugeFixingPart U D hG aa' = s.gaugeFixingPart U D hG aa) :
    s.HasGaugeFixingSources U D hG aa' β δ₀ C := by
  simpa only [HasGaugeFixingSources, heq] using h

/-- The exceptional-layer estimate in Supplement `prop:form-defect` with arbitrary
local majorant `M` and coefficient `C`. -/
def AveragingSourceBound : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
  ∀ y : detB s.fine.toDomSeq, s.fine.toDomSeq.sc y ≤ 1 → ∀ M : ℝ, 0 ≤ M →
    (∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M) →
    ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ,
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
      C * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M)

/-- Supplement `prop:form-defect` on any shift with the averaging identity. -/
theorem hasActionSources_averaging (hC : 0 ≤ C) (hsep : S.L ≤ S.R * S.L ^ S.mM)
    (heq : ∀ F A, s.averagingPart U aa F A = pairForm1 a F (s.averagingSource U aa A))
    (hbound : s.AveragingSourceBound U D aa C) :
    s.HasActionSources U D β C (s.averagingPart U aa) := by
  intro A hA
  have hb := hbound A hA
  refine ⟨0, s.averagingSource U aa A, fun F _ ↦ ?_, ?_⟩
  · refine (heq F A).trans ?_
    simp [actionPair, pair0, ntr]
  intro y x hx μ ν ρ
  let l := sp s.fine.L s.fine.k (s.fine.toDomSeq.sc y)
  have hl : 0 < l := SeqDom.sp_pos s.fine.Lpos _
  have hn := localFormNorm_nonneg s.fine U β A y
  have hval (i z) (hz : z ∈ shellSites s.fine y) :
      ‖A i z‖ ≤ l * localFormNorm s.fine U β A y :=
    norm_le_mul_shellNorm1 s.fine U β A _ hz i
  simp only [Pi.zero_apply, norm_zero, zero_add]
  by_cases hy : s.fine.toDomSeq.sc y ≤ 1
  · refine (hb y hy _ (mul_nonneg hl.le hn) hval x hx ρ).trans ?_
    rw [shellWeight_of_nonpos (show (s.fine.toDomSeq.sc y : ℤ) - 1 ≤ 0 by omega), mul_one]
    exact le_of_eq (congrArg (_ * ·) (inv_mul_cancel_left₀ hl.ne' _))
  have hi : 2 ≤ s.fine.toDomSeq.sc x := by
    rw [sc_of_mem_blk s.fine y.2 hx]
    omega
  rw [s.averagingSource_eq_zero U hsep aa A ρ hi, norm_zero, mul_zero]
  exact mul_nonneg (mul_nonneg hC (shellWeight_nonneg (by positivity))) hn

/-- Combine the four estimates of Supplement `prop:form-defect` on one local sequence. -/
theorem hasFormDefectSources_of_parts {Cav Ccu Cct Cgf : ℝ}
    (hav : s.HasActionSources U D β Cav (s.averagingPart U aa))
    (hcu : s.HasActionSources U D β Ccu (s.curlPart U))
    (hct : s.HasCurvatureSources U D hG β Cct)
    (hgf : s.HasGaugeFixingSources U D hG aa β δ₀ Cgf)
    (hact : 0 ≤ Cav + Ccu + Cct) (hg : 0 ≤ Cgf) :
    s.HasFormDefectSources U D hG aa β δ₀ (Cav + Ccu + Cct + Cgf) := by
  intro A hA
  have hs := supported_of_piF1 _ _ hG hA
  obtain ⟨ta, va, ea, ba⟩ := hav A hs
  obtain ⟨tc, vc, ec, bc⟩ := hcu A hs
  obtain ⟨th, vh, eh, bh⟩ := hct A hA
  obtain ⟨w, tg, vg, eg, bg⟩ := hgf A hA
  refine ⟨ta + tc + th, va + vc + vh, w, tg, vg, fun F hF ↦ ?_, ?_, ?_⟩
  · have hsF := supported_of_piF1 _ _ hG hF
    refine (formDefect_eq s U _ hG aa F A).trans ?_
    have hsum := actionPair_add s.fine U F
    rw [ea F hsF, ec F hsF, eh F hF, eg F hF, hsum, hsum, hsum, add_left_comm]
  · have hb := (ba.add_action _ _ bc).add_action _ _ bh
    exact hb.mono _ _ (le_add_of_nonneg_right hg) (fun y ↦ localFormNorm_nonneg _ _ _ _ y)
  refine bg.mono _ _ (le_add_of_nonneg_left hact) fun y ↦ ?_
  unfold gaugeFormNorm
  refine le_trans ?_ (le_weightedShellNorm _ _ _ _ _ y)
  exact mul_nonneg (by unfold formSpacing sp eta; positivity) (localFormNorm_nonneg ..)

/-- Lowering the gauge rate in Supplement `prop:form-defect` preserves all three sources. -/
theorem HasFormDefectSources.mono_rate {aa β δ δ' C : ℝ} (hC : 0 ≤ C) (h : δ' ≤ δ)
    (H : s.HasFormDefectSources U D hG aa β δ C) :
    s.HasFormDefectSources U D hG aa β δ' C := by
  intro A hA
  obtain ⟨t, v, w, t', v', he, ha, hg⟩ := H A hA
  refine ⟨t, v, w, t', v', he, ha, ?_⟩
  intro y x hx μ ν ρ
  exact (hg y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_left (gaugeFormNorm_anti s U β A h y)
    (mul_nonneg hC (shellWeight_nonneg (by positivity))))

end Lattices.SeqDom.IsLocalShift

open Lattices.SeqDom.IsLocalShift

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)

/-- Uniform quantification over the cubes of Supplement `def:two-local-sequences`,
including `eq:data-operator-conditions` with local separation product `L ^ e`. -/
def OnFormCubes (G : GaugeGroup N) (L : ℕ) (α δ₀ : ℝ)
    (P : ∀ {T : SeqDom} (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop) : Prop :=
  ∀ (S : SeqDom) (_ : S.L = L) (s : S.IsLocalShift)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (e m' r : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (WalkBridge.toDomains S hM hR).InD q) (hj : 0 < q.1.val)
    (U : Config N (SequenceAverages.N0 s.fine)),
    max (L : ℝ) (S.toContSeq.r1 (1 / 3) (δ₀ / 81)) ≤ (L : ℝ) ^ e →
    2 ^ 10 * Real.log L ≤ δ₀ * (L : ℝ) ^ e → s.IsCubePair r hM hR G q U α →
    P (s.walkCubeShift r hme heM hM hR hq hj) U (s.walkCubeDomB r hme heM hM hR hq)

omit [NeZero N] in
/-- Shrinking the rate strengthens the cube conditions of Supplement
`eq:data-operator-conditions`, so a uniform result still applies. -/
theorem OnFormCubes.mono_rate {L : ℕ} {α δ δ' : ℝ}
    (h0 : 0 < δ') (h : δ' ≤ δ) {P} (H : OnFormCubes G L α δ P) :
    OnFormCubes G L α δ' P := by
  intro S hS s hM hR e m' r hme heM q hq hj U hw hd hp
  refine H S hS s hM hR e m' r hme heM q hq hj U (le_trans ?_ hw) (hd.trans ?_) hp
  · refine max_le_max le_rfl ?_
    unfold Summation.ContSeq.r1
    refine max_le_max le_rfl ?_
    have : 0 ≤ Real.log S.toContSeq.L := Real.log_natCast_nonneg _
    gcongr
  · gcongr

/-! ### Averaging on walk cubes without size thresholds

The averaging argument of Supplement `prop:form-defect` uses only the rows on
shells 0 and −1 and the local duality estimate of `lem:average-square`. The local
separation product is only needed to be at least `L`, so block size one is included. -/

/-- The sites within three spacings of run A's fine lattice around the first domain of a local
cube lie in the cube on which the field is small (Supplement `def:two-local-sequences`). -/
private theorem mem_tcube_of_dist_le_three {S : SeqDom} (s : S.IsLocalShift) {e m : ℕ} (b : ℕ)
    (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))
    (hj₀ : 0 < j) {t} (ht : t ∈ (s.cubeShift b hme heM hj c hj₀).E)
    {z : Site (SequenceAverages.N0 s.fine)}
    (hz : dist (s.fine.ef z) t ≤ 3 * sp S.L s.fine.k 1) :
    z ∈ tcube s.fine (j + 1) c (b + 9) := by
  refine s.cubeShift_margin b hme heM hj c hj₀ t ht z (hz.trans ?_)
  have hsp := s.fine.sp_mono (show 1 ≤ j + 2 by omega)
  have hpos : 0 < sp S.L s.fine.k 1 := Lattices.sp_pos S.Lpos 1
  change 3 * sp S.L s.fine.k 1 ≤ 10 * sp S.L s.fine.k (j + 2)
  linarith

/-- The averaging estimate of Supplement `prop:form-defect` on all walk cubes, for every `L` and
every local block size. The two conditions on the rate in `OnFormCubes` are not used. -/
theorem exists_norm_averagingSource_le_unrestricted (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnFormCubes G L α δ₀ fun t U D ↦
        t.AveragingSourceBound U D aa (32 * N * (L : ℝ) ^ 4 * aa) := by
  obtain ⟨α, hα, H⟩ :=
    exists_norm_averagingSource_le_of_short_margin N (max 1 ((L - 1) / 2)) (le_max_left ..)
  refine ⟨α, hα, fun aa δ₀ ha _ ↦ ?_⟩
  intro S hSL s hM hR e m' r hme heM q hq hj U _ _ hs A _ y hy M hM₀ hA x hx μ
  subst hSL
  have hsep : S.L ≤ S.L ^ (e - m') * S.L ^ m' := by
    rw [← pow_add]
    exact Nat.le_self_pow (by omega) _
  exact H (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    (max_eq_right (one_le_hS S S.three_le_L)).symm (s.walkCubeShift r hme heM hM hR hq hj)
    (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep G (q.1.val + 1) _ U hs.1
    (fun _ ht _ hz ↦ mem_tcube_of_dist_le_three s r _ heM _ _ hj ht hz)
    aa ha.le A y y.2 hy M hM₀ hA x hx μ

/-- The averaging part of Supplement `prop:form-defect` in the local shell norm. -/
theorem exists_formDefect_averaging_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β (32 * N * (L : ℝ) ^ 4 * aa) (t.averagingPart U aa) := by
  obtain ⟨α, hα, H⟩ := exists_norm_averagingSource_le_unrestricted G L
  refine ⟨α, hα, ?_⟩
  intro aa β ha _ δ hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp
  have hsep : S.L ≤ S.L ^ (e - m') * S.L ^ m' := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact Nat.le_self_pow (by omega) _
  exact hasActionSources_averaging _ _ _ _ β _ (by positivity) hsep
    (s.averagingPart_eq_walkCube U r hme heM hM hR hq hj aa)
    (H aa δ ha hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp)

/-- The same sources work with any smaller positive rate in Supplement
`prop:form-defect`, with no change of constant. -/
theorem OnFormCubes.formDefect_mono_rate {L : ℕ} {α aa β δ δ' C : ℝ} (hC : 0 ≤ C)
    (h0 : 0 < δ') (h : δ' ≤ δ)
    (H : OnFormCubes G L α δ fun t U D ↦ t.HasFormDefectSources U D hG aa β δ C) :
    OnFormCubes G L α δ' fun t U D ↦ t.HasFormDefectSources U D hG aa β δ' C := by
  intro S hS s hM hR e m' r hme heM q hq hj U hw hd hp
  exact HasFormDefectSources.mono_rate _ _ _ hG hC h
    (H.mono_rate h0 h S hS s hM hR e m' r hme heM q hq hj U hw hd hp)

/-! ### Local cubes under the thresholds of Core `thm:walks`

As in `OnGalerkinCubes`, the centre is arbitrary. We use the enlargements
`b ≤ 4` of Core `def:walk-cubes`(ii) with smallness through `b + 9`.
Supplement `def:two-local-sequences` uses `b = 0`. The local block exponent
is at least `m₀ + 1`, so that the local separation product is at least `L ^ 2`.
Since `ellT L m = 2 * L ^ m`, `M = L ^ S.mM` and `a_k = 1`, the condition
`10 * L ^ S.mM < L ^ S.mT` is exactly `20 M a_k < ℓ_𝕋` in Core `thm:walks`.
As in `OnGalerkinCubes`, we impose no extra lower bound on the ambient separation `S.R`. -/

/-- The averaging part of Supplement `prop:form-defect` on the extra shell and the first shared
shell, with the constant of the source. `M` is any local upper bound. The size conditions of
`OnLocalCubes` are used only through `1 ≤ m`. -/
theorem exists_norm_averagingSource_le (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.AveragingSourceBound U D aa (32 * N * (L : ℝ) ^ 4 * aa) := by
  obtain ⟨α, hα, H⟩ := exists_norm_averagingSource_le_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨0, 0, 0, α, hα, fun aa δ₀ ha _ ↦ ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm _ _ _ _ _ hs _ _ A _ y hy M hM hA x hx μ
  subst hSL
  have hsep : 2 * S.L ≤ S.L ^ (e - m) * S.L ^ m := by
    rw [← pow_add]
    calc 2 * S.L ≤ S.L ^ 2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos (by omega)
  exact H (cubeSpec S e m b hme heM j hj c).toSeqDom rfl (s.cubeShift b hme heM hj c hj₀)
    (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep G (j + 1) _ U hs
    (fun _ ht _ hz ↦ mem_tcube_of_dist_le_three s b hme heM hj c hj₀ ht hz)
    aa ha.le A y y.2 hy M hM hA x hx μ

/-- The curl part of Supplement `prop:form-defect` in the local shell norm. The constant of the
proof does not depend on `β`, and the size conditions of `OnLocalCubes` are not used. -/
theorem exists_formDefect_curl_sources (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasActionSources U D β C (t.curlPart U) := by
  obtain ⟨α, C, hα, hC, H⟩ := exists_curlSources_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨0, 0, 0, α, hα, fun β hβ ↦ ⟨C, hC, fun _ _ ↦ ?_⟩⟩
  intro S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _ _ A _
  subst hSL
  have hsep : S.L ≤ S.L ^ (e - m) * S.L ^ m := by
    rw [← pow_add]
    exact Nat.le_self_pow (by omega) _
  obtain ⟨t, v, hpair, hbound⟩ := H β hβ (cubeSpec S e m b hme heM j hj c).toSeqDom rfl
    (s.cubeShift b hme heM hj c hj₀) (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep
    G (j + 1) _ U (by omega) hs (s.cubeShift_sc_le b hme heM hj c hj₀)
    (s.cubeShift_margin b hme heM hj c hj₀) A
  refine ⟨t, v, fun F _ ↦ hpair F, fun y x hx μ ν ρ ↦ ?_⟩
  rw [Pi.zero_apply, norm_zero, zero_add]
  exact hbound y y.2 _ (localFormNorm_nonneg _ _ _ _ y)
    (isShellMajorant_localFormNorm _ _ _ _ y) x hx μ ν ρ

/-- **The curvature part of Supplement `prop:form-defect`** in the local shell norm, from
`lem:curvature-term` and the bound of Core `eq:hessian` for the plaquettes at the cut. The tests and
the forms have their values in `𝔤ᶜ`. The constant of the proof does not depend on `β`, and the size
conditions of `OnLocalCubes` are not used. -/
theorem exists_formDefect_curvature_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasCurvatureSources U D hG β C := by
  obtain ⟨α, C, hα, hC, H⟩ := exists_curvatureSources_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨0, 0, 0, α, hα, fun β hβ ↦ ⟨C, hC, fun _ _ ↦ ?_⟩⟩
  intro S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _ _ A _
  subst hSL
  have hsep : S.L ≤ S.L ^ (e - m) * S.L ^ m := by
    rw [← pow_add]
    exact Nat.le_self_pow (by omega) _
  have hM : 2 * S.L + 1 ≤ S.L ^ S.mM :=
    (by nlinarith : 2 * S.L + 1 ≤ S.L ^ 2).trans (Nat.pow_le_pow_right S.Lpos (by omega))
  obtain ⟨t, v, hpair, hbound⟩ := H β hβ (cubeSpec S e m b hme heM j hj c).toSeqDom rfl
    (s.cubeShift b hme heM hj c hj₀) (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep
    G hG (j + 1) _
    (s.fine.ef ⁻¹' (cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c).tgt 0)
    U (by omega) hs (s.cubeShift_sc_le b hme heM hj c hj₀)
    (s.cubeShift_margin b hme heM hj c hj₀)
    (fun x hx z hz ↦ tcube_mono s.fine (j + 1) c (by omega : b + 6 ≤ b + 9)
      (mem_tcube_of_dinf_le s.fine hme heM (Nat.succ_le_succ hj) c x z hx (hz.trans hM))) A
  refine ⟨t, v, fun F hF ↦ hpair F (supported_of_piF1 _ _ hG hF) fun μ x ↦
    hF ▸ QLieC.piF1_mem hG _ F μ x, fun y x hx μ ν ρ ↦ ?_⟩
  rw [Pi.zero_apply, norm_zero, zero_add]
  exact hbound y y.2 _ (localFormNorm_nonneg _ _ _ _ y)
    (isShellMajorant_localFormNorm _ _ _ _ y) x hx μ ν ρ

end CoreLean
