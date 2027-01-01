module

public import CoreLean.WilsonLoop.Core.FormDefect

/-!
# The three sources of the one-form Galerkin error

## Main definitions and statements

* `gradUT` is the transpose of the full covariant gradient.
* `formSourceMapₗ` acts on a site field with entries `s₂`, `s₁`, `ℓ s₀`.
* `HasFormDefectSources.hasCompressedFormSources` gives the compressed pairing
  and the weighted bound for that map.

## Implementation notes and references

Supplement `prop:form-defect`, `lem:form-lift`, `prop:form-galerkin` and
[WL] `lem:shell-reduction`. The value source carries the spacing of the
block in its norm. Its inverse occurs only in the pairing.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  WalkLocal WilsonLoop Real Transports

variable {N : ℕ}

namespace Transports

variable {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)

/-- Transpose of the full gradient in Supplement `prop:form-defect`.
Apply the covariant divergence to each column, including the diagonal. -/
def gradUT (t : Form2 N n) : Form1 N n :=
  fun ν ↦ Ds1L a U (fun μ ↦ t μ ν)

/-- Summation by parts for the gradient term in Supplement `prop:form-defect`. -/
theorem pairForm1_gradUT (F : Form1 N n) (t : Form2 N n) :
    (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t μ ν)) = pairForm1 a F (gradUT a U t) := by
  rw [pairForm1_apply, pair1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [gradUT, Ds1L_apply]
  unfold Ds1
  rw [pair0_sum_right]
  exact Finset.sum_congr rfl fun μ _ ↦ pair0_Dfw a U μ (F ν) (t μ ν)

end Transports

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Src" => Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)

namespace SequenceOperators

variable (S : SeqDom)
local notation "n₀" => SequenceAverages.N0 S

/-- Site coordinates for the three sources in [WL] `eq:defect-sources`.
The third entry incorporates the spacing of the shell containing the site. -/
def formSources (w : Form0 N n₀) (t : Form2 N n₀) (v : Form1 N n₀) (x : Site n₀) : Src :=
  (w x, fun μ ν ↦ t μ ν x, fun ρ ↦ (sp S.L S.k (S.toDomSeq.sc x) : ℂ) • v ρ x)

/-- The product norm is bounded by the sum in [WL] `eq:defect-sources`. -/
theorem SourceBound.norm_formSources_le {β C : ℝ} {M w t v}
    (h : SourceBound (N := N) S β C M w t v) (y : detB S.toDomSeq)
    {x : Site n₀} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    ‖formSources S w t v x‖ ≤ C * shellWeight S.L β ((S.toDomSeq.sc y : ℤ) - 1) * M y := by
  have hℓ := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  have hb := h y x hx
  have hw := (le_add_of_nonneg_right (norm_nonneg (t 0 0 x))).trans
    ((le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hb 0 0 0))
  have hn := (norm_nonneg _).trans hw
  rw [formSources, sc_of_mem_blk S y.2 hx, Prod.norm_mk, Prod.norm_mk]
  refine max_le hw (max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun μ ↦
    (pi_norm_le_iff_of_nonneg hn).mpr fun ν ↦ ?_) ((pi_norm_le_iff_of_nonneg hn).mpr fun ρ ↦ ?_))
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hb μ ν 0))
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hb 0 0 ρ)

/-- Addition of the two contributions in Supplement `prop:form-defect`. -/
theorem formSources_add (w w' : Form0 N n₀) (t t' : Form2 N n₀) (v v' : Form1 N n₀) :
    formSources S (w + w') (t + t') (v + v') =
      formSources S w t v + formSources S w' t' v' := by
  funext x
  simp [formSources, smul_add, Prod.mk_add_mk, funext_iff]

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "nB" => SequenceAverages.N0 s.fine
local notation "a" => aC s.fine

/-- The source representing the defect in Supplement `prop:form-galerkin`.
Undo the spacing on the value component before testing against a one-form. -/
def formSourceMap (f : Site nB → Src) : Form1 N nB :=
  D0L a U (fun x ↦ (f x).1) + gradUT a U (fun μ ν x ↦ (f x).2.1 μ ν) +
    fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2.2 ρ

/-- The complex linear map on sources in Supplement `prop:form-galerkin`. -/
def formSourceMapₗ : (Site nB → Src) →ₗ[ℂ] Form1 N nB where
  toFun := s.formSourceMap U
  map_add' f g := by
    unfold formSourceMap gradUT
    rw [add_add_add_comm, add_add_add_comm (D0L _ _ _)]
    congr 1
    · exact congrArg₂ (· + ·)
        (map_add (D0L a U) (fun x ↦ (f x).1) (fun x ↦ (g x).1))
        (funext fun ν ↦ map_add (Ds1L a U) (fun μ x ↦ (f x).2.1 μ ν)
          (fun μ x ↦ (g x).2.1 μ ν))
    · exact funext fun ρ ↦ funext fun x ↦ smul_add _ ((f x).2.2 ρ) ((g x).2.2 ρ)
  map_smul' c f := by
    unfold formSourceMap gradUT
    rw [RingHom.id_apply, smul_add, smul_add]
    congr 1
    · exact congrArg₂ (· + ·) (map_smul (D0L a U) c (fun x ↦ (f x).1))
        (funext fun ν ↦ map_smul (Ds1L a U) c (fun μ x ↦ (f x).2.1 μ ν))
    · exact funext fun ρ ↦ funext fun x ↦ smul_comm _ c ((f x).2.2 ρ)

@[simp] theorem formSourceMapₗ_apply (f : Site nB → Src) :
    s.formSourceMapₗ U f = s.formSourceMap U f := rfl

/-- The three pairings in Supplement `prop:form-defect` for arbitrary site data. -/
theorem pairForm1_formSourceMap (f : Site nB → Src) (F : Form1 N nB) :
    pairForm1 a F (s.formSourceMap U f) =
      pairForm0 a (Ds1 a U F) (fun x ↦ (f x).1) +
      actionPair s.fine U F (fun μ ν x ↦ (f x).2.1 μ ν)
        (fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2.2 ρ) := by
  rw [formSourceMap, map_add, map_add, pairForm1_symm _ F (D0L _ _ _), D0L_transpose,
    wpair_symm, actionPair, pairForm1_gradUT, add_assoc]
  rfl

/-- Reconstruct the pairing of Supplement `prop:form-defect` from its three
sources with the shell spacing included in the last coordinate. -/
theorem pairForm1_formSourceMap_formSources (w : Form0 N nB) (t : Form2 N nB)
    (v F : Form1 N nB) :
    pairForm1 a F (s.formSourceMapₗ U (formSources s.fine w t v)) =
      pairForm0 a (Ds1 a U F) w + actionPair s.fine U F t v := by
  rw [formSourceMapₗ_apply, pairForm1_formSourceMap]
  have hv : (fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ •
      (formSources s.fine w t v x).2.2 ρ) = v := by
    funext ρ x
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (SeqDom.sp_pos S.Lpos _).ne') _
  rw [hv]
  rfl

/-- In [WL] `eq:weighted-shell-norm` the term at the block itself has weight one. -/
theorem le_formWeightedShellNorm (u : detB s.fine.toDomSeq → ℝ) (δ : ℝ)
    (y : detB s.fine.toDomSeq) :
    u y ≤ weightedShellNorm s.formDist s.formSpacing δ u y := by
  have hℓ : 0 < s.formSpacing y := SeqDom.sp_pos S.Lpos _
  have hd : s.formDist y y = 0 := by simp [formDist, Summation.ContSeq.dd, wdist_self]
  simpa [hd, div_self hℓ.ne'] using
    le_weightedShellNorm s.formDist s.formSpacing δ u y y

variable [NeZero N] {G : GaugeGroup N} {s} {U} {D : Set (Site (SequenceAverages.N0 s.fine))}
  {hG : G.LieInput}

/-- The sources in Supplement `prop:form-defect` at unit penalty give the
compressed identity and the weighted bound required by [WL] `lem:shell-reduction`. -/
theorem HasFormDefectSources.hasCompressedFormSources {β δ₀ C : ℝ}
    (h : s.HasFormDefectSources U D hG 1 β δ₀ C) (hC : 0 ≤ C) :
    s.HasCompressedFormSources hG U D β δ₀ (2 * C) (localFormNorm s.fine U β)
      (s.formSourceMapₗ U) := by
  intro A hA
  obtain ⟨t, v, w, t', v', heq, ha, hg⟩ := h A hA
  refine ⟨formSources s.fine w (t + t') (v + v'), fun F hF ↦ ?_, fun y x hx ↦ ?_⟩
  · exact (heq F hF).trans
      (s.pairForm1_formSourceMap_formSources U w (t + t') (v + v') F).symm
  · have hsum := formSources_add s.fine 0 w t t' v v'
    rw [zero_add] at hsum
    rw [hsum, Pi.add_apply, two_mul, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hg.norm_formSources_le s.fine y hx))
    exact (ha.norm_formSources_le s.fine y hx).trans (mul_le_mul_of_nonneg_left
      (s.le_formWeightedShellNorm _ _ y) (mul_nonneg hC (shellWeight_nonneg (by positivity))))

/-- Increase the constant for the sources in [WL] `eq:defect-sources`. -/
theorem HasCompressedFormSources.mono {β δ K K' : ℝ} {u R}
    (h : s.HasCompressedFormSources hG U D β δ K u R) (hK : K ≤ K')
    (hu : ∀ A y, 0 ≤ u A y) : s.HasCompressedFormSources hG U D β δ K' u R := by
  intro A hA
  obtain ⟨f, heq, hf⟩ := h A hA
  refine ⟨f, heq, fun y x hx ↦ (hf y x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (shellWeight_nonneg (by positivity)))
    ((hu A y).trans (s.le_formWeightedShellNorm _ _ y))

/-- Increase the common propagator constant in Supplement `prop:form-galerkin`. -/
theorem HasFormGalerkinEstimates.mono {δ K K' : ℝ} {u R}
    (h : s.HasFormGalerkinEstimates hG U D δ K u R) (hK : K ≤ K') :
    s.HasFormGalerkinEstimates hG U D δ K' u R := by
  have hℓ (w) : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  refine { h with local_bound := ?_, lift_bound := h.lift_bound.mono ?_ }
  · intro w g hg v
    exact (h.local_bound w g hg v).trans (by have := hℓ v; gcongr)
  · intro y w
    refine mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun v _ ↦ ?_)
    have := hℓ y
    have := hℓ w
    positivity

end Lattices.SeqDom.IsLocalShift

end CoreLean
