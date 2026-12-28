module

public import CoreLean.UnitInverseShift
public import CoreLean.UnitInverseForm

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): `Γ_S(1, 0)` is real

BALABAN_CORE.tex, l. 10763: "At `t = 0` the configuration is trivial, `V^{(n)} = id`, and `𝒯₀` maps the functions with
values in `𝔤` to such functions (Lemma `unit-maps`(iv))". At the trivial pair `(1, 0)` of the old sequence, with the
operators of the Landau theorem at the trivial pair (`TrivLandau`), and at a setting with `V^{ref} = 1` (which is real):

* `unitBil_oneC_im`: `⟨X, Δ^{(n)}Y⟩` is real for `X, Y` with values in `𝔤`: at `𝐉 = 0` the term of the current
  vanishes; the first term pairs `a_n^{-1}X` with `((QG₁Q^*)^{-1} - 𝖺)a_n^{-1}Y`, both with values in `𝔤`
  (`L_oneC_mem_lie`), with real weights (`wpair_herm_im`); `𝐆^{(2)}` is a sum of `tr B̄X B̄Y` with `B̄` the mean of
  the sums along the paths (`Btil_oneC`), with values in `𝔤`;
* `gammaS_oneC_mem_lie`: `Γ_S(1, 0)` maps the functions with values in `𝔤` to such functions, its values being
  `Σ_a⟨Cδ_be_a, Δ^{(n)}CB̃⟩e_a` with real coefficients (`C` preserves `𝔤` in a real setting, `Cmap_mem_lie`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma herm_of_lie {X : Mat} (hX : X ∈ G.lie) : X.conjTranspose = X := (GaugeGroup.mem_lie_iff.1 hX).2

include hG in
/-- `B̄(y, x)` has values in `𝔤` on the forms with values in `𝔤`. -/
lemma btil_oneC_mem_lie {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) {B : Form1 N n}
    (hB : ∀ μ z, B μ z ∈ G.lie) : Btil (RelativeAverage.oneC (N := N)) y h x B ∈ G.lie := by
  rw [Btil_oneC, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  have e : ((RelativeAverage.nG h x : ℂ))⁻¹ = (((RelativeAverage.nG h x : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [e]
  exact G.smul_mem_lie (CoreLean.GaugeGroup.LieInput.sum_mem hG _ fun i _ => BsumL_mem_lie hG _ hB) _

include hG in
/-- **`𝐆^{(2)}(X, Y)` is real at `V = 1`** for `X, Y` with values in `𝔤`. -/
lemma G2bil_oneC_im (S : SeqDom) (n : ℕ) {X Y : Form1 N (nn (hS S) S.mT S.k n)} (hX : ∀ μ z, X μ z ∈ G.lie)
    (hY : ∀ μ z, Y μ z ∈ G.lie) : (G2bil S n (RelativeAverage.oneC (N := N)) X Y).im = 0 := by
  classical
  unfold G2bil
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  exact ntr_herm_im (herm_of_lie (btil_oneC_mem_lie hG _ _ _ hX)) (herm_of_lie (btil_oneC_mem_lie hG _ _ _ hY))

/-- **`⟨X, Δ^{(n)}Y⟩` is real at the trivial pair** for `X, Y` with values in `𝔤`. -/
theorem unitBil_oneC_im (S : SeqDom) (n : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hTL : TrivLandau hG (oldSeq S n) ΩD) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hV : σ.Vref = RelativeAverage.oneC)
    {X Y : Form1 N (nn (hS S) S.mT S.k n)} (hX : ∀ μ z, X μ z ∈ G.lie) (hY : ∀ μ z, Y μ z ∈ G.lie) :
    (unitBil hG S n ΩD RelativeAverage.oneC 0 σ X Y).im = 0 := by
  have hX' := embB_mem_lie S n hX
  have hY' := embB_mem_lie S n hY
  -- `((QG₁Q^*)^{-1} - 𝖺)a_n^{-1}Y` has values in `𝔤`
  have hF : ∀ c, firstOp hG S n ΩD RelativeAverage.oneC 0 (embB S n Y) c ∈ G.lie := by
    intro c
    have h1 := L_oneC_mem_lie hG (oldSeq S n) ΩD hTL.1 hTL.2.2 hY' c
    have h2 : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie := by
      have e : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ = (((c.ac ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [e]
      exact G.smul_mem_lie (hY' c) _
    show WalkLocal.retainedLayerInverseL (S := oldSeq S n) hG ΩD RelativeAverage.oneC
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0) (embB S n Y) c -
        (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie
    simpa [sub_eq_add_neg] using hG.add_mem _ h1 _ (G.neg_mem_lie h2)
  have hfirst : (pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n ΩD RelativeAverage.oneC 0
      (embB S n Y))).im = 0 := by
    change (wpair (fun c : LBond (oldSeq S n) => ((c.ac ^ 4 : ℝ) : ℂ)) _ _).im = 0
    exact CoreLean.BlockFormDirichlet.wpair_real _ _ _ (fun c => herm_of_lie (hX' c)) (fun c => herm_of_lie (hF c))
  unfold unitBil
  simp only [map_zero, mul_zero, sub_zero]
  rw [Complex.add_im, hfirst, zero_add, hV]
  exact G2bil_oneC_im hG S n hX hY

/-- A setting with `V^{ref} = 1` is real. -/
lemma isReal_of_oneC {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (hV : σ.Vref = RelativeAverage.oneC) : σ.IsReal := by
  intro b _
  rw [hV]
  exact G.carrier.one_mem

/-- The form of the data on `S` has values in `𝔤` if the data do. -/
lemma formOfDataL_mem_lie (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    {μ : LBond (oldSeq S n) → Mat} (hμ : ∀ c, μ c ∈ G.lie) : ∀ ν z, formOfDataL S n Sb μ ν z ∈ G.lie := by
  classical
  intro ν z
  simp only [formOfDataL, LinearMap.pi_apply]
  split_ifs
  · exact hμ _
  · exact G.zero_mem_lie

/-- **`Γ_S(1, 0)` maps the functions with values in `𝔤` to such functions** (core l. 10763, `lem:unit-maps`(iv)). -/
theorem gammaS_oneC_mem_lie (hGc : IsClosed G.mats) (S : SeqDom) (n : ℕ) (hn : n < S.k)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hTL : TrivLandau hG (oldSeq S n) ΩD) {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hV : σ.Vref = RelativeAverage.oneC) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    {μ : LBond (oldSeq S n) → Mat} (hμ : ∀ c, μ c ∈ G.lie) (c : LBond (oldSeq S n)) :
    GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ c ∈ G.lie := by
  classical
  have hreal := isReal_of_oneC σ hV
  have hY : ∀ ν z, σ.Cmap (formOfDataL S n Sb μ) ν z ∈ G.lie :=
    Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (formOfDataL_mem_lie S n Sb hμ)
  show GammaSL hG S n ΩD RelativeAverage.oneC 0 σ Sb μ c ∈ G.lie
  unfold GammaSL
  simp only [LinearMap.pi_apply]
  split_ifs with hc
  · rw [LinearMap.sum_apply]
    refine CoreLean.GaugeGroup.LieInput.sum_mem hG _ fun a _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    have hea : ((hsBasis hG a : ↥(lieSub hG)) : Mat) ∈ G.lie := (hsBasis hG a : ↥(lieSub hG)).2
    have hX : ∀ ν z, σ.Cmap (deltaB hc.choose ((hsBasis hG a : ↥(lieSub hG)) : Mat)) ν z ∈ G.lie :=
      Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie' hea _)
    set z := unitBilL hG S n ΩD RelativeAverage.oneC 0 σ
      (σ.Cmap (deltaB hc.choose ((hsBasis hG a : ↥(lieSub hG)) : Mat))) (CmapL σ (formOfDataL S n Sb μ)) with hz
    have hz0 : z.im = 0 := unitBil_oneC_im hG S n hTL σ hV hX hY
    have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz0])
    rw [hzr]
    exact G.smul_mem_lie hea _
  · exact G.zero_mem_lie

/-- **The bonds of `S`** among the bonds of the layers of the old sequence. -/
def sBondSet (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : Set (LBond (oldSeq S n)) :=
  {c | ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1}

omit [NeZero N] in
open Classical in
/-- **The squared norms of the form of the data** on `𝖻^*(𝒪)` are those of the data on the bonds of `S`. -/
lemma sum_hs2_formOfData (S : SeqDom) (n : ℕ) (hn : n < S.k) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (hSb : Sb ⊆ bStarO S n) (f : LBond (oldSeq S n) → Mat) :
    ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb f b.1 b.2) =
      ∑ c ∈ Finset.univ.filter (· ∈ sBondSet S n Sb), hs2 (f c) := by
  classical
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  have hz : hs2 (0 : Mat) = 0 := by simp [hs2, ntr]
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ Sb)]
  have h2 : ∑ b ∈ (Finset.univ.filter (· ∈ bStarO S n)).filter (fun b => ¬ b ∈ Sb),
      hs2 (formOfDataL S n Sb f b.1 b.2) = 0 :=
    Finset.sum_eq_zero fun b hb => by
      rw [formOfDataL_of_not f (Finset.mem_filter.1 hb).2, hz]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun b hb => lbOf hn b (hSbO (Finset.mem_filter.1 hb).2)) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, (Finset.mem_filter.1 hb).2, rfl⟩
  · intro b hb b' hb' he
    have h1 := congrArg Subtype.val he
    simp only [lbOf] at h1
    have h2 := (Prod.mk.inj h1).2
    exact Prod.ext (Prod.mk.inj h2).2 (levelPoint_injective S hn.le (Prod.mk.inj h2).1)
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.1 hc).2
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSb hb⟩, hb⟩, lbOf_eq hbc⟩
  · intro b hb
    rw [formOfDataL_of_mem hn hSbO f (Finset.mem_filter.1 hb).2]

section KernelFromData

variable {S : SeqDom} {R : Set (LBond S)} [Fintype R]

local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)

open Classical in
/-- The function on the bonds of the layers of a function on `R` with values in `𝔤^c`, extended by `0`. -/
def fhat (μ : L2 R (lieCE hG)) : LBond S → Mat :=
  fun c => if h : c ∈ R then flat.symm ((μ.ofLp ⟨c, h⟩ : lieCE hG) : EN) else 0

open Classical in
lemma fhat_eq_sum (μ : L2 R (lieCE hG)) :
    fhat hG μ = ∑ c' : R, Pi.single c'.1 (flat.symm ((μ.ofLp c' : lieCE hG) : EN)) := by
  funext b
  rw [Finset.sum_apply]
  by_cases hb : b ∈ R
  · rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp only [fhat, dif_pos hb, Pi.single_eq_same]
    · intro c' _ hc'
      have hne : b ≠ c'.1 := fun he => hc' (Subtype.ext he.symm)
      rw [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [fhat, dif_neg hb]
    refine (Finset.sum_eq_zero fun c' _ => ?_).symm
    have hne : b ≠ c'.1 := fun he => hb (he ▸ c'.2)
    rw [Pi.single_eq_of_ne hne]

/-- **The kernel of `x + Γ` applied to a function on `R`**: `xμ(c) + (Γμ̂)(c)`. -/
lemma kerApply_gKer_val (Γ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ)
    (μ : L2 R (lieCE hG)) (c : R) :
    flat.symm (((kerApply (gKer hG Γ hΓ x) μ).ofLp c : lieCE hG) : EN) =
      ((x : ℝ) : ℂ) • flat.symm ((μ.ofLp c : lieCE hG) : EN) + Γ (fhat hG μ) c.1 := by
  classical
  have h1 : (((kerApply (gKer hG Γ hΓ x) μ).ofLp c : lieCE hG) : EN) =
      ∑ c', gKerFull Γ x c c' ((μ.ofLp c' : lieCE hG) : EN) := by
    rw [kerApply_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun c' _ => gKer_coe hG Γ hΓ x c c' (μ.ofLp c')
  have e : ∀ c', flat.symm (gKerFull Γ x c c' ((μ.ofLp c' : lieCE hG) : EN)) =
      (if c = c' then ((x : ℝ) : ℂ) • flat.symm ((μ.ofLp c' : lieCE hG) : EN) else 0) +
        entry Γ c.1 c'.1 (flat.symm ((μ.ofLp c' : lieCE hG) : EN)) := fun c' => by
    rw [show ((μ.ofLp c' : lieCE hG) : EN) = flat (flat.symm ((μ.ofLp c' : lieCE hG) : EN)) from
      (LinearEquiv.apply_symm_apply _ _).symm, gKerFull_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  rw [h1, map_sum, Finset.sum_congr rfl (fun c' _ => e c'), Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]
  congr 1
  rw [fhat_eq_sum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c' _ => by unfold entry; rfl

include hG in
/-- **The kernel of `x + Γ` is real** if `Γ` maps the functions with values in `𝔤` to such functions. -/
theorem gKer_real (Γ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ)
    (hΓlie : ∀ f, (∀ c, f c ∈ G.lie) → ∀ c, Γ f c ∈ G.lie) :
    ∀ μ : L2 R (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) → ∀ c, (kerApply (gKer hG Γ hΓ x) μ).ofLp c ∈ lieW hG := by
  classical
  intro μ hμ c
  have hf : ∀ b, fhat hG μ b ∈ G.lie := fun b => by
    simp only [fhat]
    split_ifs with hb
    · exact hμ ⟨b, hb⟩
    · exact G.zero_mem_lie
  have hv := kerApply_gKer_val hG Γ hΓ x μ c
  have hμ' : flat.symm ((μ.ofLp c : lieCE hG) : EN) ∈ G.lie := hμ c
  have hmem : flat.symm (((kerApply (gKer hG Γ hΓ x) μ).ofLp c : lieCE hG) : EN) ∈ G.lie := by
    rw [hv]
    exact hG.add_mem _ (G.smul_mem_lie hμ' _) _ (hΓlie _ hf c.1)
  exact hmem

/-- **The kernel of `x + Γ` is coercive on `𝔤`** with `γ` if `Γ` is, on the functions on `R`, and `x ≥ 0`. -/
theorem gKer_pos (Γ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (hΓ : ∀ f c, Γ f c ∈ G.lieC) {x γ : ℝ}
    (hx : 0 ≤ x)
    (hposΓ : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) → (∀ c, c ∉ R → f c = 0) →
      γ * ∑ c : R, hs2 (f c.1) ≤ (∑ c : R, ntr (f c.1 * Γ f c.1)).re) :
    ∀ μ : L2 R (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      γ * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
        (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply (gKer hG Γ hΓ x) μ).ofLp c))).re := by
  classical
  intro μ hμ
  have hf : ∀ b, fhat hG μ b ∈ G.lie := fun b => by
    simp only [fhat]
    split_ifs with hb
    · exact hμ ⟨b, hb⟩
    · exact G.zero_mem_lie
  have hf0 : ∀ b, b ∉ R → fhat hG μ b = 0 := fun b hb => by simp only [fhat, dif_neg hb]
  have hval : ∀ c : R, retainedKernelValue (μ.ofLp c) = fhat hG μ c.1 := fun c => by
    simp only [retainedKernelValue, fhat, dif_pos c.2]
  have h1 := hposΓ _ hf hf0
  have hsplit : ∑ c, ntr (retainedKernelValue (μ.ofLp c) *
      retainedKernelValue ((kerApply (gKer hG Γ hΓ x) μ).ofLp c)) =
      ((x : ℝ) : ℂ) * ∑ c : R, ntr (fhat hG μ c.1 * fhat hG μ c.1) +
        ∑ c : R, ntr (fhat hG μ c.1 * Γ (fhat hG μ) c.1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hv' : flat.symm ((μ.ofLp c : lieCE hG) : EN) = fhat hG μ c.1 := hval c
    rw [show retainedKernelValue ((kerApply (gKer hG Γ hΓ x) μ).ofLp c) =
      flat.symm (((kerApply (gKer hG Γ hΓ x) μ).ofLp c : lieCE hG) : EN) from rfl, kerApply_gKer_val, hval, hv',
      Matrix.mul_add, ntr_add', Matrix.mul_smul, ntr_smul]
  have hpos0 : 0 ≤ (((x : ℝ) : ℂ) * ∑ c : R, ntr (fhat hG μ c.1 * fhat hG μ c.1)).re := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    refine mul_nonneg hx (Finset.sum_nonneg fun c _ => ?_)
    have : (ntr (fhat hG μ c.1 * fhat hG μ c.1)).re = hs2 (fhat hG μ c.1) := by
      rw [hs2, herm_of_lie (hf c.1)]
    rw [this]
    exact hs2_nonneg _
  have hs : ∑ c, hs2 (retainedKernelValue (μ.ofLp c)) = ∑ c : R, hs2 (fhat hG μ c.1) :=
    Finset.sum_congr rfl fun c _ => by rw [hval]
  rw [hsplit, Complex.add_re, hs]
  linarith

end KernelFromData

omit [NeZero N] in
open Classical in
/-- **The lower bound of `lem:unit-form-trivial` on the bonds of `S`**: the bound of `gammaS_trivial_lower`, with its
sum over `𝖻^*(𝒪)`, is the positivity of `Γ` on the functions on the bonds of `S`. -/
lemma pos_on_sBonds (S : SeqDom) (n : ℕ) (hn : n < S.k) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (hSb : Sb ⊆ bStarO S n) (Γ : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) {γ : ℝ}
    (hlow : ∀ μ : LBond (oldSeq S n) → Mat, (∀ c, μ c ∈ G.lie) →
      γ * ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
        (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (Γ μ)).re) :
    ∀ f : LBond (oldSeq S n) → Mat, (∀ c, f c ∈ G.lie) → (∀ c, c ∉ sBondSet S n Sb → f c = 0) →
      γ * ∑ c : sBondSet S n Sb, hs2 (f c.1) ≤ (∑ c : sBondSet S n Sb, ntr (f c.1 * Γ f c.1)).re := by
  intro f hf hf0
  have h1 := hlow f hf
  rw [sum_hs2_formOfData S n hn Sb hSb f] at h1
  have e1 : ∑ c : sBondSet S n Sb, hs2 (f c.1) = ∑ c ∈ Finset.univ.filter (· ∈ sBondSet S n Sb), hs2 (f c) :=
    (Finset.sum_subtype _ (fun c => by simp) (fun c => hs2 (f c))).symm
  have e2 : ∑ c : sBondSet S n Sb, ntr (f c.1 * Γ f c.1) = wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) f (Γ f) := by
    rw [wpair_apply]
    simp only [one_mul]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ sBondSet S n Sb)) (fun c => by simp)
      (fun c => ntr (f c * Γ f c))]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have hc' : c ∉ sBondSet S n Sb := fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [hf0 c hc', zero_mul]
    simp [ntr]
  rw [e1, e2]
  exact h1

end WalkFamilies
end CoreLean

end
