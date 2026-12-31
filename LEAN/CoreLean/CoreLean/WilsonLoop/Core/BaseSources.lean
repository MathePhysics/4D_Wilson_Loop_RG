module

public import CoreLean.ParamCanonical2
public import CoreLean.WilsonLoop.Core.ResponseBounds
public import CoreLean.WilsonLoop.Core.ResponseIdentity

/-!
# Sources in divergence form at a base

The chart of a base contains the bounds of the propagators, and with them the bounds of the operators `P`, `G'`
on functions in the local Hölder norms (`RetainedDivergenceSourcesClaims`). They give the bound of the second
term of `responseOperator_sub_eq`, the source `DRG'D^*ν`.

## Main statements

* `CoreLean.WilsonLoop.landauLocalHolderNorm_add_le`, `CoreLean.WilsonLoop.landauLocalHolderNorm_sub_le`.
* `CoreLean.WilsonLoop.HasBaseOperators.sources`: the bounds of the sources at a base.
* `CoreLean.WilsonLoop.HasBaseOperators.holder_RsD_Gp_Ds1_le`: the local Hölder norm of `RG'D^*ν`.
* `CoreLean.WilsonLoop.HasBaseOperators.remainder_gradient_le`: the bound of `𝒞DRG'D^*ν`.

## References

* Core, `lem:collar-kernels`, `eq:base-functions`; `lem:collar-response`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {L : ℕ}
  {C : BaseConstants N L} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)}
  {α₁ β γ r : ℝ} {w : WalkLocal.Bp S → ℝ}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

/-- The local Hölder norm of a sum. -/
theorem landauLocalHolderNorm_add_le {ι : Type} [Finite ι] (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 < w y) (β : ℝ) (f g : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    landauLocalHolderNorm V w β (-2) (fun i x ↦ f i x + g i x) ≤
      landauLocalHolderNorm V w β (-2) f + landauLocalHolderNorm V w β (-2) g := by
  choose A H hA hH htot hval hinc using fun y ↦ local_box_envelopes V w hw β (-2) f y
  choose A' H' hA' hH' htot' hval' hinc' using fun y ↦ local_box_envelopes V w hw β (-2) g y
  refine retained_local_holder_norm_le V w (fun y ↦ (hw y).le) β (-2) _ (fun y ↦ A y + A' y)
    (fun y ↦ H y + H' y) _ (fun y ↦ add_nonneg (hA y) (hA' y)) (fun y ↦ add_nonneg (hH y) (hH' y))
    (fun y i x hx ↦ (norm_add_le _ _).trans (add_le_add (hval y i x hx) (hval' y i x hx)))
    (fun y i x x' π hx hx' hne hd hπ ↦ ?_) fun y ↦ ?_
  · have hsplit : Ad (V.hol π) (f i x' + g i x') - (f i x + g i x) =
        (Ad (V.hol π) (f i x') - f i x) + (Ad (V.hol π) (g i x') - g i x) := by
      rw [Ad_add]; abel
    rw [hsplit, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (hinc y i x x' π hx hx' hne hd hπ) (hinc' y i x x' π hx hx' hne hd hπ))
  · have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
    have hs : (SequenceAverages.a0 S * aB S y) ^ (-(-2) : ℝ) * (SequenceAverages.a0 S * aB S y) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add ha]; norm_num
    have hp : 0 < (SequenceAverages.a0 S * aB S y) ^ (-(-2) : ℝ) := Real.rpow_pos_of_pos ha _
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (htot y) (htot' y)) hp.le
    calc w y * (SequenceAverages.a0 S * aB S y) ^ (-(-2) : ℝ) * (A y + A' y + (H y + H' y))
        = (SequenceAverages.a0 S * aB S y) ^ (-(-2) : ℝ) * (w y * (A y + H y) + w y * (A' y + H' y)) := by
          ring
      _ ≤ _ := h₁
      _ = (SequenceAverages.a0 S * aB S y) ^ (-(-2) : ℝ) * (SequenceAverages.a0 S * aB S y) ^ (-2 : ℝ) *
          (landauLocalHolderNorm V w β (-2) f + landauLocalHolderNorm V w β (-2) g) := by ring
      _ = _ := by rw [hs, one_mul]

/-- The local Hölder norm of a difference. -/
theorem landauLocalHolderNorm_sub_le {ι : Type} [Finite ι] (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 < w y) (β : ℝ) (f g : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    landauLocalHolderNorm V w β (-2) (fun i x ↦ f i x - g i x) ≤
      landauLocalHolderNorm V w β (-2) f + landauLocalHolderNorm V w β (-2) g := by
  have hneg : landauLocalHolderNorm V w β (-2) (fun i x ↦ -g i x) = landauLocalHolderNorm V w β (-2) g := by
    have h := landauLocalHolderNorm_smul V w β (-2) (-1) g
    rw [norm_neg, norm_one, one_mul] at h
    rw [← h]
    congr 1
    funext i x
    simp
  have h := landauLocalHolderNorm_add_le V hw β f (fun i x ↦ -g i x)
  rw [hneg] at h
  simpa only [← sub_eq_add_neg] using h

/-- The coefficients of the Hölder bounds of the propagators are nonnegative, since the bounds hold for the
function zero with a positive bound. -/
theorem holder_coefficients_nonneg {V : Config N (SequenceAverages.N0 S)} {B₀ Bβ B'₀ B'β : ℝ} (hβ : 0 ≤ β)
    (h : PhysicalPropagatorBounds hG ΩD U V r β β B₀ Bβ B'₀ B'β) : 0 ≤ Bβ ∧ 0 ≤ B'₀ := by
  obtain ⟨x⟩ : Nonempty (Site (SequenceAverages.N0 S)) := ⟨0⟩
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := ⟨_, rfl⟩
  have hxy : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := by
    rw [hy]; exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (SmallFieldBlocks.fiber_eq S.toDomSeq x x).1 rfl⟩
  have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  constructor
  · have hcut : BlockHolderCutoff S y β (fun _ ↦ 0) 1 0 :=
      ⟨fun _ _ ↦ rfl, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    have h₁ := (h.scalar.outputHolder y y β hβ le_rfl (fun _ ↦ 0) 1 0 zero_le_one le_rfl hcut true 0
      (fun _ ↦ 0) 1 zero_le_one (fun _ ↦ h0) (fun _ _ ↦ rfl) (fun _ ↦ by simp)).1
    have h₂ := (add_nonneg Transports.holderNorm_nonneg (norm_nonneg _)).trans h₁
    have h₃ : 0 < Real.exp (-(r * dB S y y)) * (SequenceAverages.a0 S * aB S y * ((1 + 0) * 1)) := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith only [h₂]) h₃
  · have h₁ := (h.scalar.sourcePointwise y y x hxy true true 0 (fun _ _ ↦ 0) 1 zero_le_one
      (fun _ _ ↦ h0) (fun _ _ ↦ by simp)).2 (fun _ _ _ ↦ rfl) 1 zero_le_one
      (fun ν ↦ (holderNorm_zero_le U β).trans zero_le_one)
    have h₂ := (norm_nonneg _).trans h₁
    have h₃ : 0 < Real.exp (-(r * dB S y y)) * ((1 : ℝ) + 1) := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith only [h₂]) h₃

/-- **The bounds of the sources in divergence form at a base** (Core, `eq:base-functions`): the operators `P`
and `G'` on functions in the local Hölder norms, and the gauge function of a form. -/
theorem HasBaseOperators.sources (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) (hw : landauWeightOfRate (C.P.rate / 8) w) :
    0 ≤ C.P.B_G_holder β ∧ 0 ≤ C.P.B_G_mixed β 0 ∧
    RetainedDivergenceSourcesClaims hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β
      (retainedHolderNeighbourConstant S C.P.rate)
      (retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N))
      (retainedGlobalMixedHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_mixed β 0))
      (retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β)) := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hprop := (hc.propagator β hβ hβ₁).bounds
  obtain ⟨h₁, h₂⟩ := holder_coefficients_nonneg hβ.le hprop
  exact ⟨h₁, h₂, (retained_divergence_sources_of_moved_chart hG ΩD U X hU hc.wideFine hc.radius hc.exponent
    hc.smallPerturbation hc.regularPerturbation C.rate_pos hβ hβ₁ C.coefficient_nonneg h₁ h₂ hc.logRadius
    hc.separation hc.size hc.complex hc.plaquettes hprop w hw).1⟩

/-- **The local Hölder norm of `RG'D^*ν`** is at most a multiple of the values of `ν` (Core,
`eq:base-functions`). -/
theorem HasBaseOperators.holder_RsD_Gp_Ds1_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) (hw : landauWeightOfRate (C.P.rate / 8) w)
    {ν : Form1 N (SequenceAverages.N0 S)} (hν : ∀ μ x, ν μ x ∈ G.lieC) :
    landauLocalHolderNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β (-2) (fun _ : Unit ↦
        RsD S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
          (Gp S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
            (Ds1 (aC S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) ν))) ≤
      4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
          retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
        retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) *
        landauValueNorm w (-3) ν := by
  obtain ⟨hBβ, -, hsrc⟩ := h.sources hU hβ hβ₁ hw
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hV := hc.complex
  obtain ⟨V, hVdef⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) := ⟨_, rfl⟩
  rw [← hVdef] at hsrc hV ⊢
  obtain ⟨EL, hEL⟩ : ∃ t : ℝ, t = retainedHolderNeighbourConstant S C.P.rate := ⟨_, rfl⟩
  obtain ⟨Bg, hBg⟩ : ∃ t : ℝ, t = retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N) := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ t : ℝ, t = retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N)
    (C.P.B_G_holder β) := ⟨_, rfl⟩
  have hB₀ := C.coefficient_nonneg
  have hEL₀ : 0 ≤ EL := by rw [hEL]; unfold retainedHolderNeighbourConstant; positivity
  have hBg₀ : 0 ≤ Bg := by
    rw [hBg]; unfold retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  have hBs₀ : 0 ≤ Bs := by
    rw [hBs]
    unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity
  rw [← hEL, ← hBg, ← hBs] at hsrc ⊢
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Form0 N (SequenceAverages.N0 S), g = fun μ ↦
    Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Dbw (aC S) V μ (ν μ)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ t : ℝ, t = landauValueNorm w (-3) ν := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; exact landauValueNorm_nonneg w (fun y ↦ (hw.1 y).le) (-3) ν
  -- one direction of the divergence
  have hμ : ∀ μ, landauLocalHolderNorm V w β (-2) (fun _ : Unit ↦ g μ) ≤ Bs * M := fun μ ↦ by
    have h₁ := (hsrc.scalar (ν μ) (hν μ)).2.2 μ
    have h₂ : landauValueNorm w (-3) (fun _ : Unit ↦ ν μ) ≤ M := by
      rw [hM]
      exact landauValueNorm_le w (-3) _ fun _ x ↦ RetainedSmallField.le_landauValueNorm w (-3) ν μ x
    rw [hg]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hBs₀)
  obtain ⟨F, hF⟩ : ∃ F : Form0 N (SequenceAverages.N0 S), F =
    Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1 (aC S) V ν) := ⟨_, rfl⟩
  have hsum : F = g 0 + g 1 + g 2 + g 3 := by
    have h₁ : Ds1 (aC S) V ν = ∑ μ, Dbw (aC S) V μ (ν μ) := by
      funext x; rw [Finset.sum_apply]; rfl
    rw [hF, h₁, map_sum, Fin.sum_univ_four, hg]
  have hFn : landauLocalHolderNorm V w β (-2) (fun _ : Unit ↦ F) ≤ 4 * Bs * M := by
    have h₁ := landauLocalHolderNorm_add_le V hw.1 β (fun _ : Unit ↦ g 0) (fun _ : Unit ↦ g 1)
    have h₂ := landauLocalHolderNorm_add_le V hw.1 β (fun _ : Unit ↦ g 0 + g 1) (fun _ : Unit ↦ g 2)
    have h₃ := landauLocalHolderNorm_add_le V hw.1 β (fun _ : Unit ↦ g 0 + g 1 + g 2) (fun _ : Unit ↦ g 3)
    rw [hsum]
    refine h₃.trans ((add_le_add (h₂.trans (add_le_add h₁ le_rfl)) le_rfl).trans ?_)
    linarith only [hμ 0, hμ 1, hμ 2, hμ 3]
  -- the projection
  have hFsupp : piF0 hG (S.ef ⁻¹' ΩD) F = F := by
    rw [hF]; exact (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) (fun _ ↦ True) logM _).1
  have hFlie : ∀ x, F x ∈ G.lieC := fun x ↦ by
    have h₁ := QLieC.piF0_mem hG (S.ef ⁻¹' ΩD) F x
    rwa [hFsupp] at h₁
  have hFv : landauValueNorm w (-2) (fun _ : Unit ↦ F) ≤ 4 * Bs * M := by
    refine landauValueNorm_le w (-2) _ fun i x ↦ (le_trans (le_of_eq ?_)
      (value_le_landauLocalHolderNorm V hw.1 β (fun _ : Unit ↦ F) i x)).trans hFn
    norm_num [Real.rpow_two]
  have hP := (hsrc.scalar F hFlie).1.trans (mul_le_mul_of_nonneg_left hFv (by positivity))
  have hR : RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F =
      fun x ↦ F x - PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F x := by
    funext x
    change piF0 hG (S.ef ⁻¹' ΩD) F x - _ = _
    rw [hFsupp]
    rfl
  rw [← hF, hR, ← hM]
  refine (landauLocalHolderNorm_sub_le V hw.1 β (fun _ : Unit ↦ F)
    (fun _ : Unit ↦ PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F)).trans ?_
  linarith only [hFn, hP]

/-- **The bound of the divergence term** `𝒞DRG'D^*ν` of `responseOperator_sub_eq`: it is at most a multiple of
the values of `ν`, in every weight of a rate `r ≤ θ/2`. -/
theorem HasBaseOperators.remainder_gradient_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) (hr₀ : 0 ≤ r) (hr : r ≤ C.θ / 2)
    (hw : landauWeightOfRate r w) {ν : Form1 N (SequenceAverages.N0 S)} (hν : ∀ μ x, ν μ x ∈ G.lieC) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β
        (responseRemainder hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J
          (D0 (aC S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
            (RsD S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
              (Gp S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
                (Ds1 (aC S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) ν))))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) *
        (4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
            retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
          retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) *
          landauValueNorm w (-3) ν) := by
  have hw' : landauWeightOfRate (C.P.rate / 8) w :=
    WalkFamilies.weight_rate_mono (by linarith only [hr, C.θ_le, C.rate_pos]) hw
  have h₁ := h.holder_RsD_Gp_Ds1_le hU hβ hβ₁ hw' hν
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Form0 N (SequenceAverages.N0 S), ψ =
    RsD S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
      (Gp S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD)
        (Ds1 (aC S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) ν)) := ⟨_, rfl⟩
  rw [← hψ] at h₁ ⊢
  have h₂ := h.remainder_le hr₀ hr hw 0 ψ 0
  have h₃ : landauDivergenceCurrent (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 0 ψ 0 =
      D0 (aC S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) ψ := by
    unfold landauDivergenceCurrent
    rw [add_zero]
    funext μ x
    simp [Ds2, Dbw, Ad]
  rw [h₃] at h₂
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₄ : landauLocalHolderNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β (-2)
      (fun i : Fin 4 × Fin 4 ↦ (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) = 0 := by
    have h₅ := landauLocalHolderNorm_smul (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β (-2) 0
      (fun i : Fin 4 × Fin 4 ↦ (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2)
    rw [norm_zero, zero_mul] at h₅
    rw [← h₅]
    congr 1
    funext i x
    simp
  have h₆ : landauValueNorm w (-3) (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
    landauValueNorm_le w (-3) _ fun i x ↦ by simp
  unfold retainedDivergenceOperatorSourceNorm
  rw [h₄]
  linarith only [h₁, h₆]

end CoreLean.WilsonLoop
