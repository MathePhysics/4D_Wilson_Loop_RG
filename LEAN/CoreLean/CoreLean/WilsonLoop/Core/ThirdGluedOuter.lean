module

public import CoreLean.WilsonLoop.Core.ExplicitChangeField
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# Transfer of the outer family

Core `prop:third-pair` and `prop:membership-chain`(b). The family and its
current have already been obtained by adding the outer excess. We change
the fixed gauge field and apply the fixed real factor of the second link.
Only the bounds on the original segment are used.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {β CJ : ℝ} {j : ℕ} {d ρ₀ ρ₁ m : ℕ → ℝ}
  {U V : Config N (SequenceAverages.N0 S)} {H : Form1 N (SequenceAverages.N0 S)}
  {ε : ℕ → Site (SequenceAverages.N0 S) → ℝ}

/-- The four forms of the outer family over the new field in the gauge of `h₀`. -/
def BaseForms.thirdChanged (U V : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S))
    (h₀ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F : BaseForms N S) :
    BaseForms N S :=
  let A := AdF1 h₀ (movedForm (a0 S) F.A (-H))
  ⟨A, AdF2 h₀ F.K, AdF0 h₀ F.ψ, AdF1 h₀ (changedThirdForm S U V F.K F.ψ F.p), A⟩

/-- Transfer the output of `exists_family_of_isExcessOn` over a fixed real
change of field. For the real centre `U₁` take `V = U₁.gauge h₀⁻¹`. -/
theorem thirdOuterField (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X)
    (hN : 8 < SequenceAverages.N0 S) (hβ : β ∈ Set.Icc 0 1) (hΩ : Ω 0 = Set.univ) (hj : j ≤ S.k)
    (hs₀ : ∀ i ≤ j, Real.sqrt N * (d i * ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hJ : 0 < CJ) (hV : ∀ μ x, V μ x ∈ G.carrier)
    (hH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x ∈ G.lie)
    (hm : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → V μ x = expMul (aC S) H U μ x)
    (hs : FieldChangeSize S Ω j X U H ε)
    (hε : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X → ε i x ≤ m i)
    {h₀ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hh : ∀ x, h₀ x ∈ G.carrier) {W : ℂ → Config N (SequenceAverages.N0 S)}
    {F : ℂ → BaseForms N S}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt X F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal G X (F x))
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions S G β Ω j X d ρ₀ ρ₁ CJ (W z) (current (aC S) hG (W z)) U
        (F z).A (F z).K (F z).ψ (F z).p) :
    let W' := fun z ↦ (W z).gauge h₀
    let F' := fun z ↦ (F z).thirdChanged U V H h₀
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt X F' (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W' x μ y ∈ G.carrier) ∧ FormsReal G X (F' x)) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions S G β Ω j X (fun _ ↦ 1) (fun i ↦ d i * ρ₀ i + 10 * m i)
        (fun i ↦ d i * ρ₁ i + 10 * m i) CJ (W' z) (current (aC S) hG (W' z)) (V.gauge h₀)
        (F' z).A (F' z).K (F' z).ψ (F' z).p := by
  intro W' F'
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hU := (hE 0 hzero).real_mem
  refine ⟨fun y hy ↦ Config.analyticAt_gauge_apply_of_analyticAt (U := W) (u := fun _ ↦ h₀)
    (hW y hy) (fun _ ↦ analyticAt_const), ?_, ?_, ?_⟩
  · intro y hy
    have a := hF y hy
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ExplicitConditions.changeField_analyticAt
      (Az := fun t ↦ (F t).A) (Kz := fun t ↦ (F t).K)
      (ψz := fun t ↦ (F t).ψ) (pz := fun t ↦ (F t).p) (z := y * Complex.I)
      (hE y hy) hΩ hs₁ hs V a.A a.K a.ψ a.p
    have ad (x) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : AnalyticAt ℂ f (y * Complex.I)) :
        AnalyticAt ℂ (fun t ↦ Ad (h₀ x) (f t)) (y * Complex.I) :=
      SFBounds.Ad_analyticAt (W := fun _ ↦ h₀ x) analyticAt_const hf
    exact ⟨fun μ x hx ↦ ad x (a₁ μ x hx), fun μ ν x hn hx ↦ ad x (a₂ μ ν x hn hx),
      fun x hx ↦ ad x (a₃ x hx), fun μ x hx ↦ ad x (a₄ μ x hx), fun μ x hx ↦ ad x (a₁ μ x hx)⟩
  · have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_zero, zero_mul]
      exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    have hnear : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
        a0 S * ‖(F z).A μ x‖ + a0 S * ‖(-H) μ x‖ < 1 / 10 := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦
        eventually_imp_distrib_left.2 fun hb ↦ ?_
      obtain ⟨i, hi, -⟩ := exists_inLayer (S := S) hΩ j x
      have h₁ := (mul_le_mul_of_nonneg_right (WalkFamilies.a0_le_sp (S := S) i)
        (norm_nonneg _)).trans
        (((hE 0 hzero).form_sup i x hi μ hb).trans (hs₁ i hi.le))
      have h₂ := (mul_le_mul_of_nonneg_right (WalkFamilies.a0_le_sp (S := S) i)
        (norm_nonneg _)).trans
        ((hs.near i x hi hb.1 μ x hb (by rw [dist_self]; exact (Lattices.sp_pos S.Lpos i).le)).trans
          (hs.small i x hi hb.1).2)
      refine ((((hF 0 hzero).A μ x hb).continuousAt.norm.const_mul _).add
        continuousAt_const).eventually_lt_const ?_
      simp only [Pi.add_apply, Pi.neg_apply, norm_neg]
      linarith only [h₁, h₂]
    filter_upwards [hr, hx.eventually hnear] with x hreal hsmall
    obtain ⟨hWr,hFr⟩ := hreal
    have hA (μ y) (hy : y ∈ bondsOf (fineSet S X) μ) : (F' x).A μ y ∈ G.lie :=
      G.Ad_mem_lie (hh y) (movedForm_mem_lie hG (a0_pos S) (A := (F x).A) (𝔄 := -H)
        (hFr.A μ y hy) (G.neg_mem_lie (hH μ y hy)) (hsmall μ y hy))
    refine ⟨Config.gauge_mem hWr hh, hA, fun μ ν y hn hy ↦ G.Ad_mem_lie (hh y)
      (hFr.K μ ν y hn hy), fun y hy ↦ G.Ad_mem_lie (hh y) (hFr.ψ y hy), ?_, hA⟩
    intro μ y hy
    have hsc {Z : Matrix (Fin N) (Fin N) ℂ} (hz : Z ∈ G.lie) : (aC S)⁻¹ • Z ∈ G.lie := by
      rw [← Complex.ofReal_inv]
      exact G.smul_mem_lie hz _
    have hD (T : Config N (SequenceAverages.N0 S)) (hT : ∀ μ x, T μ x ∈ G.carrier) :
        Ds2 (aC S) T (F x).K μ y ∈ G.lie := by
      unfold Ds2
      refine hG.sum_mem _ fun ν _ ↦ ?_
      split_ifs with hn
      · exact hsc (hG.sub_mem (G.Ad_mem_lie (WalkFamilies.val_mem_G G hT ⟨y, ν, false⟩)
          (hFr.K ν μ _ hn (plaqIn_swap (hy.2 ν hn).2)))
          (hFr.K ν μ y hn (plaqIn_swap (hy.2 ν hn).1)))
      · exact G.zero_mem_lie
    have h₀' (T : Config N (SequenceAverages.N0 S)) (hT : ∀ μ x, T μ x ∈ G.carrier) :
        D0 (aC S) T (F x).ψ μ y ∈ G.lie :=
      hsc (hG.sub_mem (G.Ad_mem_lie (hT μ y) (hFr.ψ _ hy.1.2)) (hFr.ψ _ hy.1.1))
    exact G.Ad_mem_lie (hh y) (hG.add_mem _ (hG.add_mem _ (hFr.p μ y hy) _
      (hG.sub_mem (hD U hU) (hD V hV))) _ (hG.sub_mem (h₀' U hU) (h₀' V hV)))
  · intro y hy z
    have h := ((hE y hy).changeField_radii hG hGc hX hN hβ.1 hβ.2 hΩ hj hs₀ hs₁ hJ
      hH hV hm hs hε).gauge hGc hh
    rw [← current_gauge_of_mem_carrier _ hG _ hh] at h
    exact h

end CoreLean.WilsonLoop
