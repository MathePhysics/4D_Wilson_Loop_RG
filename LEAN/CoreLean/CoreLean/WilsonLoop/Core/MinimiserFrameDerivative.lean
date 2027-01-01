module

public import CoreLean.RetainedPairGeometry
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.MoveGaugeFunction

/-!
# The derivative in the frame of a base, for a curve of configurations

Let `c_σ` be a curve of configurations whose derivative at `σ = 0` is that of the gauged minimiser
along data with the derivative `𝔡`, and let `V₁` be a configuration which equals `c_0^g` on the bonds
of the Dirichlet domain.  Then the derivative of `c_σ^g` is `ia₀(H₁d - D_{V₁}κ)V₁`, with the lift at
the pair of `V₁` and `d = Ad_g𝔡` on the bonds of the layers in the domain (Core,
`lem:complex-minimisers`, `eq:flow-derivative`).

## Main statements

* `CoreLean.RetainedVariational.isInteriorBond_of_notMem`: the bonds off the boundary of the domain.
* `CoreLean.RetainedVariational.current_gauge_of_eqOn`: the current of `V₁` there.
* `CoreLean.RetainedVariational.hasDerivAt_frame`: the derivative, with the properties of the gauge
  function `κ`.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  BlockFormDirichlet LatticePaths RetainedSmallField
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A bond of the Dirichlet domain off its boundary lies in plaquettes of the domain only. -/
theorem isInteriorBond_of_notMem {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ) (hb : (μ, x) ∉ retainedContinuationBoundary Ω) :
    IsInteriorBond S (S.ef ⁻¹' Ω) μ x := by
  have key (ν : Fin 4) (hν : ν ≠ μ) (y : Site (SequenceAverages.N0 S))
      (hy : (μ, x) ∈ supportPlaquetteLinks S μ ν y) : PlaqIn (S.ef ⁻¹' Ω) μ ν y := by
    by_contra h
    exact hb ⟨hx, μ, ν, hν.symm, y, hy, h⟩
  refine ⟨hx, fun ν hν ↦ ⟨key ν hν x ?_, key ν hν _ ?_⟩⟩
  · simp only [supportPlaquetteLinks, Finset.mem_insert, true_or]
  · simp only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton, sub_add_cancel,
      true_or, or_true]

/-- **The current of a transformed configuration off the boundary of the domain** (Core,
`eq:current-covariance`). -/
theorem current_gauge_of_eqOn [NeZero N] {V V₁ : Config N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → (Mat)ˣ} (hu : ∀ x, u x ∈ G.complexified)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → V₁ i x = (V.gauge u) i x) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ)
    (hb : (μ, x) ∉ retainedContinuationBoundary Ω) :
    current (aC S) hG V₁ μ x = Ad (u x) (current (aC S) hG V μ x) := by
  rw [WilsonLoop.current_congr_interior hG (W := S.ef ⁻¹' Ω) hV (isInteriorBond_of_notMem hx hb),
    current_gauge (aC S) hG V hu]
  rfl

/-- **The derivative of a curve of configurations in the frame of a base** (Core,
`eq:flow-derivative`), with the gauge function `κ(A, g, K)` at the lift `K = H₁d`.  If the move, the
frame `g` and the data `d` are real, then `K` has values in `𝔤`. -/
theorem hasDerivAt_frame [NeZero N] {F V₁ : Config N (SequenceAverages.N0 S)}
    {A J₁ : Form1 N (SequenceAverages.N0 S)} {g : Site (SequenceAverages.N0 S) → (Mat)ˣ} {C : ℝ}
    (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hC : 0 ≤ C)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hcharts : HasMoveCharts G S F A C)
    (hops : HasMoveOperators hG Ω F A) (hg : ∀ x, g x ∈ G.complexified)
    (hg₃ : ∀ x (Y : Mat), ‖Ad (g x) Y‖ ≤ 3 * ‖Y‖ ∧ ‖Ad (g x)⁻¹ Y‖ ≤ 3 * ‖Y‖)
    (hcov : LiftCovHyp hG (AverageHolo.moveC F (aC S • A))
      (fun x ↦ g x * gaugedTransform S F (aC S • A) x) Ω)
    (hchart : SFCov.ChartBoth S (AverageHolo.moveC F (aC S • A))
      fun x ↦ g x * gaugedTransform S F (aC S • A) x)
    (hpair₁ : RetainedContinuationPairData hG Ω V₁ J₁)
    (hV₁ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i →
      V₁ i x = ((gaugedConfig S F (aC S • A)).gauge g) i x)
    (hJ₁ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → (i, x) ∉ retainedContinuationBoundary Ω →
      J₁ i x = current (aC S) hG V₁ i x)
    {D d : LBond S → Mat} (hd : ∀ c ∈ retainedLayerBonds S Ω, d c = Ad (SFCov.uC S g c) (D c))
    {c : ℂ → Config N (SequenceAverages.N0 S)}
    (hc : ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ, HasDerivAt (fun σ ↦ (c σ μ x : Mat))
      (configDeriv hG Ω F (aC S • A) D μ x) 0)
    {κ : Site (SequenceAverages.N0 S) → Mat}
    (hκ : κ = moveGaugeFunction S F A g (dirichletH1 hG Ω V₁ J₁ d)) :
    (∀ x, κ x ∈ G.lieC) ∧
      (∀ p : BPt S, p.val.1 = 0 → ∀ x, S.ef x ∈ S.Δy p.val → κ x = 0) ∧
      (∀ (p : BPt S) (m : ℝ), 0 ≤ m →
        (∀ μ y, S.ef y ∈ S.Δy p.val → S.ef (y + unit _ μ) ∈ S.Δy p.val →
          ‖dirichletH1 hG Ω V₁ J₁ d μ y‖ ≤ m) →
        ∀ x, S.ef x ∈ S.Δy p.val → ‖κ x‖ ≤ 36 * C * (sp S.L S.k p.val.1 * m)) ∧
      (IsRealMove hG Ω F A → (∀ x, g x ∈ G.carrier) →
        (∀ c ∈ retainedLayerBonds S Ω, d c ∈ G.lie) →
        ∀ μ x, dirichletH1 hG Ω V₁ J₁ d μ x ∈ G.lie) ∧
      ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ,
        HasDerivAt (fun σ ↦ (((c σ).gauge g) μ x : Mat))
          ((Complex.I * aC S) • (dirichletH1 hG Ω V₁ J₁ d μ x - D0 (aC S) V₁ κ μ x) *
            (V₁ μ x : Mat)) 0 := by
  have hwmem := hcharts.mem hA
  have hVu (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i) :
      V₁ i x = ((AverageHolo.moveC F (aC S • A)).gauge
        fun x ↦ g x * gaugedTransform S F (aC S • A) x) i x := by
    rw [hV₁ i x hx]
    simp only [gaugedConfig, Config.gauge, mul_inv_rev, mul_assoc]
  -- the lift reads its data on the bonds of the layers in the domain
  have hlift : dirichletH1 hG Ω V₁ J₁ d =
      AdF1 (fun x ↦ g x * gaugedTransform S F (aC S • A) x) (movedLift hG Ω F (aC S • A) D) := by
    refine Eq.trans ?_ (dirichletH1_frame hΩ hm hRM hcov hchart hops.pairData hpair₁ hV₁
      (fun i x hx hb ↦ (hJ₁ i x hx hb).trans (current_gauge_of_eqOn
        (fun x ↦ G.complexified.mul_mem (hg x) (hwmem x)) hVu hx hb)) D)
    have hr : retainedLayerRestrictL Ω d =
        retainedLayerRestrictL Ω fun c ↦ Ad (SFCov.uC S g c) (D c) :=
      funext fun c ↦ hd c.1 c.2
    rw [← dirichletH1_extend_restrict hG V₁ J₁ d, hr, dirichletH1_extend_restrict]
  have hliftmem (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      movedLift hG Ω F (aC S • A) D μ x ∈ G.lieC := by
    have h (f : Form1 N (SequenceAverages.N0 S)) :
        dirichletG1 hG Ω (AverageHolo.moveC F (aC S • A))
          (domainCurrent hG Ω (AverageHolo.moveC F (aC S • A))) f μ x ∈ G.lieC := by
      have e := CompressedInverse.P_cinv (P := piF1 hG (S.ef ⁻¹' Ω))
        (T := dirichletG1Operator hG Ω (AverageHolo.moveC F (aC S • A))
          (domainCurrent hG Ω (AverageHolo.moveC F (aC S • A)))) (piF1_idem hG (S.ef ⁻¹' Ω)) f
      have e' : dirichletG1 hG Ω (AverageHolo.moveC F (aC S • A))
          (domainCurrent hG Ω (AverageHolo.moveC F (aC S • A))) f = piF1 hG (S.ef ⁻¹' Ω)
          (dirichletG1 hG Ω (AverageHolo.moveC F (aC S • A))
            (domainCurrent hG Ω (AverageHolo.moveC F (aC S • A))) f) := e.symm
      rw [e']
      exact QLieC.piF1_mem hG _ _ μ x
    exact h _
  obtain rfl : κ = frameKappa hG Ω F (aC S • A) g D := by
    rw [hκ]
    exact funext fun x ↦ (frameKappa_eq_moveGaugeFunction (U := F) (A := A) hlift x).symm
  refine ⟨fun x ↦ ?_, fun p hp x hx ↦ frameKappa_eq_zero hcharts p hp hx,
    fun p m hm₀ hH x hx ↦ ?_, fun hreal hgr hdr μ x ↦ ?_, fun μ x hx ↦ ?_⟩
  · exact GaugeGroup.Ad_mem_lieC hG (hg x) (GaugeGroup.Ad_mem_lieC hG (hwmem x)
      (hcharts.deriv_mem hA _ hliftmem x))
  · refine (norm_frameKappa_le hC (by norm_num : (0 : ℝ) ≤ 3) hcharts hg₃ hlift p hm₀ hH
      hx).trans_eq ?_
    ring
  · have hD : ∀ c ∈ retainedLayerBonds S Ω, D c ∈ G.lie := by
      intro c hc'
      have h₁ : D c = Ad (SFCov.uC S g c)⁻¹ (d c) := by rw [hd c hc', Ad_inv_Ad]
      rw [h₁]
      exact GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hgr _)) (hdr c hc')
    have h₂ := GaugeGroup.Ad_mem_lie (hgr x) (hreal.lift_mem D hD μ x)
    rw [hlift]
    simp only [AdF1, gaugedLift, Ad_mul] at h₂ ⊢
    exact h₂
  · rw [← gauge_configDeriv hV₁ hlift hx]
    exact ((hc μ x hx).const_mul (g x : Mat)).mul_const (((g (x + unit _ μ))⁻¹ : (Mat)ˣ) : Mat)

end CoreLean.RetainedVariational
