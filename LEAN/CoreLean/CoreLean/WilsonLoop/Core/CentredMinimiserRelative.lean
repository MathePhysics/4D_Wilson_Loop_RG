module

public import CoreLean.WilsonLoop.Core.CentredMinimiserComparison
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge

/-!
# The comparison of two minimisers in different gauges

Core, the proof of `prop:third-configuration`: two configurations which are the minimisers of one sequence on one support at their own data, in gauges which differ by a transformation `h = gh₀` at the points of the determining set, are smooth moves
of each other after the transformation.  The size of the move at a site is that of the difference of the data after the transformation, with the decay in the weighted distance.

* `MinimiserConstants.IsMinimalOrbit.exists_relative_centredMinimiser_gauge`: **the comparison in different gauges**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The comparison of two minimisers in different gauges** (Core, `lem:two-moves-comparison` with `lem:minimiser-function`(iv)): the setting is that of `exists_relative_centredMinimiser`, with the centre `Z` at `V₀` and the centre `Z'` at
`V₀^{h̄₀}` for a transformation `h₀` with values in `G`.  Let `V₂` be a move of `V₀` by at most `η`, `54η ≤ ε`, let `g = e^{iλ}` with `‖λ‖ ≤ η`, and `h̄ = (gh₀) ∘ c`.  Let `V₁` be a move of `V₀^{h̄₀}` by at most `ε/9`, with
`V₁ = e^{iY}V₂^{h̄}` on the bonds of the layers in `W`, and `‖Y(c)‖ ≤ κ(x) e^{½δ d(x,c)}`.  Then the minimiser about `Z'` at `V₁` is a smooth move of the transform by `h̄` of the minimiser about `Z` at `V₂`, of the size `Cκ(x)`, with the bound of the currents (`IsCurrentMove`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_centredMinimiser_gauge [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C C₁ C₂ c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 ≤ S.mT → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z Z' : MinimiserCentre G S} {h₀ : Site S.size → G.carrier}, IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε (V₀.gauge (D.cellGauge h₀)) Z' →
      ∃ (H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size) (w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsComparisonMap D W.sites ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (V₀.gauge (D.cellGauge h₀))).extend 1) δ C₁ C₂ (ε / 9)
          (fun b ↦ D.complexAxialMinimiser hG W.sites Z'.data Z'.field Z'.radius Z'.bound (retainedBackgroundMovedData (Z'.data.toLayer D) b)) H w ∧
        ∀ {η : ℝ}, 0 ≤ η → 54 * η ≤ ε → ∀ {V₁ V₂ : ComplexData N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) ((V₀.gauge (D.cellGauge h₀)).toComplex i) (ε / 9) (V₁ i)) →
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V₂ i)) → (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) →
          ∀ {Y : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ}, (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, ‖Y i b‖ ≤ 1 / 16 ∧
            V₁ i b.1 b.2 = expU (Complex.I • Y i b) * V₂.gauge (D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i b.1 b.2) → ∀ {κ : Site S.size → ℝ}, (∀ x ∈ W.sites, 0 ≤ κ x) →
          (∀ x ∈ W.sites, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, ‖Y i b‖ ≤ κ x * Real.exp (δ / 2 * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre b.2))) →
          D.IsCurrentMove hG W.sites ((D.centredMinimiser hG W.sites Z V₂).gauge (D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))) (fun x ↦ C * κ x)
            (DomainSeq.relativeForm S W.sites (H (D.centredRows W.sites Z' (V₂.gauge (D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))))) (H (D.centredRows W.sites Z' V₁))
              (w (D.centredRows W.sites Z' (V₂.gauge (D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))))))
            (fun x ↦ w (D.centredRows W.sites Z' V₁) x * (w (D.centredRows W.sites Z' (V₂.gauge (D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))) x)⁻¹) (D.centredMinimiser hG W.sites Z' V₁) := by
  obtain ⟨δ, C, C₁, C₂, c, ϱ, hδ, hC, hC₁, hC₂, hc, hrel⟩ := hK.exists_relative_centredMinimiser hS
  obtain ⟨c', ϱ', hc', hcov⟩ := hS.exists_centredMinimiser_gauge_eq hK
  refine ⟨δ, C, C₁, C₂, min c c', max ϱ ϱ', hδ, hC, hC₁, hC₂, lt_min hc hc', ?_⟩
  intro S e he R _ D hmT hD hϱ hM hR heM₁ W ε hε hεc V₀ Z Z' h₀ hV₀ hZ hZ'
  obtain ⟨h₁, h₂⟩ := le_min_iff.1 hεc
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨H, w, hmap, hmain⟩ := hrel hmT hD hϱ₁ hM hR W hε h₁ ((isRegularData_gauge_iff hr D W.sites V₀ (D.cellGauge h₀) ε).2 hV₀) hZ'
  refine ⟨H, w, hmap, fun {η} hη hηε {V₁ V₂ g} hV₁ hV₂ hg {Y} hY {κ} hκ hgr ↦ ?_⟩
  obtain ⟨hmv, -, heq⟩ := hcov hmT hD hϱ₂ hM hR W hε h₂ hV₀ hZ hZ' hη (by linarith) hV₂ hg
  exact (hmain (fun i hi ↦ (hmv i hi).mono subset_rfl (by linarith)) hV₁ hY hκ hgr).congr heq fun _ _ ↦ rfl

end CoreLean.WilsonLoop

end
