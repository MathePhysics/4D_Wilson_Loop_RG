module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRelative
public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict

/-!
# The comparison of two minimisers of different sequences

Core, the proof of `prop:third-configuration`: the second and the third configuration of a chain are minimisers of different sequences of domains on different supports.  On a support in both, and for a sequence whose domains lie in those of both, each
of them is the minimiser of this one sequence at its own averages.  So they are smooth moves of each other there, after a gauge transformation, with a size at a site which is that of the difference of the averages with decay.

* `MinimiserConstants.IsMinimalOrbit.exists_relative_of_common`: **the comparison on a common sequence**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The comparison on a common sequence** (Core, the proof of `prop:third-configuration`, with `lem:minimiser-function`(ii), (iv) and `lem:two-moves-comparison`): there are `δ > 0`, `C`, `C₁`, `C₂ ≥ 0`, `A ≥ 1`, `c > 0` and `ϱ`, depending on
the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `D₁`, `D₂` and `D'` be sequences which fit these numbers, `Ω'_j` in the domains of `D₁` and of `D₂`, with supports `W' ⊆ W₁ ∩ W₂`.  Let `Z₁` and `Z₂`
be the centres at data `V₁₀` and `V₂₀`, let `V'` be data on `W'` and `Z'` the centre of `D'` at `V'^{h̄₀}`, all regular with the constant `ε ≤ c`, where `h₀` has its values in `G`.  Let the averages of the field of `Z₁` be a move of `V'^{h̄₀}`, and
those of the field of `Z₂` a move of `V'`, by at most `η'`.  Let `U₁` and `U₂` be the minimisers of `D₁` about `Z₁` at `V₁` and of `D₂` about `Z₂` at `V₂`, for moves of `V₁₀` and `V₂₀` by at most `η`, `A(η + η') ≤ ε`, and `g = e^{iλ}` with
`‖λ‖ ≤ η`.  If the averages of `U₁` are `e^{iY}` times those of `U₂` transformed by `h̄ = (gh₀) ∘ c'` on the bonds of the layers of `D'` in `W'`, with `‖Y(c)‖ ≤ κ(x) e^{½δ d'(x,c)}`, then `U₁` is on `W'` a smooth move with the bound of the currents (`IsCurrentMove`) of `U₂^{h̄}` of the
size `Cκ(x)`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_of_common [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C C₁ C₂ c A ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] {D₁ : DomainSeq S e₁ he₁ R₁} {e₂ : ℕ} {he₂ : e₂ ≤ S.mT} {R₂ : ℕ} [NeZero R₂]
      {D₂ : DomainSeq S e₂ he₂ R₂} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}, K.Fits D₁ → ϱ ≤ ((R₁ * S.L ^ e₁ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₁ → 27 ≤ R₁ →
      K.Fits D₂ → ϱ ≤ ((R₂ * S.L ^ e₂ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₂ → 27 ≤ R₂ → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W₁ : D₁.Support K.eM₁ heM₁ K.R₂) (W₂ : D₂.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W₁.sites → W'.sites ⊆ W₂.sites → (∀ j, D'.Ω j ⊆ D₁.Ω j) → (∀ j, D'.Ω j ⊆ D₂.Ω j) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₁₀ V₂₀ V' : Data G S} {Z₁ Z₂ Z' : MinimiserCentre G S} {h₀ : Site S.size → G.carrier}, IsRegularData hr D₁ W₁.sites V₁₀ ε → D₁.IsCentreAt hr hG W₁.sites K.a₀v K.a₁v Kd ε V₁₀ Z₁ →
      IsRegularData hr D₂ W₂.sites V₂₀ ε → D₂.IsCentreAt hr hG W₂.sites K.a₀v K.a₁v Kd ε V₂₀ Z₂ → IsRegularData hr D' W'.sites V' ε → D'.IsCentreAt hr hG W'.sites K.a₀v K.a₁v Kd ε (V'.gauge (D'.cellGauge h₀)) Z' →
      ∃ (H : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size) (w : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsComparisonMap D' W'.sites ((axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (V'.gauge (D'.cellGauge h₀))).extend 1) δ C₁ C₂ (ε / 9)
          (fun b ↦ D'.complexAxialMinimiser hG W'.sites Z'.data Z'.field Z'.radius Z'.bound (retainedBackgroundMovedData (Z'.data.toLayer D') b)) H w ∧
        ∀ {η η' : ℝ}, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε →
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) ((V'.gauge (D'.cellGauge h₀)).toComplex i) η' (S.complexAverages Z₁.field.toConfig i)) →
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V'.toComplex i) η' (S.complexAverages Z₂.field.toConfig i)) → ∀ {V₁ V₂ : ComplexData N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D₁.layerBonds i hi ∩ S.bondsWithin i hi W₁.sites) (V₁₀.toComplex i) η (V₁ i)) →
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D₂.layerBonds i hi ∩ S.bondsWithin i hi W₂.sites) (V₂₀.toComplex i) η (V₂ i)) → (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) →
          ∀ {Y : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ}, (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, ‖Y i b‖ ≤ 1 / 16 ∧
            S.complexAverages (D₁.centredMinimiser hG W₁.sites Z₁ V₁) i b.1 b.2 =
              expU (Complex.I • Y i b) * (S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ V₂)).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i b.1 b.2) →
          ∀ {κ : Site S.size → ℝ}, (∀ x ∈ W'.sites, 0 ≤ κ x) →
          (∀ x ∈ W'.sites, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, ‖Y i b‖ ≤ κ x * Real.exp (δ / 2 * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells i hi).centre b.2))) →
          D'.IsCurrentMove hG W'.sites ((D₂.centredMinimiser hG W₂.sites Z₂ V₂).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))) (fun x ↦ C * κ x)
            (DomainSeq.relativeForm S W'.sites
              (H (D'.centredRows W'.sites Z' ((S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ V₂)).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))))
              (H (D'.centredRows W'.sites Z' (S.complexAverages (D₁.centredMinimiser hG W₁.sites Z₁ V₁))))
              (w (D'.centredRows W'.sites Z' ((S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ V₂)).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))))))
            (fun x ↦ w (D'.centredRows W'.sites Z' (S.complexAverages (D₁.centredMinimiser hG W₁.sites Z₁ V₁))) x *
              (w (D'.centredRows W'.sites Z' ((S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ V₂)).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))) x)⁻¹)
            (D₁.centredMinimiser hG W₁.sites Z₁ V₁) := by
  obtain ⟨δ, C, C₁, C₂, c, ϱ, hδ, hC, hC₁, hC₂, hc, hrel⟩ := hK.exists_relative_centredMinimiser_gauge hS
  obtain ⟨c', A, ϱ', hc', hA, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  refine ⟨δ, C, C₁, C₂, min c c', 54 * A, max ϱ ϱ', hδ, hC, hC₁, hC₂, lt_min hc hc', by linarith, ?_⟩
  intro S hmT e₁ he₁ R₁ _ D₁ e₂ he₂ R₂ _ D₂ e' he' R' _ D' hD₁ hϱ₁ hM₁ hR₁ hD₂ hϱ₂ hM₂ hR₂ hD' hϱ' hM' hR' heM₁ W₁ W₂ W' hW₁ hW₂ hΩ₁ hΩ₂ ε hε hεc V₁₀ V₂₀ V' Z₁ Z₂ Z' h₀ hV₁₀ hZ₁ hV₂₀ hZ₂ hV' hZ'
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.1 hεc
  obtain ⟨Z'', hZ''⟩ := D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V'
  obtain ⟨H, w, hmap, hmain⟩ := hrel hmT hD' ((le_max_left _ _).trans hϱ') hM' hR' W' hε hc₁ hV' hZ'' hZ'
  refine ⟨H, w, hmap, fun {η η'} hη hη' hAη hη₁ hη₂ {V₁ V₂ g} hV₁ hV₂ hg {Y} hY {κ} hκ hgr ↦ ?_⟩
  have hs : 0 ≤ η + η' := by linarith
  have hAs : η ≤ A * (η + η') := by nlinarith only [mul_nonneg (sub_nonneg.2 hA) hs, hη']
  have hA₀ : 0 ≤ A * (η + η') := by linarith
  have hreg' := (isRegularData_gauge_iff hr D' W'.sites V' (D'.cellGauge h₀) ε).2 hV'
  obtain ⟨m₁, -, q₁⟩ := hres hmT hD₁ ((le_max_right _ _).trans hϱ₁) hM₁ hR₁ hD' ((le_max_right _ _).trans hϱ') hM' hR' W₁ W' hW₁ hΩ₁ hε hc₂ hV₁₀ hZ₁ hreg' hZ' hη hη' (by linarith) hη₁ hV₁
  obtain ⟨m₂, -, q₂⟩ := hres hmT hD₂ ((le_max_right _ _).trans hϱ₂) hM₂ hR₂ hD' ((le_max_right _ _).trans hϱ') hM' hR' W₂ W' hW₂ hΩ₂ hε hc₂ hV₂₀ hZ₂ hV' hZ'' hη hη' (by linarith) hη₂ hV₂
  refine (hmain hA₀ (by linarith) (fun i hi ↦ (m₁ i hi).mono subset_rfl (by linarith)) m₂ (fun x ↦ ?_) hY hκ hgr).congr (fun b hb ↦ ?_) fun b hb ↦ (q₁ b hb).symm
  · obtain ⟨l, hl, hln, e⟩ := hg x
    exact ⟨l, hl, hln.trans hAs, e⟩
  · rw [Config.gauge, Config.gauge, q₂ b hb]

end CoreLean.WilsonLoop

end
