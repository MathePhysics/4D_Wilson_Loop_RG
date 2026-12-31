module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.MinimiserBase

/-!
# A transform of a minimiser as a base of a pair

Core, `def:chain-base`(iii), `lem:frame-base`: the third configuration of a chain is a minimiser of the sequence of a label.  Up to a transformation near a real one it is, on a smaller support, a base over the gauge field `U` for a finer sequence whose minimal configuration is `U`.

## Main statements

* `HasSupportMovedMinimiser.exists_isMinimiserBase_of_gauge`: **a transform of a minimiser is a base**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **A transform of a minimiser is a base of a pair** (Core, `lem:frame-base`(ii), `def:chain-base`(iii)): there are `c > 0`, `A ≥ 1` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `D'` be a sequence with `Ω'_j ⊆ Ω_j`
and a support `T'` in the support `T` of `D`.  Let `U` be the transform by `u` of the minimal configuration of `D'` at the data `V₀`, let `C` be the minimiser of `D` at complex data at the distance `η` from the data of its centre `Z`, and let `h` have its values in `G`, such that the averages of the field of `Z` are
a move of `V₀^h` by at most `η'`.  If `W = C^{w⁻¹}` on `X` with `w = e^{iλ}q`, `‖λ‖ ≤ η`, and `q(x)u(x) = h(c(x))` for the point `c(x)` of the block of `x`, then `W` is a base over `U` on `X` with the distance `A(η + η')`. -/
theorem HasSupportMovedMinimiser.exists_isMinimiserBase_of_gauge [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂) (T' : D'.Support K.eM₁ heM₁ K.R₂), T'.sites ⊆ T.sites → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₁ V₀ : Data G S} {Z Z₀ : MinimiserCentre G S}, IsRegularData hr D T.sites V₁ ε → D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε V₁ Z → IsRegularData hr D' T'.sites V₀ ε → D'.IsCentreAt hr hG T'.sites K.a₀v K.a₁v Kd ε V₀ Z₀ →
      ∀ {η η' : ℝ}, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε → ∀ {h : Site S.size → G.carrier}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi T'.sites) ((V₀.gauge (D'.cellGauge h)).toComplex i) η' (S.complexAverages Z.field.toConfig i)) →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (V₁.toComplex i) η (V i)) →
      -- the gauge field, the configuration and its transformation
      ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size} {u q : Site S.size → G.carrier} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ l ≤ j, Λ l ⊆ D'.Ω l) → X ⊆ T'.sites →
      EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) → EqOnBondsIn X (D.centredMinimiser hG T.sites Z V) (W.gauge w) → (∀ x ∈ X, q x * u x = h (bc D'.toDomSeq x)) →
      (∀ x ∈ X, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ w x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) → ∀ {ϱ' : ℝ}, ϱ' ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → K.IsMinimiserBase hr hG Kd S ϱ' ε (A * (η + η')) j Λ X U W := by
  obtain ⟨c₁, A₂, ϱ₁, hc₁, hA₂, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  obtain ⟨c₂, ϱ₂, hc₂, hcov⟩ := hS.exists_centredMinimiser_gauge_eq hK
  refine ⟨min c₁ c₂, 6 * A₂, max ϱ₁ ϱ₂, lt_min hc₁ hc₂, by linarith only [hA₂], ?_⟩
  intro S hmT e he R _ D e' he' R' _ D' hD hϱD hM hR hD' hϱ hM' hR' heM₁ T T' hTT hΩ ε hε hεc V₁ V₀ Z Z₀ hV₁ hZ hV₀ hZ₀ η η' hη hη' hAη h hmove V hV j Λ X U W u q w hΛ hX hU hW hq hw ϱ' hϱ'
  simp only [le_min_iff, max_le_iff] at hεc hϱD hϱ
  have hs : 0 ≤ A₂ * (η + η') := mul_nonneg (zero_le_one.trans hA₂) (add_nonneg hη hη')
  have hηA : η ≤ 6 * A₂ * (η + η') := by
    have h₁ := le_mul_of_one_le_left (add_nonneg hη hη') hA₂
    rw [mul_assoc]
    linarith only [h₁, hs, hη']
  -- the centre at the transformed data
  obtain ⟨V₀', hV₀'⟩ : ∃ V' : Data G S, V' = V₀.gauge (D'.cellGauge h) := ⟨_, rfl⟩
  have hback : V₀'.gauge (D'.cellGauge fun x ↦ (h x)⁻¹) = V₀ := by
    rw [hV₀', Data.gauge_gauge]
    convert Data.gauge_one V₀ using 2
    funext x
    exact inv_mul_cancel _
  have hreg' : IsRegularData hr D' T'.sites V₀' ε := hV₀' ▸ (isRegularData_gauge_iff hr _ _ _ _ _).2 hV₀
  obtain ⟨Z', hZ'⟩ := DomainSeq.exists_isCentreAt (D := D') (hr := hr) (hG := hG) (W := T'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V₀'
  -- the minimiser on the smaller support, and its transform by `h⁻¹`
  obtain ⟨r₁, -, r₃⟩ := hres hmT hD hϱD.1 hM hR hD' hϱ.1 hM' hR' T T' hTT hΩ hε hεc.1 hV₁ hZ hreg' hZ' hη hη' (by linarith only [hAη, hs]) (hV₀' ▸ hmove) hV
  obtain ⟨q₁, -, q₃⟩ := hcov hmT hD' hϱ.2 hM' hR' T' (h₀ := fun x ↦ (h x)⁻¹) (Z' := Z₀) hε hεc.2 hreg' hZ' (by rwa [hback]) (η := A₂ * (η + η')) hs (by linarith only [hAη]) r₁ (g := fun _ ↦ 1) fun _ ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero], by rw [smul_zero, expU_zero]⟩
  rw [hback] at q₁
  -- the transformation near one
  choose! l hl using hw
  have hAd (x) (hx : x ∈ X) : ‖Ad ((q x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ (-l x)‖ ≤ 6 * A₂ * (η + η') := by
    rw [← Subgroup.coe_inv, show ‖Ad ((q x)⁻¹ : G.carrier).1 (-l x)‖ = ‖-l x‖ from RelativeAverage.norm_AdL_apply (G.unitary _ ((q x)⁻¹).2) _, norm_neg]
    exact (hl x hx).2.1.trans hηA
  refine ⟨e', he', R', inferInstance, D', heM₁, T', Z₀, (S.complexAverages (D.centredMinimiser hG T.sites Z V)).gauge (D'.cellGauge fun x ↦ (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (((h x)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)), fun x ↦ if x ∈ X then expU (Complex.I • Ad ((q x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ (-l x)) else 1, u, ⟨hD', hR', hM', hϱ'⟩, hΛ, hX, hZ₀.data_eq ▸ hV₀, hZ₀.data_eq ▸ hZ₀, fun i hi ↦ ?_, fun x ↦ ?_, hU, fun b hb ↦ ?_⟩
  · rw [hZ₀.data_eq, mul_assoc]
    exact q₁ i hi
  · beta_reduce
    split_ifs with hx
    · exact ⟨_, by rw [← Subgroup.coe_inv]; exact G.Ad_mem_lieC_of_mem_carrier ((q x)⁻¹).2 ((G.lieCSubmodule hG).neg_mem (hl x hx).1), hAd x hx, rfl⟩
    · exact ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; linarith only [hs], by rw [smul_zero, expU_zero]⟩
  · -- the equation for the base
    have hb' := bondsIn_mono hX hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    have h₁ := q₃ b hb'
    have h₂ := r₃ b hb'
    have h₃ := hW b hb
    have key (x) (hx : x ∈ X) : expU (Complex.I • Ad ((q x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ (-l x)) * (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = (w x)⁻¹ * (h (bc D'.toDomSeq x) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
      rw [← Ad_smul, RelativeAverage.expU_Ad, smul_neg, RetainedSmallField.expU_neg, (hl x hx).2.2, ← hq x hx, Subgroup.coe_mul]
      group
    simp only [Config.gauge] at h₁ h₃ ⊢
    rw [ite_eq_left hx, ite_eq_left hy, key _ hx, key _ hy, h₁, ← h₂, h₃]
    simp only [DomainSeq.cellGauge, Subgroup.coe_inv, one_mul]
    group

end CoreLean.WilsonLoop

end
