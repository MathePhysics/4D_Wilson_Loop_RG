module

public import CoreLean.WilsonLoop.Core.ThirdBase
public import CoreLean.WilsonLoop.Core.BaseOfMinimiser

/-!
# The third configuration as a formed base

Core, `def:chain-base`(iii) and `lem:frame-base`, outside the second zone.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

open SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- The third configuration as a base in every finer setting
(`def:chain-base`(iii), `lem:frame-base`). -/
theorem HasSupportMovedMinimiser.exists_isFormedBase_of_relative [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂) (T' : D'.Support K.eM₁ heM₁ K.R₂), T'.sites ⊆ T.sites → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₁ V₀ : Data G S} {Z Z₀ : MinimiserCentre G S}, IsRegularData hr D T.sites V₁ ε → D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε V₁ Z → IsRegularData hr D' T'.sites V₀ ε → D'.IsCentreAt hr hG T'.sites K.a₀v K.a₁v Kd ε V₀ Z₀ →
      ∀ {η η' : ℝ}, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε → ∀ {h : Site S.size → G.carrier}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi T'.sites) ((V₀.gauge (D'.cellGauge h)).toComplex i) η' (S.complexAverages Z.field.toConfig i)) →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (V₁.toComplex i) η (V i)) →
      -- the gauge field, the configuration and its transformation
      ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size} {u q : Site S.size → G.carrier} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ l ≤ j, Λ l ⊆ D'.Ω l) → X ⊆ T'.sites →
      EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) → EqOnBondsIn X (D.centredMinimiser hG T.sites Z V) (W.gauge w) → (∀ x ∈ X, q x * u x = h (bc D'.toDomSeq x)) →
      (∀ x ∈ X, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ w x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      ∀ {nb : BaseNumbers}, nb.Kd = Kd → nb.ε = ε → nb.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
      A * (η + η') ≤ nb.η →
      ∀ {a b f P Q M : ℕ} {ha : a ≤ S.mT} {hb : b ≤ S.mT} {hf : f ≤ S.mT}
        [NeZero M] {𝔖₂ : LocalisedSetting ha P hb Q} {E : DomainSeq S f hf M}
        {B : Form1 N S.size} {W₂ : Config N S.size} {τ m d : ℝ},
      IsGField G U → IsBaseRep 𝔖₂ hG nb.βd τ U B W₂ →
      E.IsThirdComparison hG X W₂ (D.centredMinimiser hG T.sites Z V) w m d →
      X ⊆ 𝔖₂.Y → (∀ l ≤ j, Λ l ∩ X ⊆ E.Ω l) → (∀ l ≤ j, Λ l ∩ X ⊆ 𝔖₂.D'.Ω l) →
      S.L ≤ P * S.L ^ a → 4 * S.L ≤ M * S.L ^ f →
      0 ≤ τ → 0 ≤ m → d ≤ 1 / 32 →
      let β := (1 + nb.βd) / 2
      let s := 320 * relativeCost S β m + (S.L : ℝ) ^ 2 * τ
      0 < β → β < 1 → s ≤ 1 / 4194304 → 2 * s ≤ nb.τ → 8 * d + τ ≤ nb.τ →
        K.IsFormedBase hr hG nb S j Λ X U W := by
  obtain ⟨c, A, ϱ, hc, hA, H⟩ := hS.exists_isMinimiserBase_of_gauge hK
  refine ⟨c, A, ϱ, hc, hA, ?_⟩
  intro S hmT e he R _ D e' he' R' _ D' hD hϱ hM hR hD' hϱ' hM' hR' heM₁ T T' hT hΩ
    ε hε hεc V₁ V₀ Z Z₀ hV₁ hZ hV₀ hZ₀ η η' hη hη' hAη h hmove V hV j Λ X U W u q w
    hΛ hX hU hW hq hw nb hn hε' hnϱ hnη a b f P Q M ha hb hf _ 𝔖₂ E B W₂ τ m d
    hG' hB hcomp hX₂ hE h₂ hP hM₂ hτ hm hd β s hβ hβ₁ hs ht hj
  constructor
  · rw [hn, hε']
    exact (H hmT hD hϱ hM hR hD' hϱ' hM' hR' T T' hT hΩ hε hεc hV₁ hZ hV₀ hZ₀
      hη hη' hAη hmove hV hΛ hX hU hW hq hw hnϱ).mono hnη le_rfl (fun _ _ ↦ subset_rfl)
        subset_rfl
  obtain ⟨F, hF⟩ := hcomp.exists_thirdBaseRep hW hG' hB hX₂ hP hM₂ hτ hm hd hβ hβ₁ hs ht hj
  refine ⟨F, ?_⟩
  intro i i' R₁ R₂ hi hi' 𝔖 hsub hsc
  have hmem (x) (hx : x ∈ 𝔖.Y) : x ∈ Λ (𝔖.D.toDomSeq.sc x) ∩ X :=
    mem_inter.2 ⟨(hsc x hx).2, hsub (𝔖.Y_subset_X hx)⟩
  have hle (x) (hx : x ∈ 𝔖.Y) : 𝔖.D.toDomSeq.sc x ≤ 𝔖₂.D'.toDomSeq.sc x :=
    (𝔖₂.D'.toDomSeq.mem_iff x _).1 (h₂ _ (hsc x hx).1 (hmem x hx))
  exact hF 𝔖 hsub (fun x hx ↦ (E.toDomSeq.mem_iff x _).1 (hE _ (hsc x hx).1 (hmem x hx)))
    (fun x hx ↦ (𝔖.sc_le x).trans (hle x hx)) (fun x hx ↦ (hle x hx).trans (𝔖₂.sc_le x))

end CoreLean.WilsonLoop

end
