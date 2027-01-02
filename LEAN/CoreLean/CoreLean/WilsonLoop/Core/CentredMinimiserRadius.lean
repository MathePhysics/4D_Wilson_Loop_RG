module

public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc

/-!
# A centre with a larger radius

Core, `def:chain-pair`(ii), `lem:support-moved-minimiser`: the minimiser about a centre does not depend on the radius `C_dε` of the centre, as long as both polydiscs are in the range of the lemma. The constant `ε` of the regular data of a centre can thus be replaced by any larger one below a number which depends on the numbers of the minimisers only.

* `HasSupportMovedMinimiser.exists_centredMinimiser_radius`: **the centre with the larger radius, and the same minimiser**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **A centre with a larger radius** (Core, `def:chain-pair`(ii), `lem:support-moved-minimiser`): let `Z` be the centre at regular data with the constant `ε`, and `ε ≤ a ≤ c`. Then `Z` with the radius `C_da` is the centre for the constant `a`, and its minimiser is that of `Z` at all data which are moves of those of the centre by at most `ρ ≤ C_dε`. The numbers `c` and `ϱ` depend on those of the minimisers only. -/
theorem HasSupportMovedMinimiser.exists_centredMinimiser_radius [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε a : ℝ}, 0 ≤ ε → ε ≤ a → a ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
        D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd a V₀ { Z with radius := Kd.Cd * a } ∧
        ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ Kd.Cd * ε → ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) ρ (V i)) →
          D.centredMinimiser hG W.sites Z V = D.centredMinimiser hG W.sites { Z with radius := Kd.Cd * a } V := by
  obtain ⟨c, C, ϱ, hc, -, H⟩ := hS.exists_isMinimiserPolydisc hK
  refine ⟨c, ϱ, hc, fun hmT e he R _ D hF hϱ hM hR heM₁ W ε a hε hεa ha V₀ Z hreg hZ ↦ ?_⟩
  have hZ' : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd a V₀ { Z with radius := Kd.Cd * a } := ⟨hZ.data_eq, hZ.restrict_field, rfl, hZ.bound_eq⟩
  refine ⟨hZ', fun {ρ} hρ hρε {V} hV ↦ ?_⟩
  have h₁ : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V := (H hmT hF hϱ hM hR W hε (hεa.trans ha) hreg hZ hρ hρε).defined hV
  have h₂ : D.IsCentredMinimiserDefined hG W.sites K.a₀v { Z with radius := Kd.Cd * a } V :=
    (H hmT hF hϱ hM hR W (hε.trans hεa) ha (hreg.mono hεa) hZ' hρ (hρε.trans (mul_le_mul_of_nonneg_left hεa (zero_le_one.trans Kd.one_le_Cd)))).defined hV
  exact DomainSeq.centredMinimiser_eq_of_radius (Z := Z) (Z' := { Z with radius := Kd.Cd * a }) rfl rfl h₁ h₂

end CoreLean.WilsonLoop

end
