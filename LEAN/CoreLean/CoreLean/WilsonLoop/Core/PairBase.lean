module

public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge

/-!
# The base of a pair of the constructions

Core, `def:evaluation-pairs`(i), (ii), `def:chain-base`(iii): every pair of the constructions is a move `e^{ia₀𝔄}W` of its base `W`, and the base is a minimiser at moved data or a configuration of a chain.  In both cases it is, up to a gauge transformation with values in `G`, a minimiser at complex
data near regular data, for a sequence of domains and a support which contain the label of the pair, and the gauge field of the pair is the same transform of the minimal configuration of the regular data.  This is what a chain uses of its base (`LocalisedSetting.IsFlowBase`).

The radius and the bound of the centre are not fixed here: the minimiser does not depend on them (`DomainSeq.centredMinimiser_eq_of_radius`).

## Main statements

* `MinimiserConstants.IsMinimiserBase`: the condition.
* `MinimiserConstants.IsMinimiserBase.mono`: it passes to smaller labels and larger numbers.
* `MinimiserConstants.IsMinimiserBase.real`: the gauge field is its own base.

## References

* Core `def:evaluation-pairs`, `def:chain-base`, `eq:moved-minimiser`, `thm:background-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The configuration `W` is a base over the gauge field `U`** (Core, `def:evaluation-pairs`(i), (ii), `def:chain-base`(iii)) for the label with the domains `Λ_l`, `l ≤ j`, on the set `X`: there are a sequence of domains `D` and a support `T` which contain them, regular data with the constant `ε` whose
minimal configuration is `U` up to a gauge transformation `u` with values in `G`, and complex data at the distance `η` from them, whose minimiser is `W` up to the same transformation. -/
def MinimiserConstants.IsMinimiserBase (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (S : Scales) (ε η : ℝ) (j : ℕ) (Λ : ℕ → Finset (Site S.size)) (X : Finset (Site S.size)) (U W : Config N S.size) : Prop :=
  ∃ (e : ℕ) (he : e ≤ S.mT) (R : ℕ) (_ : NeZero R) (D : DomainSeq S e he R) (heM₁ : K.eM₁ ≤ S.mT + S.k) (T : D.Support K.eM₁ heM₁ K.R₂) (Z : MinimiserCentre G S) (V : ComplexData N S) (u : Site S.size → G.carrier),
    (K.Fits D ∧ 27 ≤ R ∧ L * K.R₂ * K.M₁ ≤ S.L ^ e) ∧ (∀ l ≤ j, Λ l ⊆ D.Ω l) ∧ X ⊆ T.sites ∧
    IsRegularData hr D T.sites Z.data ε ∧ SupportField.restrict T.sites Z.field = axialMinimiser hr D T.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data ∧
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (Z.data.toComplex i) η (V i)) ∧ D.IsCentredMinimiserDefined hG T.sites K.a₀v Z V ∧
    EqOnBondsIn X U (Z.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧ EqOnBondsIn X W ((D.centredMinimiser hG T.sites Z V).gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))

namespace MinimiserConstants.IsMinimiserBase

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {ε ε' η η' : ℝ} {j j' : ℕ} {Λ Λ' : ℕ → Finset (Site S.size)} {X X' : Finset (Site S.size)} {U W : Config N S.size}

/-- **A base for a label is one for the labels below it**, with larger numbers. -/
theorem mono (h : K.IsMinimiserBase hr hG S ε η j Λ X U W) (hε : ε ≤ ε') (hη : η ≤ η') (hj : j' ≤ j) (hΛ : ∀ l ≤ j', Λ' l ⊆ Λ l) (hX : X' ⊆ X) : K.IsMinimiserBase hr hG S ε' η' j' Λ' X' U W := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, u, hfit, hD, hT, hreg, hZ, hV, hdef, hU, hW⟩ := h
  exact ⟨e, he, R, hR, D, heM₁, T, Z, V, u, hfit, fun l hl ↦ (hΛ l hl).trans (hD l (hl.trans hj)), hX.trans hT, hreg.mono hε, hZ, fun i hi ↦ (hV i hi).mono Subset.rfl hη, hdef, fun b hb ↦ hU b (bondsIn_mono hX hb), fun b hb ↦ hW b (bondsIn_mono hX hb)⟩

/-- The condition reads the two configurations on the bonds of the set. -/
theorem congr {U' W' : Config N S.size} (h : K.IsMinimiserBase hr hG S ε η j Λ X U W) (hU : EqOnBondsIn X U' U) (hW : EqOnBondsIn X W' W) : K.IsMinimiserBase hr hG S ε η j Λ X U' W' := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, u, hfit, hD, hT, hreg, hZ, hV, hdef, hU₁, hW₁⟩ := h
  exact ⟨e, he, R, hR, D, heM₁, T, Z, V, u, hfit, hD, hT, hreg, hZ, hV, hdef, hU.trans hU₁, hW.trans hW₁⟩

/-- **The gauge field is its own base** (Core, `def:evaluation-pairs`(i) for `B = 0`): the minimal configuration at regular data, and each of its transforms with values in `G`. -/
theorem real [ConnectedSpace G.carrier] {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S}, IsRegularData hr D T.sites V₀ ε → ∀ {F : GField G S.size},
      SupportField.restrict T.sites F = axialMinimiser hr D T.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ → ∀ (u : Site S.size → G.carrier) (j : ℕ),
      K.IsMinimiserBase hr hG S ε 0 j D.Ω T.sites (F.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (F.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := by
  obtain ⟨c, C, ϱ, hc, -, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  have hCd' : 0 < max Kd.Cd' 1 := lt_max_of_lt_right one_pos
  refine ⟨min c (K.a₁v / max Kd.Cd' 1), ϱ, lt_min hc (div_pos K.a₁v_pos hCd'), ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ T ε hε hεc V₀ hV₀ F hF u j
  obtain ⟨Z, hZ⟩ : ∃ Z : MinimiserCentre G S, Z = ⟨V₀, F, Kd.Cd * ε, Kd.B₆⟩ := ⟨_, rfl⟩
  have hdata : Z.data = V₀ := by rw [hZ]
  have hfield : Z.field = F := by rw [hZ]
  have hcentre : D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε V₀ Z := ⟨hdata, by rw [hfield, hF], by rw [hZ], by rw [hZ]⟩
  have hself (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (Z.data.toComplex i) 0 (V₀.toComplex i) := by
    rw [hdata]
    exact .self hG le_rfl
  have hdef := (hpoly hmT hD hϱ hM hR T hε (hεc.trans (min_le_left _ _)) hV₀ hcentre le_rfl (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε)).defined hself
  have hε' : Kd.Cd' * ε ≤ K.a₁v := (mul_le_mul_of_nonneg_right (le_max_left _ _) hε).trans ((le_div_iff₀' hCd').1 (hεc.trans (min_le_right _ _)))
  have hε₁ : ε ≤ K.a₁v := (le_mul_of_one_le_left hε (le_max_right _ _)).trans ((le_div_iff₀' hCd').1 (hεc.trans (min_le_right _ _)))
  obtain ⟨F', hF', hFW⟩ := hcentre.exists_centredMinimiser_eq hS hK hD hM hR T hε hε' hV₀ (V := V₀.toComplex) (V' := V₀) (fun _ _ _ _ _ ↦ rfl) (hV₀.mono hε₁) hdef
  have heq : EqOnBondsIn T.sites F.toConfig (D.centredMinimiser hG T.sites Z V₀.toComplex) := fun b hb ↦ by
    rw [hF']
    exact congrArg (fun U : G.carrier ↦ (U : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (congrFun (hF.trans hFW.symm) ⟨b, hb⟩)
  refine ⟨e, he, R, inferInstance, D, heM₁, T, Z, V₀.toComplex, u, ⟨hD, hR, hM⟩, fun _ _ ↦ Subset.rfl, Subset.rfl, by rwa [hdata], by rw [hfield, hdata, hF], hself, hdef, fun b _ ↦ by rw [hfield], ?_⟩
  exact fun b hb ↦ by simp only [Config.gauge, heq b hb]

end MinimiserConstants.IsMinimiserBase

end CoreLean.WilsonLoop
