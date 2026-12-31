module

public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge

/-!
# The base of a pair of the constructions

Core, `def:evaluation-pairs`(i), (ii), `def:chain-base`(iii): every pair of the constructions is a move `e^{ia₀𝔄}W` of its base `W`, and the base is a minimiser at moved data or a configuration of a chain.  In both cases it is, up to a gauge transformation near one with values in `G`, a minimiser at complex
data near regular data, for a sequence of domains and a support which contain the label of the pair, and the gauge field of the pair is a transform of the minimal configuration of the regular data.  This is what a chain uses of its base (`LocalisedSetting.IsFlowBase`).

The minimiser does not depend on the radius and the bound of the centre (`DomainSeq.centredMinimiser_eq_of_radius`).

## Main statements

* `MinimiserConstants.IsMinimiserBase`: the condition.
* `MinimiserConstants.IsMinimiserBase.mono`: it passes to smaller labels and larger numbers.
* `MinimiserConstants.IsMinimiserBase.gauge`: it is invariant under the gauge transformations with values in `G`.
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

/-- **The configuration `W` is a base over the gauge field `U`** (Core, `def:evaluation-pairs`(i), (ii), `def:chain-base`(iii)) for the label with the domains `Λ_l`, `l ≤ j`, on the set `X`: there are a sequence of domains `D` of a size of at least `ϱ` and a support `T` which contain them, regular data with the constant `ε` whose minimal configuration is `U` up to a
gauge transformation `u` with values in `G`, and complex data at the distance `η` from them, whose minimiser is `W` up to the transformation `e^{iλ}u`, with `λ` in `𝔤^c` and `‖λ‖ ≤ η`. -/
def MinimiserConstants.IsMinimiserBase (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (S : Scales) (ϱ ε η : ℝ) (j : ℕ) (Λ : ℕ → Finset (Site S.size)) (X : Finset (Site S.size)) (U W : Config N S.size) : Prop :=
  ∃ (e : ℕ) (he : e ≤ S.mT) (R : ℕ) (_ : NeZero R) (D : DomainSeq S e he R) (heM₁ : K.eM₁ ≤ S.mT + S.k) (T : D.Support K.eM₁ heM₁ K.R₂) (Z : MinimiserCentre G S) (V : ComplexData N S) (g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (u : Site S.size → G.carrier),
    (K.Fits D ∧ 27 ≤ R ∧ L * K.R₂ * K.M₁ ≤ S.L ^ e ∧ ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ)) ∧ (∀ l ≤ j, Λ l ⊆ D.Ω l) ∧ X ⊆ T.sites ∧ IsRegularData hr D T.sites Z.data ε ∧ D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε Z.data Z ∧
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (Z.data.toComplex i) η (V i)) ∧ (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) ∧
    EqOnBondsIn X U (Z.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧ EqOnBondsIn X W ((D.centredMinimiser hG T.sites Z V).gauge fun x ↦ g x * (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))

namespace MinimiserConstants.IsMinimiserBase

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {S : Scales} {ϱ ε η η' : ℝ} {j j' : ℕ} {Λ Λ' : ℕ → Finset (Site S.size)} {X X' : Finset (Site S.size)} {U W : Config N S.size}

/-- **A base for a label is one for the labels below it**, with a larger distance. -/
theorem mono (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (hη : η ≤ η') (hj : j' ≤ j) (hΛ : ∀ l ≤ j', Λ' l ⊆ Λ l) (hX : X' ⊆ X) : K.IsMinimiserBase hr hG Kd S ϱ ε η' j' Λ' X' U W := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, hV, hg, hU, hW⟩ := h
  exact ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, fun l hl ↦ (hΛ l hl).trans (hD l (hl.trans hj)), hX.trans hT, hreg, hZ, fun i hi ↦ (hV i hi).mono Subset.rfl hη, fun x ↦ (hg x).imp fun _ h ↦ ⟨h.1, h.2.1.trans hη, h.2.2⟩, fun b hb ↦ hU b (bondsIn_mono hX hb), fun b hb ↦ hW b (bondsIn_mono hX hb)⟩

/-- The condition reads the two configurations on the bonds of the set. -/
theorem congr {U' W' : Config N S.size} (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (hU : EqOnBondsIn X U' U) (hW : EqOnBondsIn X W' W) : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U' W' := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, hV, hg, hU₁, hW₁⟩ := h
  exact ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, hV, hg, hU.trans hU₁, hW.trans hW₁⟩

/-- **The condition is invariant under the gauge transformations with values in `G`** which are applied to both configurations. -/
theorem gauge (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (q : Site S.size → G.carrier) : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X (U.gauge fun x ↦ (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (W.gauge fun x ↦ (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, hV, hg, hU, hW⟩ := h
  refine ⟨e, he, R, hR, D, heM₁, T, Z, V, fun x ↦ (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) * g x * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹, fun x ↦ q x * u x, hfit, hD, hT, hreg, hZ, hV, fun x ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨l, hl, hn, e₁⟩ := hg x
    refine ⟨Ad (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) l, GaugeGroup.Ad_mem_lieC_of_mem (q x).2 hl, (GaugeGroup.opNorm_Ad (q x).2 l).le.trans hn, ?_⟩
    beta_reduce
    rw [e₁, expU_conj, Ad_smul]
  · simp only [Config.gauge, hU b hb, Subgroup.coe_mul]
    group
  · simp only [Config.gauge, hW b hb, Subgroup.coe_mul]
    group

/-- **The gauge field is its own base** (Core, `def:evaluation-pairs`(i) for `B = 0`): the minimal configuration at regular data, and each of its transforms with values in `G`. -/
theorem real [ConnectedSpace G.carrier] {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S}, IsRegularData hr D T.sites V₀ ε → ∀ {F : GField G S.size},
      SupportField.restrict T.sites F = axialMinimiser hr D T.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ → ∀ (u : Site S.size → G.carrier) (j : ℕ),
      K.IsMinimiserBase hr hG Kd S ϱ ε 0 j D.Ω T.sites (F.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (F.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := by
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
  refine ⟨e, he, R, inferInstance, D, heM₁, T, Z, V₀.toComplex, 1, u, ⟨hD, hR, hM, hϱ⟩, fun _ _ ↦ Subset.rfl, Subset.rfl, by rwa [hdata], by rwa [hdata], hself, fun x ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, ?_⟩, fun b _ ↦ by rw [hfield], fun b hb ↦ ?_⟩
  · rw [smul_zero, expU_zero, Pi.one_apply]
  · simp only [Config.gauge, heq b hb, Pi.one_apply, one_mul]

end MinimiserConstants.IsMinimiserBase

end CoreLean.WilsonLoop
