module

public import CoreLean.WilsonLoop.Core.CentreComparison
public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.LayerMove

/-!
# The minimiser about a centre on a polydisc of its data — `def:chain-pair`(ii)

The minimiser in the axial gauge about a centre (`DomainSeq.centredMinimiser`) is a function of
complex data.  In the proof of `lem:wilson-tail-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) one uses it on a whole polydisc of data `e^{iB}V₀`,
`‖B‖ ≤ ρ`, about the data `V₀` of the centre: there it is defined, hence holomorphic, it is a small
move of the field of the centre, and at real `B` it is the minimiser in the axial gauge for data
which are again regular.  This file collects these four facts, for a polydisc whose radius is a
multiple of the constant of regularity of `V₀`, with constants which do not depend on the lattice or
on the sequence of domains.

## Main definitions and statements

* `CoreLean.WilsonLoop.DomainSeq.IsMinimiserPolydisc`: the four facts.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMinimiserPolydisc`: they hold at regular
  data, for `ρ ≤ C_d ε`.
* `CoreLean.WilsonLoop.DomainSeq.centredMinimiser_eq_of_radius`: the minimiser does not depend on
  the radius with which its centre is formed.

## References

* Core, `def:chain-pair`(ii), `thm:background-field`, `prop:comparison`(ii),
  `lem:support-moved-minimiser`, `lem:wilson-tail-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

namespace DomainSeq

/-- **The minimiser does not depend on the radius of its centre** (Core, `def:chain-pair`(ii)):
two centres with the same data and the same field, formed with any radii and bounds, have the same
minimiser at data where both are defined. -/
theorem centredMinimiser_eq_of_radius {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {a₀v : ℝ} {Z Z' : MinimiserCentre G S} (hdata : Z.data = Z'.data)
    (hfield : Z.field = Z'.field) {V : ComplexData N S}
    (h : D.IsCentredMinimiserDefined hG W a₀v Z V)
    (h' : D.IsCentredMinimiserDefined hG W a₀v Z' V) :
    D.centredMinimiser hG W Z V = D.centredMinimiser hG W Z' V := by
  obtain ⟨V₀, U₀, ρ, B⟩ := Z
  obtain ⟨V₀', U₀', ρ', B'⟩ := Z'
  subst hdata hfield
  exact h.isSupportBackgroundBase.complexAxialMinimiser_eq h'.isSupportBackgroundBase
    h.layerRows_mem h'.layerRows_mem

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The minimiser about a centre on the polydisc of the radius `ρ`** of its data (Core,
`def:chain-pair`(ii), `thm:background-field`), for data `V = e^{iB}V₀` on the bonds of the layers in
`W`, `B` with values in `𝔤^c` and `‖B‖ ≤ ρ`, `V₀` the data of the centre.  The minimiser is defined
at `V`, and it is a smooth move of the field of the centre of the size `t` in the units of the
layers.  At `V` with values in `G` the data are regular with the constant `a`, and the minimiser is
the minimal configuration in the axial gauge. -/
structure IsMinimiserPolydisc (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : Finset (Site S.size)) (a₀v a₁v : ℝ) (Z : MinimiserCentre G S) (ρ t a : ℝ) : Prop where
  /-- The support contains the first domain. -/
  Ω_one_subset : D.Ω 1 ⊆ W
  /-- The minimiser is defined on the polydisc. -/
  defined : ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
    G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) ρ (V i)) →
      D.IsCentredMinimiserDefined hG W a₀v Z V
  /-- The minimiser is a smooth move of the field of the centre. -/
  move : ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
    G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) ρ (V i)) →
      ∃ H w, D.IsSmoothLayerMove G W Z.field.toConfig (fun _ ↦ t) H w (D.centredMinimiser hG W Z V)
  /-- The real data in the polydisc are regular. -/
  regular : ∀ {V : Data G S}, (∀ i (hi : i ≤ S.k),
    G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) ρ
      (V.toComplex i)) → IsRegularData hr D W V a
  /-- At real data the minimiser is the minimal configuration in the axial gauge. -/
  real : ∀ {V : Data G S}, (∀ i (hi : i ≤ S.k),
    G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) ρ
      (V.toComplex i)) → ∀ {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W),
        D.centredMinimiser hG W Z V.toComplex b.1 b.2 =
          (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ :
            (Matrix (Fin N) (Fin N) ℂ)ˣ)

end DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The polydisc of a centre at regular data** (Core, `def:chain-pair`(ii),
`thm:background-field`, `prop:comparison`(ii), `lem:support-moved-minimiser`): there are `c > 0`,
`C ≥ 1` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with
the following property.  Let `D` be a sequence of domains which fits `K`, with `RM ≥ ϱ`, and `W` a
support of it.  Let `V₀` be data regular on `W` with the constant `ε ≤ c`, and `Z` the centre at
`V₀`.  Then the minimiser about `Z` has the properties of `IsMinimiserPolydisc` on the polydisc of
every radius `ρ ≤ C_dε`, with moves of the size `Cρ` and real data regular with the constant `Cε`.

The radius of the polydisc is thus a fixed multiple of `ε`, whatever the number of layers. -/
theorem HasSupportMovedMinimiser.exists_isMinimiserPolydisc [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ Kd.Cd * ε →
      D.IsMinimiserPolydisc hr hG W.sites K.a₀v K.a₁v Z ρ (C * ρ) (C * ε) := by
  obtain ⟨c₁, C₁, hc₁, -, H₁⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨δ, C₂, ϱ, c₂, hδ, hC₂, hc₂, H₂⟩ := hS.exists_isSmoothLayerMove_centre hK
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hCd₀ : 0 < Kd.Cd := by linarith
  have hB₃ := K.B₃_nonneg
  have hB₆ := Kd.B₆_nonneg
  have ha₁ := K.a₁v_pos
  -- one threshold for all the conditions
  let A := Kd.Cd' / K.a₁v + (K.B₃ + Kd.Cd + Kd.B₆ * Kd.Cd) / c₁ + 1 / c₂ +
    2 * Kd.Cd / c₃ + 3 * Kd.Cd + 2 * C₃ * Kd.Cd / K.a₁v
  have hA : 0 < A := by positivity
  refine ⟨A⁻¹, max C₂ (2 * C₃ * Kd.Cd), ϱ, inv_pos.2 hA,
    le_max_of_le_right (by nlinarith), ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hεc V₀ Z hV₀ hZ ρ hρ hρε
  have hAε : A * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεc hA.le).trans_eq (mul_inv_cancel₀ hA.ne')
  have key {x y : ℝ} (hy : 0 < y) (hx : x / y ≤ A) : x * ε ≤ y := by
    have := (mul_le_mul_of_nonneg_right hx hε).trans hAε
    rwa [div_mul_eq_mul_div, div_le_one hy] at this
  have t₁ : 0 ≤ Kd.Cd' / K.a₁v := by positivity
  have t₂ : 0 ≤ (K.B₃ + Kd.Cd + Kd.B₆ * Kd.Cd) / c₁ := by positivity
  have t₃ : 0 ≤ 1 / c₂ := by positivity
  have t₄ : 0 ≤ 2 * Kd.Cd / c₃ := by positivity
  have t₅ : 0 ≤ 2 * C₃ * Kd.Cd / K.a₁v := by positivity
  have h₁ : Kd.Cd' * ε ≤ K.a₁v := key ha₁ (by simp only [A]; linarith)
  have h₂ : (K.B₃ + Kd.Cd + Kd.B₆ * Kd.Cd) * ε ≤ c₁ := key hc₁ (by simp only [A]; linarith)
  have h₃ : 1 * ε ≤ c₂ := key hc₂ (by simp only [A]; linarith)
  have h₄ : 2 * Kd.Cd * ε ≤ c₃ := key hc₃ (by simp only [A]; linarith)
  have h₅ : 2 * C₃ * Kd.Cd * ε ≤ K.a₁v := key ha₁ (by simp only [A]; linarith)
  have h₆ : 3 * Kd.Cd * ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (by simp only [A]; linarith) hε).trans hAε
  have hB₃ε : 0 ≤ K.B₃ * ε := by positivity
  have hB₆ε : 0 ≤ Kd.B₆ * Kd.Cd * ε := by positivity
  have hCdε : 0 ≤ Kd.Cd * ε := by positivity
  have hB₆ρ : Kd.B₆ * ρ ≤ Kd.B₆ * Kd.Cd * ε :=
    (mul_le_mul_of_nonneg_left hρε hB₆).trans_eq (mul_assoc _ _ _).symm
  have hρ2 : ρ < 1 / 2 := by linarith
  have hlog : ρ < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have HW := hK.minimiserHyp hD W
  obtain ⟨rfl, hfield, hrad, hbd⟩ := id hZ
  have hεa := Kd.le_of_Cd'_mul_le hε h₁
  have hreg := hS.isRegularCentre hK hD hM hR W hε h₁ hV₀ hfield hrad hbd
  -- the data on the support, those of the centre elsewhere
  have hpw {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k),
      G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) ρ (V i))
      (i) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi) (Z.data.toComplex i) ρ
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data.toComplex i) :=
    GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi W.sites) (hV i hi) hG hρ
  have hdef {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k),
      G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) ρ (V i)) :
      D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V :=
    (H₁ hmT hD hM hR W hε h₁ (by linarith) hV₀ hZ hρ hρε (by linarith) (by linarith) hV).1
  have hreal {V : Data G S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) ρ (V.toComplex i)) :
      ∃ V' : Data G S, V'.EqOnLayers D W.sites V ∧ V'.toComplex = ComplexData.piecewise
        (fun i hi ↦ S.bondsWithin i hi W.sites) V.toComplex Z.data.toComplex ∧
        IsRegularData hr D W.sites V' (2 * C₃ * Kd.Cd * ε) := by
    refine ⟨Data.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data,
      ⟨fun i hi b _ h₁ h₂ ↦ Data.piecewise_apply_of_mem hi (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩,
      Data.toComplex_piecewise _ _, ?_⟩
    have hdev := Data.deviationOnLayersLe_of_isMoveOn (D := D) (η := ρ) (V := Data.piecewise
      (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data) (V₀ := Z.data) (by linarith)
      (fun i hi ↦ by rw [Data.toComplex_piecewise]; exact hpw hV i hi) W.sites
    have hle : ε ≤ 2 * Kd.Cd * ε := le_mul_of_one_le_left hε (by linarith)
    exact (H₃ hD.L_eq D HW.two_mul_L_le W (by have := K.two_le_eM₁; omega)
      (by have := K.twentyOne_mul_le_R₂; have := K.L_pos; omega) (hε.trans hle) h₄
      (hV₀.mono hle) (hdev.mono (by linarith) subset_rfl)).mono (by linarith)
  refine ⟨W.Ω_one_subset, hdef, fun {V} hV ↦ ?_, fun {V} hV ↦ ?_, fun {V} hV b hb ↦ ?_⟩
  · obtain ⟨H, w, h⟩ := H₂ hD hϱ hM hR W hε (by linarith) hV₀ hfield hrad (hdef hV)
      (β := fun _ ↦ ρ) (fun _ _ ↦ hρ) fun x _ c ↦
        ((norm_le_pi_norm _ c).trans
          (ComplexData.layerRows_toLayer_mem_rowPolydiscC hρ hlog (hpw hV)).2).trans
          (le_mul_of_one_le_right hρ
            (Real.one_le_exp (mul_nonneg hδ.le (DomainSeq.siteDist_nonneg _ _ _))))
    exact ⟨H, w, h.mono subset_rfl fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) hρ⟩
  · obtain ⟨V', heq, -, hreg'⟩ := hreal hV
    exact ((heq.isRegularData_iff HW.two_mul_L_le HW.hasCollar).1 hreg').mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  · obtain ⟨V', heq, hV', hreg'⟩ := hreal hV
    rw [← heq.axialMinimiser_eq HW.two_mul_L_le HW.hasCollar, DomainSeq.centredMinimiser, ← hV',
      ComplexData.toLayer_toComplex]
    exact DomainSeq.complexAxialMinimiser_toLayer_of_isMoveOn HW.toMinimiserUniquenessHyp
      HW.hasCollar hreg.isBase hreg.isRegularData hreg.restrict_field (hreg'.mono h₅) hρ hρ2
      (hrad ▸ hρε) (fun i hi ↦ by rw [hV']; exact hpw hV i hi) hb

end CoreLean.WilsonLoop
