module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoxPairConfigNear
public import CoreLean.WilsonLoop.Core.ComplexMinimiserMove

/-!
# A minimiser about a centre is a move of the centre — `eq:moved-minimiser`

The configurations of the Wilson part of a component (`def:wilson-part` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are minimisers in the axial gauge about a centre
(`DomainSeq.centredMinimiser`): the data `V` are read on the bonds of the layers in the support, and
they are near the regular data `𝖣^r` of the centre.  If they are `e^{iB}𝖣^r` with `‖B‖ ≤ η`, the
minimiser is defined, and it is `(e^{ia₀ℋ}U^r)^w` with `ℋ`, its first differences and `w - 1` of the
order `B₆η`.  The proof of `lem:label-data-complex` has this for the stages of the data of the
label.  Here it is stated for every sequence of domains and centre.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined`: the minimiser about a centre is
  defined.
* `CoreLean.WilsonLoop.DomainSeq.IsCentreAt`: the centre which consists of given data and their
  minimal configuration, with the radius `C_dε` and the bound `B₆`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_isMovedConfig_centredMinimiser`: the move, for a base of the
  background field.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_centredMinimiser`: the move,
  for a centre at regular data.

## References

* Core, `def:chain-pair`(ii), `eq:moved-minimiser`, `thm:background-field`(ii), `lem:gauged-bound`,
  `lem:support-moved-minimiser`, `lem:label-data-complex`, `lem:wilson-configurations`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

namespace DomainSeq

/-- **The minimiser `U^{ax}_W(𝖣)` about a centre is defined** (Core, `def:chain-pair`(ii)) at the
data `V`, which are read on the bonds of the layers with both ends in `W`. -/
abbrev IsCentredMinimiserDefined (D : DomainSeq S e he R) (hG : G.LieInput)
    (W : Finset (Site S.size)) (a₀v : ℝ) (Z : MinimiserCentre G S) (V : ComplexData N S) : Prop :=
  D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound
    ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D)

/-- **The minimiser about a centre at a move of its data** (Core, `eq:moved-minimiser`,
`thm:background-field`(ii), `lem:gauged-bound`): there are `c > 0` and `C ≥ 1`, depending on `G` and
`L` only, with the following property.  Let the centre `Z = (𝖣^r, U^r)` be a base of the background
field on `W`, `U^r ∈ 𝔘_W(α)`, `α ≤ c`, and let `V = e^{iB}𝖣^r` on the bonds of the layers in `W`,
with `B` in `𝔤^c` and `‖B‖ ≤ η`, where `η` is at most the radius, `η ≤ c` and `B₆η ≤ c`.  Then the
minimiser about `Z` is defined at `V`, and it is `(e^{ia₀ℋ}U^r)^w` with the bounds `B₆η` of `ℋ` and
`C B₆η` of `w - 1`. -/
theorem exists_isMovedConfig_centredMinimiser [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {a₀v : ℝ} {Z : MinimiserCentre G S},
      D.IsSupportBackgroundBase hG W a₀v Z.data Z.field Z.radius Z.bound → 0 ≤ Z.bound →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ c → restrict W Z.field ∈ regularFields D W hG α →
      ∀ {V : ComplexData N S} {η : ℝ}, 0 ≤ η → η ≤ Z.radius → η ≤ c → Z.bound * η ≤ c →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
        (Z.data.toComplex i) η (V i)) →
      D.IsCentredMinimiserDefined hG W a₀v Z V ∧
        D.IsMovedConfig Z.field (Z.bound * η) (C * (Z.bound * η))
          (D.centredMinimiser hG W Z V) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_isMovedConfig_complexAxialMinimiser (N := N) hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hSL hmT e he R _ D hRM W hW a₀v Z hZ hB α hα hαc hreg V η hη hηr hηc hBη hV
  refine H hSL hmT D hRM W hW a₀v _ _ _ _ hZ hB α hα hαc hreg _ η hη hηr hηc hBη fun i hi ↦ ?_
  exact GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi W) (hV i hi) hG hη

variable [CompactSpace G.carrier] {r : ℝ} (D : DomainSeq S e he R) (hr : G.IsLogRadius r)
  (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v a₁v : ℝ) (Kd : BackgroundFieldNumbers) (ε : ℝ)

/-- **The centre at the data `V₀`** (Core, `def:chain-pair`(ii)): it consists of `V₀` and of a
continuation of their minimal configuration in the axial gauge, with the radius `C_dε` and the bound
`B₆`.  It is a regular centre where `V₀` are regular with the constant `ε`
(`HasSupportMovedMinimiser.isRegularCentre`). -/
structure IsCentreAt (V₀ : Data G S) (Z : MinimiserCentre G S) : Prop where
  /-- The data are `V₀`. -/
  data_eq : Z.data = V₀
  /-- The field continues the minimal configuration of the data. -/
  restrict_field : restrict W Z.field =
    axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀
  /-- The radius of the polydisc is `C_dε`. -/
  radius_eq : Z.radius = Kd.Cd * ε
  /-- The bound is `B₆`. -/
  bound_eq : Z.bound = Kd.B₆

omit [NeZero N] [NeZero R] in
/-- The centre at given data exists: the minimal configuration is continued by `1`. -/
theorem exists_isCentreAt (V₀ : Data G S) :
    ∃ Z, D.IsCentreAt hr hG W a₀v a₁v Kd ε V₀ Z :=
  ⟨⟨V₀, (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀).extend 1, Kd.Cd * ε,
    Kd.B₆⟩, rfl, restrict_extend _ _, rfl, rfl⟩

end DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The minimiser about a centre at regular data, at a move of the data** (Core,
`eq:moved-minimiser`, `lem:support-moved-minimiser`): there are `c > 0` and `C ≥ 1`, depending on
`G` and `L` only, with the following property.  Let `D` be a sequence of domains which fits the
numbers `K` of `thm:minimiser`, and `W` a support of it.  Let `V₀` be data regular on `W` with the
constant `ε`, `C'_dε ≤ a^v_1`, `B₃ε ≤ c`, and `Z` the centre at `V₀`.  Let `V = e^{iB}V₀` on the
bonds of the layers in `W`, with `B` in `𝔤^c`, `‖B‖ ≤ η ≤ C_dε`, `η ≤ c` and `B₆η ≤ c`.  Then the
minimiser about `Z` is defined at `V`, and it is `(e^{ia₀ℋ}U^r)^w` with the bounds `B₆η` of `ℋ` and
`C B₆η` of `w - 1`. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_centredMinimiser
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, K.Fits D → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε →
      Kd.Cd' * ε ≤ K.a₁v → K.B₃ * ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S},
      IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      ∀ {V : ComplexData N S} {η : ℝ}, 0 ≤ η → η ≤ Kd.Cd * ε → η ≤ c → Kd.B₆ * η ≤ c →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
        (V₀.toComplex i) η (V i)) →
      D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V ∧
        D.IsMovedConfig Z.field (Kd.B₆ * η) (C * (Kd.B₆ * η))
          (D.centredMinimiser hG W.sites Z V) := by
  obtain ⟨c, C, hc, hC, H⟩ := DomainSeq.exists_isMovedConfig_centredMinimiser (N := N) hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hmT e he R _ D hD hM hR heM₁ W ε hε hCd' hBε V₀ Z hV₀ hZ V η hη hηr hηc hBη hV
  obtain ⟨rfl, hfield, hrad, hbd⟩ := hZ
  have hεa := Kd.le_of_Cd'_mul_le hε hCd'
  have HW := hK.minimiserHyp hD W
  have hbase := (hS.isRegularCentre hK hD hM hR W hε hCd' hV₀ hfield hrad hbd).isBase
  have key := H hD.L_eq hmT HW.two_mul_L_le HW.hasCollar hbase (hbd ▸ Kd.B₆_nonneg)
    (mul_nonneg K.B₃_nonneg hε) hBε
    (hfield ▸ HW.axialMinimiser_mem_regularFields _ hε hεa hV₀) hη (hrad ▸ hηr) hηc (hbd ▸ hBη) hV
  rwa [hbd] at key

end CoreLean.WilsonLoop
