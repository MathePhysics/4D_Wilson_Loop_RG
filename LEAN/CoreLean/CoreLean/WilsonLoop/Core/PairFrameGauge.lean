module

public import CoreLean.WilsonLoop.Core.RegularFieldFrame

/-!
# The frames of a pair which have the forms `(0, 0, p)`

A pair `(𝐔, 𝐉)` has for every gauge transformation `k` the frame `(𝐔^{k⁻¹}, 0, 0, Ad_{k⁻¹}𝐉; k)`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-entries`(i)).  For `k = 1` this is
`PairFrame.ofPair`.  The third field of the chain is formed in a frame with a transformation `𝗄₂`
which is not `1`, since its source is estimated in this gauge (`lem:second-pair-frame`).  At a real
pair, with `𝐉 = J(𝐔)` and `k` real, the frame consists of the gauge field `𝐔^{k⁻¹}` and its current.
Regular fields are gauge invariant, so the conditions of `prop:parameter-field` hold in all these
frames if they hold in one.

## Main definitions

* `PairFrame.ofPairGauge`: the frame `(𝐔^{k⁻¹}, 0, 0, Ad_{k⁻¹}𝐉; k)`.

## Main statements

* `PairFrame.pairConfig_ofPairGauge`, `PairFrame.pairEntry_ofPairGauge`: it is a frame of `(𝐔, 𝐉)`.
* `ArgumentNumbers.Supplies.isCubeFieldDefined_ofPairGauge`: the fields with parameters are defined
  in the frame of a regular gauge field with its current, for every real `k`.

## References

* Core `def:chain-entries`(i), `lem:argument-admissible`(ii), `prop:parameter-field`,
  `def:regular-fields`, `eq:current-covariance`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace PairFrame

variable {m : ℕ} (U : Config N m) (J : Form1 N m)

/-- **The frame of a pair `(𝐔, 𝐉)` with the transformation `k` and the forms `(0, 0, p)`** (Core
`def:chain-entries`(i)): the configuration is `𝐔^{k⁻¹}`, and `p = Ad_{k⁻¹}𝐉`. -/
def ofPairGauge (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) : PairFrame N m :=
  ⟨U.gauge k⁻¹, 0, 0, AdF1 k⁻¹ J, k⟩

variable (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ)

@[simp]
theorem ofPairGauge_gauge : (ofPairGauge U J k).gauge = k :=
  rfl

/-- With `k = 1` the frame is the pair itself. -/
theorem ofPairGauge_one : ofPairGauge U J 1 = ofPair U J := by
  have hU : U.gauge 1 = U := by
    funext μ x
    simp [Config.gauge]
  have hJ : AdF1 1 J = J := by
    funext μ x
    simp [AdF1, Ad]
  rw [ofPairGauge, ofPair, inv_one, hU, hJ]

@[simp]
theorem pairConfig_ofPairGauge : (ofPairGauge U J k).pairConfig = U := by
  funext μ x
  simp only [pairConfig, ofPairGauge, Config.gauge, Pi.inv_apply]
  group

@[simp]
theorem pairEntry_ofPairGauge [NeZero m] (a : ℂ) : (ofPairGauge U J k).pairEntry a = J := by
  funext μ x
  have h : SecondEntryForms.secondEntry ⟨0, 0, AdF1 k⁻¹ J⟩ a (U.gauge k⁻¹) = AdF1 k⁻¹ J := by
    funext μ x
    simp [SecondEntryForms.secondEntry, Ds2, D0, Dfw, Dbw, Ad]
  simp only [pairEntry, ofPairGauge]
  rw [h]
  exact RetainedUnit.Ad_Ad_inv' _ _

end PairFrame

/-- **The conditions of `prop:parameter-field` do not read the transformation of the frame** (Core
`prop:parameter-field`): they are on the quadruple `(W, K, ψ, p)`. -/
theorem DomainSeq.IsCubeFieldDefined.isCubeFieldDefined_update_gauge [NeZero N]
    {G : GaugeGroup N} {hG : G.LieInput}
    {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}
    {hn : n ≤ C.k} {κ : ℝ} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
    {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size}
    (h : D.IsCubeFieldDefined E A₀ s F B) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    D.IsCubeFieldDefined E A₀ s { F with gauge := k } B :=
  ⟨h.parameters, h.K_mem, h.ψ_mem, h.p_mem, h.skew, h.adm⟩

/-- **The frame `(V^{k⁻¹}, 0, 0, J(V^{k⁻¹}); k)` of a regular gauge field with its current satisfies
the conditions of `prop:parameter-field`** (Core, `lem:argument-admissible`(ii)), for every gauge
transformation `k` with values in `G`: `ArgumentNumbers.Supplies.isCubeFieldDefined_ofPair` at the
gauge field `V^{k⁻¹}`, which is regular with the constant of `V`. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_ofPairGauge [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {K : ArgumentNumbers} {C : CubeSystem}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {n w : ℕ} {hn : n ≤ C.k} {hG : G.LieInput} (hK : K.Supplies hG C.L)
    (hen : e + n ≤ C.mT + C.k) {κ : ℝ} {hw : w ≤ e}
    {E : ParameterFamilies (D.reblock w hw).toSeqDom hG C.eM n κ} {βd t : ℝ}
    (hE : K.AdmitsArguments D E βd t 0 ((C.L : ℝ) ^ 3 * t)) (heM : e ≤ C.eM)
    {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {W : Finset (Site C.size)}
    (hBW : (C.grid (e + n) hen).enlargeSites 2 ((C.pi n hn).unionSites B) ⊆ W)
    {V : GField G C.size} (hV : SupportField.restrict W V ∈ regularFields D W hG t)
    (k : Site C.size → G.carrier) :
    (D.reblock w hw).IsCubeFieldDefined E A₀ s
      (.ofPairGauge V.toConfig (current (C.spacing 0 : ℂ) hG V.toConfig) fun x ↦ k x) B := by
  have h := (hK.isCubeFieldDefined_ofPair hen hE heM hs hA₀ hBW (V := V.gauge k⁻¹)
    (gauge_mem_regularFields hV k⁻¹)).isCubeFieldDefined_update_gauge
      fun x ↦ (k x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  have hJ := current_gauge_of_mem_carrier (C.spacing 0 : ℂ) hG V.toConfig
    (u := fun x ↦ ((k⁻¹ : Site C.size → G.carrier) x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      fun x ↦ (k⁻¹ x).2
  rw [PairFrame.ofPair, GField.toConfig_gauge, hJ] at h
  exact h

end CoreLean.WilsonLoop
