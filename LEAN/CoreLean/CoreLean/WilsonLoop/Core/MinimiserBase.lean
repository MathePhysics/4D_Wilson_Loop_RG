module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.StepSupport
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# The condition on the base of a pair

Core, `def:evaluation-pairs`(i), (ii), `def:chain-base`(iii). The base `W` of a pair over a gauge field `U` is, up to a gauge transformation near one with values in `G`, a minimiser at complex data near regular data, and it is `e^{ia₀𝐒}U` with a form `𝐒` which is small with its differences in
the units of the layers. The first condition does not give the second, because it bounds the transformation and not its differences (`MinimiserConstants.IsMinimiserBase.exists_gauge_not_isBaseRep`); the core takes the form of the representative of the pair (`lem:root-base`).

## Main definitions

* `MinimiserConstants.IsMinimiserBase`: the first condition, with `mono` and `congr`.
* `BaseNumbers`: the numbers of the two conditions.
* `MinimiserConstants.IsFormedBase`: the two conditions.
* `DomainSeq.IsWideSupport`: a support of a root, which contains the sites within the distance `Ma₁` of the first domain.

## References

* Core `def:evaluation-pairs`, `def:chain-base`, `lem:root-base`, `eq:base`, `def:support`.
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

end MinimiserConstants.IsMinimiserBase

/-- **The numbers of the condition on the bases**: those of `thm:background-field`, the least size `ϱ` of the sequence, the constant `ε` of the data and the distance `η` of the complex data, the exponent `β_d`, and the constant `τ` of the form (Core, `def:chain-base`). -/
structure BaseNumbers where
  Kd : BackgroundFieldNumbers
  ϱ : ℝ
  ε : ℝ
  η : ℝ
  βd : ℝ
  τ : ℝ

/-- **The condition on the base `W` of a pair** over the gauge field `U`, for the label with the domains `Λ_l`, `l ≤ j`, on the set `X`: `W` is a base with the constants `ε` and `η`, and there is one form with which it is a base with the constant `τ` in every localised setting which lies in `X` and whose
units at the sites of its domain are at most those of the label (Core, `def:chain-base`(iii), `lem:root-base`). -/
def MinimiserConstants.IsFormedBase (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (nb : BaseNumbers) (S : Scales) (j : ℕ) (Λ : ℕ → Finset (Site S.size)) (X : Finset (Site S.size)) (U W : Config N S.size) : Prop :=
  K.IsMinimiserBase hr hG nb.Kd S nb.ϱ nb.ε nb.η j Λ X U W ∧
    ∃ A : Form1 N S.size, ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (𝔖 : LocalisedSetting he R he' R'), 𝔖.X ⊆ X → (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ j ∧ x ∈ Λ (𝔖.D.toDomSeq.sc x)) → IsBaseRep 𝔖 hG nb.βd nb.τ U A W

/-- **The condition passes to smaller labels.** -/
theorem MinimiserConstants.IsFormedBase.mono {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {nb : BaseNumbers} {S : Scales} {j j' : ℕ} {Λ Λ' : ℕ → Finset (Site S.size)} {X X' : Finset (Site S.size)} {U W : Config N S.size} (h : K.IsFormedBase hr hG nb S j Λ X U W)
    (hj : j' ≤ j) (hΛ : ∀ l ≤ j', Λ' l ⊆ Λ l) (hX : X' ⊆ X) : K.IsFormedBase hr hG nb S j' Λ' X' U W :=
  ⟨h.1.mono le_rfl hj hΛ hX, h.2.imp fun _ hA _ _ _ _ _ _ 𝔖 h1 h2 ↦ hA 𝔖 (h1.trans hX) fun x hx ↦ ⟨(h2 x hx).1.trans hj, hΛ _ (h2 x hx).1 (h2 x hx).2⟩⟩

/-- **A wide support of a sequence of domains** (Core, `def:support`, `def:evaluation-pairs`(i)): the set `T` is a support for all numbers `M₁ ≤ ML` and `R₂` with `R₂M₁ ≤ M`, as the set `W⁺` of a label. -/
def DomainSeq.IsWideSupport {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (T : Finset (Site S.size)) : Prop :=
  ∀ (eM₁ R₂ : ℕ) (heM₁ : eM₁ ≤ S.mT + S.k), eM₁ ≤ e + 1 → R₂ * S.L ^ eM₁ * S.L ≤ S.L ^ (e + 1) → ∃ W : D.Support eM₁ heM₁ R₂, W.sites = T

/-- The set `W⁺` of a label is a wide support. -/
theorem Label.isWideSupport_supportPlus {C : CubeSystem} {n : ℕ} (ℓ : Label C n) : ℓ.toDomainSeq.IsWideSupport ℓ.supportPlus :=
  fun _ _ h1 h2 h3 ↦ ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le h1 h2 h3

/-- The torus is a wide support. -/
theorem DomainSeq.isWideSupport_univ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) : D.IsWideSupport univ :=
  fun _ _ _ _ _ ↦ ⟨⟨univ, CubeGrid.isUnion_univ, fun x _ _ _ ↦ mem_univ x⟩, rfl⟩

end CoreLean.WilsonLoop

end
