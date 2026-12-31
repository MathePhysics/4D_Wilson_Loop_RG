module

public import CoreLean.WilsonLoop.Core.CentreOuterHolder
public import CoreLean.WilsonLoop.Core.CentreOuterRadii
public import CoreLean.WilsonLoop.Core.ThirdCentreOuter

/-!
# The outer family over the real centre

Core, `prop:third-pair`, `prop:membership-chain`: outside the old region the pair of the third configuration is a family over the gauge field `U` of the argument. Near the old region it is read over the
real centre `U₁ = c₁[U, 0, 0]`, the third configuration of the gauge field `U` itself, and `U₁^{g⁻¹} = e^{ia₀H}U` with the excess `H` of this one pair. The family over `U₁` has the bounds of the family
over `U` plus multiples of the bounds of `H`. The family over `U` is taken with the radii `ρ.narrow σ`, which leave the part `(1 - σ)ϰ2^{-(n-i)}` of the room for `H` and for the transition to the inner
family.

* `CentreOuterNumbers`: the conditions on the bounds of `H`.
* `centreOuterFamily`: the family over `U₁`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {he₀ : C.eM ≤ C.mT} {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}

/-- **The conditions on the excess `H` of the real centre** in the layers `i ≤ n`: `m_i` bounds `H` with its first differences, `l_i` moreover the modulus of the first differences, and `q_i` is the part
of the factor which is left for the transition. The right sides are the part of the room which the radii `ρ.narrow σ` leave, so the conditions hold together if `m_i` and `l_i` are small multiples of
`2^{-(n-i)}ρ_{1,i}` and `2^{-(n-i)}ρ_{0,i}`. -/
structure CentreOuterNumbers (ρ : StepRadii) (σ : ℝ) (n : ℕ) (m l q : ℕ → ℝ) : Prop where
  share : 0 < σ ∧ σ ≤ 1
  size : ∀ i ≤ n, m i ∈ Set.Icc 0 (1 / 1024) ∧ 0 ≤ l i ∧ l i < 1 / 256
  plaquette : ∀ i ≤ n, 10 * m i + q i * ρ.ρ₀ i ≤ (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * ρ.ρ₀ i
  form : ∀ i ≤ n, 10 * m i + q i * ρ.ρ₁ i ≤ (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * ρ.ρ₁ i
  modulus : ∀ i ≤ n, 12600 * l i + q i * ρ.ρ₁ i ≤ (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * ρ.ρ₁ i

/-- **The outer family over the real centre** (`prop:third-pair`, `prop:membership-chain`): a holomorphic family over `U` with the explicit conditions and the Hölder bound of the radii `ρ.narrow σ` on
`X` is a family over `U₁` with the factors `c⁺_{n,i} - q_i` and the radii `ρ`. -/
theorem centreOuterFamily (D₀ : DomainSeq C.toScales C.eM he₀ R₀) (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) {n : ℕ} {ρ : StepRadii} {σ β β' : ℝ} {m l q : ℕ → ℝ}
    (hρ : ρ.IsValid N D₀.toSeqDom.L) (hρβ : 0 < ρ.β) (hq : CentreOuterNumbers ρ σ n m l q) {X : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} (hY : Y = C.toTorus X)
    {U U₁ : Config N C.size} {H : Form1 N C.size} {p : Site C.size → ℝ} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r : ℕ}
    (hX : IsCubeUnion D₀.toSeqDom (((2 * r + 1 : ℕ) : ℝ) * a0 D₀.toSeqDom) (C.toTorus X)) (hN : 8 < SequenceAverages.N0 D₀.toSeqDom) (hβ : β ∈ Set.Icc 0 1) (hβ' : β' ≤ 1)
    (hΩ : Ω 0 = Set.univ) (hanti : ∀ i < n, Ω (i + 1) ⊆ Ω i) (hn : n ≤ D₀.toSeqDom.k)
    (hs₀ : ∀ i ≤ n, Real.sqrt N * ((ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ n, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i ≤ 1 / 64)
    (hU : IsGField G U) (hU₁ : IsGField G U₁) (hg : ∀ x, g x ∈ G.carrier) (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie)
    (hm : EqOnBondsIn X (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U)) (hp : ∀ x ∈ X, unitNorm U H (D.spacingAt x) x ≤ p x)
    (hl : ∀ x ∈ X, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ X, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i)
    (hlb : ∀ x ∈ X, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x H (l i))
    {W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ℂ → BaseForms N D₀.toSeqDom}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) Y F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G Y (F x))
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n Y ((ρ.narrow σ).factor .large n) (ρ.narrow σ).ρ₀ (ρ.narrow σ).ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) hG (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hEH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n Y (fun i ↦ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hA : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ x', d1 x x' ≤ C.L ^ i → (∀ κ l, plaqCorners x' κ l ⊆ X) → unitNorm U (Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A) (C.spacing i) x' ≤ 1 / 128) :
    let h₀ := fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)
    let W' := fun z ↦ (W z).gauge h₀
    let F' := fun z ↦ (F z).thirdChanged (U.cast D₀.size_eq_N0) ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 H) h₀
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) Y F' (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W' x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G Y (F' x)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n Y (fun i ↦ ρ.factor .large n i - q i) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W' (y * Complex.I))
      (current (aC D₀.toSeqDom) hG (W' (y * Complex.I))) (U₁.cast D₀.size_eq_N0) (F' (y * Complex.I)).A (F' (y * Complex.I)).K (F' (y * Complex.I)).ψ (F' (y * Complex.I)).p) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n Y (fun i ↦ (ρ.factor .large n i - q i) * ρ.ρ₁ i) (U₁.cast D₀.size_eq_N0) (F' (y * Complex.I)).A := by
  intro h₀ W' F'
  subst hY
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hv := hρ.narrow hρβ hq.share.1 hq.share.2
  have e₀ : ∀ i, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₀ i = ρ.factor .large n i * ρ.ρ₀ i - (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * ρ.ρ₀ i := fun i => hρ.narrow_large hρβ hq.share.1 hq.share.2 n i (ρ.ρ₀ i)
  have e₁ : ∀ i, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i = ρ.factor .large n i * ρ.ρ₁ i - (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * ρ.ρ₁ i := fun i => hρ.narrow_large hρβ hq.share.1 hq.share.2 n i (ρ.ρ₁ i)
  obtain ⟨c₁, c₂, c₃, c₄⟩ := thirdCentreOuter (D := D) (j := n) (d := (ρ.narrow σ).factor .large n) (ρ₀ := (ρ.narrow σ).ρ₀) (ρ₁ := (ρ.narrow σ).ρ₁) (m := m) (CJ := ρ.CJ) (β := β) D₀ hG hGc hX hN hβ hΩ hn hs₀ hs₁ hCJ
    hU₁ hg hH hm hp (fun i hi => (hq.size i hi).1) hl hW hF hr hE
  refine ⟨c₁, c₂, c₃, fun y hy => ?_, fun y hy => ?_⟩
  · refine (c₄ y hy).mono_products hβ.1 hΩ hanti subset_rfl (fun i hi => ?_) (fun i hi => ?_) hCJ.le
    · rw [one_mul, e₀ i, sub_mul]
      linarith only [hq.plaquette i hi]
    · rw [one_mul, e₁ i, sub_mul]
      linarith only [hq.form i hi]
  · obtain ⟨A, hAdef⟩ : ∃ A : Form1 N C.size, A = Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A := ⟨_, rfl⟩
    have hA' : (F (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 A := by
      rw [hAdef]
      funext μ x
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq, Site.cast_cast_symm]
    have hh : ∀ i, 0 ≤ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i := fun i => mul_nonneg (layerFactorPlus_nonneg (θ := (ρ.narrow σ).θ) (β := (ρ.narrow σ).β) (by linarith only [hv.half_le]) hv.lt_one.le hv.β_nonneg (by linarith only [hv.β_le]) n i) (hv.ρ₁_nonneg i)
    have key := centreOuterHolder (β := β') (n := n) (O := X) (U := U) (U₁ := U₁) (g := g) (A := A) (H := H) (h := fun i ↦ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i) (l := l) D₀ rfl hU hg hβ' hm hh
      (fun i hi => (hq.size i hi).2.2) (fun i hi x hx hxi => ⟨hlb x hx i hxi, fun x' hx' hc => hAdef ▸ hA y hy x hx i hxi x' hx' hc⟩) (hA' ▸ hEH y hy)
    have hform : (F' (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) A (-H))) := by
      change AdF1 h₀ (movedForm (a0 D₀.toSeqDom) (F (y * Complex.I)).A (-(Form1.cast D₀.size_eq_N0 H))) = _
      rw [hA', D₀.a0_toSeqDom]
      funext μ x
      rw [Form1.cast_apply_eq]
      change Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) (Form1.cast D₀.size_eq_N0 A) (-(Form1.cast D₀.size_eq_N0 H)) μ x) =
        Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) A (-H) μ (x.cast D₀.size_eq_N0.symm))
      rw [movedForm_apply, movedForm_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Form1.cast_apply_eq, Form1.cast_apply_eq]
    rw [hform]
    intro i x hi μ ν x' γ h1 h2 h3 h4
    refine (key i x hi μ ν x' γ h1 h2 h3 h4).trans ?_
    have h5 : (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i ≤ 1 := (hs₁ i hi.le).trans (by norm_num)
    have h6 : 600 * l i * (1 + 20 * ((ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i)) ≤ 600 * l i * 21 := mul_le_mul_of_nonneg_left (by linarith only [h5]) (mul_nonneg (by norm_num) (hq.size i hi.le).2.1)
    have h7 := e₁ i
    beta_reduce
    rw [sub_mul]
    linarith only [h6, h7, hq.modulus i hi.le]

end CoreLean.WilsonLoop

end
