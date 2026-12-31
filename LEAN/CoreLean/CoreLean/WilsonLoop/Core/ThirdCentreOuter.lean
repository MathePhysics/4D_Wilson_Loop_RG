module

public import CoreLean.WilsonLoop.Core.ThirdCentreComparison
public import CoreLean.WilsonLoop.Core.ThirdGluedOuter
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# The outer representative over the real third configuration

Core `prop:third-pair` and `prop:membership-chain`(a), (b). We use the fixed
gauge of the comparison at zero throughout the segment.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms Blocks LatticeKappa

variable {C : CubeSystem} {he₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]
  {N : ℕ} [NeZero N] {G : GaugeGroup N} {X : Finset (Site C.size)}
  {j e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {β CJ : ℝ} {d ρ₀ ρ₁ m : ℕ → ℝ}

/-- Apply the comparison of `thirdCentreComparison` to the family obtained
by `exists_family_of_isExcessOn`. The field of the resulting explicit
conditions is the centre itself (Core `prop:third-pair`). -/
theorem thirdCentreOuter (D₀ : DomainSeq C.toScales C.eM he₀ R₀)
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {U U₁ : Config N C.size} {H : Form1 N C.size} {p : Site C.size → ℝ}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {r : ℕ} (hX : IsCubeUnion D₀.toSeqDom
      (((2 * r + 1 : ℕ) : ℝ) * a0 D₀.toSeqDom) (C.toTorus X))
    (hN : 8 < SequenceAverages.N0 D₀.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    (hΩ : Ω 0 = Set.univ) (hj : j ≤ D₀.toSeqDom.k)
    (hs₀ : ∀ i ≤ j, Real.sqrt N * (d i * ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hJ : 0 < CJ) (hU₁ : IsGField G U₁) (hg : ∀ x, g x ∈ G.carrier)
    (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie)
    (hm : EqOnBondsIn X (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U))
    (hp : ∀ x ∈ X, unitNorm U H (D.spacingAt x) x ≤ p x)
    (hs : ∀ i ≤ j, m i ∈ Set.Icc 0 (1 / 1024))
    (hl : ∀ x ∈ X, ∀ i, InLayer D₀.toSeqDom Ω j i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ X,
        dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤
          C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i)
    {W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ℂ → BaseForms N D₀.toSeqDom}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus X) F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G (C.toTorus X) (F x))
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D₀.toSeqDom G β Ω j (C.toTorus X) d ρ₀ ρ₁ CJ
        (W z) (current (aC D₀.toSeqDom) hG (W z)) (U.cast D₀.size_eq_N0)
        (F z).A (F z).K (F z).ψ (F z).p) :
    let h₀ := fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)
    let W' := fun z ↦ (W z).gauge h₀
    let F' := fun z ↦ (F z).thirdChanged (U.cast D₀.size_eq_N0)
      ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 H) h₀
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus X) F' (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W' x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G (C.toTorus X) (F' x)) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D₀.toSeqDom G β Ω j (C.toTorus X) (fun _ ↦ 1)
        (fun i ↦ d i * ρ₀ i + 10 * m i) (fun i ↦ d i * ρ₁ i + 10 * m i) CJ
        (W' z) (current (aC D₀.toSeqDom) hG (W' z)) (U₁.cast D₀.size_eq_N0)
        (F' z).A (F' z).K (F' z).ψ (F' z).p := by
  intro h₀ W' F'
  have hV : IsGField G ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) :=
    (isGField_cast _).2 (Config.gauge_mem hU₁ (fun x ↦ inv_mem (hg x)))
  have hsize := thirdCentreFieldSize D₀ hp hs hl
  have hb := D₀.ef_preimage_toTorus X
  have hlie (μ x) (hx : x ∈ bondsOf (fineSet D₀.toSeqDom (C.toTorus X)) μ) :
      Form1.cast D₀.size_eq_N0 H μ x ∈ G.lie := by
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    rw [Form1.cast_apply_cast]
    exact hH (μ, x) ((cast_mem_bondsOf_fineSet_iff hb).1 hx)
  have heq (μ x) (hx : x ∈ bondsOf (fineSet D₀.toSeqDom (C.toTorus X)) μ) :
      (U₁.gauge g⁻¹).cast D₀.size_eq_N0 μ x =
        expMul (aC D₀.toSeqDom) (Form1.cast D₀.size_eq_N0 H) (U.cast D₀.size_eq_N0) μ x := by
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    rw [D₀.aC_toSeqDom, ← expMul_cast, Config.cast_apply_cast, Config.cast_apply_cast]
    exact hm (μ, x) ((cast_mem_bondsOf_fineSet_iff hb).1 hx)
  have h := thirdOuterField (S := D₀.toSeqDom) (h₀ := h₀) (m := m) hG hGc hX hN hβ hΩ hj
    hs₀ hs₁ hJ hV hlie heq hsize (fun _ _ _ _ ↦ le_rfl) (fun _ ↦ hg _) hW hF hr hE
  have eg : ((U₁.gauge g⁻¹).cast D₀.size_eq_N0).gauge h₀ = U₁.cast D₀.size_eq_N0 := by
    rw [show h₀ = fun x ↦ g (Site.cast D₀.size_eq_N0.symm x) from rfl,
      ← Config.cast_gauge, Config.gauge_gauge, mul_inv_cancel, Config.gauge_one]
  refine ⟨h.1, h.2.1, h.2.2.1, fun y hy ↦ ?_⟩
  have hc := h.2.2.2 y hy
  dsimp only at hc
  rw [eg] at hc
  exact hc

end CoreLean.WilsonLoop
