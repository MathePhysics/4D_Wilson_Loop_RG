module

public import CoreLean.WilsonLoop.Core.CentreOuterFamily
public import CoreLean.WilsonLoop.Core.ZoneReadFamily

/-!
# The outer hypotheses of the glued family

Core, `prop:third-pair`, `prop:membership-chain`: the third configuration of the argument is a family over the gauge field `U` outside the old region. The glued family is a family over the real centre `U₁`.
We change the gauge field, `centreOuterFamily`, and read the result on the outer set of the zone. Near the transition the form of the argument is measured in the unit `a_h` in place of `a_n` and is small
there (`prop:third-pair`(iii)); this is a second bound of the same family.

* `centreOuterInputs`: the hypotheses of `zoneReadFamily` on the outer representation.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {he₀ : C.eM ≤ C.mT} {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}
  {D₀ : DomainSeq C.toScales C.eM he₀ R₀} {P : ZoneSetup D₀ G}

/-- **The outer hypotheses of the glued family** (`prop:third-pair`, `prop:membership-chain`): from a holomorphic family over `U` with the explicit conditions and the Hölder bound of the radii
`ρ.narrow σ` on `T`, with the bounds `r₀`, `r₁` in the unit `a_h` on the set `T'` around the transition, and from the real field `H` with `U₁^{g⁻¹} = e^{ia₀H}U`. -/
theorem ZoneSetup.IsThirdZone.centreOuterInputs {W₂ X Y : Finset (Site C.size)} {w n h : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ} {Λ : ℕ → Finset (Site C.size)} {U₁ : Config N C.size}
    (H : P.IsThirdZone W₂ X Y w n n h ρ θb K b q s β Λ U₁) (hGc : G.carrier ≤ G.complexified) {σ β' : ℝ} {m l room : ℕ → ℝ} (hρ : ρ.IsValid N D₀.toSeqDom.L) (hρβ : 0 < ρ.β)
    (hq : CentreOuterNumbers ρ σ n m l room) (hroom : ∀ i ≤ n, zoneReserve ρ n i ≤ room i) (hh : h ≤ n)
    {T T' : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {TT TN O : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toTorus (Λ i)) (hTT : TT = C.toTorus T) (hTN : TN = C.toTorus T') (hO : O = C.toTorus P.O)
    {U : Config N C.size} {𝔥 : Form1 N C.size} {p : Site C.size → ℝ} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r r' : ℕ}
    (hX : IsCubeUnion D₀.toSeqDom (((2 * r + 1 : ℕ) : ℝ) * a0 D₀.toSeqDom) (C.toTorus T)) (hX' : IsCubeUnion D₀.toSeqDom (((2 * r' + 1 : ℕ) : ℝ) * a0 D₀.toSeqDom) (C.toTorus T'))
    (hβ' : β' ≤ 1)
    (hs₀ : ∀ i ≤ n, Real.sqrt N * ((ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ n, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i ≤ 1 / 64)
    (hU : IsGField G U) (hU₁ : IsGField G U₁) (hg : ∀ x, g x ∈ G.carrier) (hH : ∀ b ∈ bondsIn (T ∪ T'), 𝔥 b.1 b.2 ∈ G.lie)
    (hm : EqOnBondsIn (T ∪ T') (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 U)) (hp : ∀ x ∈ T ∪ T', unitNorm U 𝔥 (D.spacingAt x) x ≤ p x)
    (hl : ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ T, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i)
    (hlb : ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x 𝔥 (l i))
    -- around the transition, in the unit `a_h`
    {r₀ r₁ m' : ℝ} (hm' : m' ∈ Set.Icc 0 (1 / 1024)) (hr₀ : r₀ + 10 * m' ≤ q) (hr₁ : r₁ + 10 * m' ≤ q) (hr₀' : Real.sqrt N * r₀ ≤ 1 / 512) (hr₁' : r₁ ≤ 1 / 64)
    (hln : ∀ x ∈ T', h ≤ D.toDomSeq.sc x ∧ ∀ y ∈ T', dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing h → C.spacing h / D.spacingAt y * p y ≤ m')
    (hT : P.O ⊆ T) (hZ : P.Z ⊆ T') (hE : ∀ x ∈ P.E, ∀ μ ν, plaqCorners x μ ν ⊆ T')
    (hlz : ∀ x ∈ P.Z, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.Z i → i ≤ h ∧ C.spacing i / C.spacing h * q ≤ innerNu ρ K * ρ.ρ₀ i)
    -- the family over `U`
    {W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ℂ → BaseForms N D₀.toSeqDom}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) TT F (y * Complex.I) ∧ FormsAnalyticAt (S := D₀.toSeqDom) TN F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G TT (F x) ∧ FormsReal (S := D₀.toSeqDom) G TN (F x))
    (hfar : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n TT ((ρ.narrow σ).factor .large n) (ρ.narrow σ).ρ₀ (ρ.narrow σ).ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hnear : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β (fun _ ↦ Set.univ) h TN (fun _ ↦ 1) (fun _ ↦ r₀) (fun _ ↦ r₁) ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hEH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n TT (fun i ↦ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hA : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ x', d1 x x' ≤ C.L ^ i → unitNorm U (Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A) (C.spacing i) x' ≤ 1 / 128) :
    let V := fun z ↦ (W z).cast D₀.size_eq_N0.symm
    let F' := fun z ↦ (F z).thirdChanged (U.cast D₀.size_eq_N0) ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 𝔥) (fun x ↦ g (Site.cast D₀.size_eq_N0.symm x))
    let A := fun z ↦ Form1.cast D₀.size_eq_N0.symm (F' z).A
    let E := fun z ↦ (⟨(F' z).K, (F' z).ψ, (F' z).p⟩ : SecondEntryForms N (SequenceAverages.N0 D₀.toSeqDom)).cast D₀.size_eq_N0.symm
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Holds P.O P.dO ((V (y * Complex.I)).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧
      P.Holds P.Z P.dOZ ((V (y * Complex.I)).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧ ∀ x ∈ P.E, unitNorm P.U (A (y * Complex.I)) (C.spacing P.h) x ≤ 2 * q) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n O (fun i ↦ (ρ.factor .large n i - room i) * ρ.ρ₁ i) (P.U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (A (y * Complex.I)))) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ ((V z).gauge g μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ a ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z a.1 a.2) (y * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (E z).offDiag) (y * Complex.I)) ∧
    ∀ᶠ x : ℝ in 𝓝 0, IsGField G ((V x).gauge g) ∧ (∀ a ∈ bondsIn P.O, A x a.1 a.2 ∈ G.lie) ∧ (E x).offDiag.IsRealOn G P.O := by
  intro V F' A E
  subst hTT hTN hO
  have hanti (i) (hi : i < n) : Ω (i + 1) ⊆ Ω i := by
    rw [hΩ, hΩ, ← H.layers]
    exact C.toScales.toTorus_mono (P.anti i (hi.trans_eq H.scale.symm))
  have h0 : Ω 0 = Set.univ := by rw [hΩ, ← H.layers, P.zero]; exact C.toScales.toTorus_univ
  have hnk : n ≤ D₀.toSeqDom.k := H.scale ▸ P.scale
  have hβ : β ∈ Set.Icc 0 1 := H.exponent ▸ P.exponent
  have hsub : bondsIn T ⊆ bondsIn (T ∪ T') := bondsIn_mono Finset.subset_union_left
  have hsub' : bondsIn T' ⊆ bondsIn (T ∪ T') := bondsIn_mono Finset.subset_union_right
  have far := centreOuterFamily (D := D) (X := T) (Y := C.toTorus T) (Ω := Ω) (U := U) (U₁ := U₁) (H := 𝔥) (p := p) (g := g) (r := r) (W := W) (F := F) (β := β) (β' := β') (m := m) (l := l) (q := room)
    D₀ P.lie hGc hρ hρβ hq rfl hX P.size hβ hβ' h0 hanti hnk hs₀ hs₁ hU hU₁ hg (fun b hb ↦ hH b (hsub hb)) (fun b hb ↦ hm b (hsub hb)) (fun x hx ↦ hp x (Finset.mem_union_left _ hx)) hl hlb hW
    (fun y hy ↦ (hF y hy).1) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩) hfar hEH hA
  have top (x : Site C.size) (i : ℕ) (hi : InLayer D₀.toSeqDom (fun _ ↦ Set.univ) h i (x.cast D₀.size_eq_N0)) : i = h := hi.le.eq_or_lt.resolve_right (fun hlt ↦ hi.notMem hlt (Set.mem_univ _))
  have near := thirdCentreOuter (D := D) (X := T') (j := h) (d := fun _ ↦ 1) (ρ₀ := fun _ ↦ r₀) (ρ₁ := fun _ ↦ r₁) (m := fun _ ↦ m') (CJ := ρ.CJ) (β := β) (Ω := fun _ ↦ Set.univ) (U := U) (U₁ := U₁)
    (H := 𝔥) (p := p) (g := g) (r := r') (W := W) (F := F) D₀ P.lie hGc hX' P.size hβ rfl (hh.trans hnk) (fun i _ ↦ by rw [one_mul]; exact hr₀') (fun i _ ↦ by rw [one_mul]; exact hr₁')
    (zero_lt_one.trans_le hρ.one_le_CJ) hU₁ hg (fun b hb ↦ hH b (hsub' hb)) (fun b hb ↦ hm b (hsub' hb)) (fun x hx ↦ hp x (Finset.mem_union_right _ hx)) (fun _ _ ↦ hm')
    (fun x hx i hi ↦ by obtain rfl := top x i hi; exact hln x hx) hW (fun y hy ↦ (hF y hy).2) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hnear
  have eV (z : ℂ) : ((V z).gauge g).cast D₀.size_eq_N0 = (W z).gauge (fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)) := by
    rw [Config.cast_gauge]
    refine congrArg₂ Config.gauge ?_ rfl
    unfold V
    rw [Config.cast_cast, Config.cast_rfl]
  have out := H.thirdPairOuter (D := D₀) (T := T) (T' := T') (V := fun z ↦ (V z).gauge g) (F := F') (r₀ := fun _ ↦ 1 * r₀ + 10 * m') (r₁ := fun _ ↦ 1 * r₁ + 10 * m') (rs := room) hρ rfl hroom hT hZ hE
    (by rw [one_mul]; exact hr₀) (by rw [one_mul]; exact hr₁) hlz (fun y hy ↦ by simp only [eV]; exact far.1 y hy) far.2.1 (far.2.2.1.mono fun x hx ↦ ⟨by rw [eV]; exact hx.1, hx.2⟩)
    (fun y hy ↦ by
      dsimp only
      rw [eV, H.exponent, H.coefficient, H.scale, H.centre, H.layers, ← funext hΩ]
      exact far.2.2.2.1 y hy)
    (fun y hy ↦ by
      dsimp only
      rw [eV, H.exponent, H.coefficient, H.centre]
      exact near.2.2.2 y hy)
  refine ⟨out.1, fun y hy ↦ ?_, out.2.1, out.2.2⟩
  have eA : Form1.cast D₀.size_eq_N0 (A (y * Complex.I)) = (F' (y * Complex.I)).A := by
    unfold A
    rw [Form1.cast_cast, Form1.cast_rfl]
  rw [eA, H.centre]
  intro i x hi μ ν x' γ h₁ h₂ h₃ h₄
  refine far.2.2.2.2 y hy i x hi μ ν x' γ (fun a ha κ' l' ↦ ?_) h₂ h₃ h₄
  exact (h₁ a ha κ' l').mono fun v (hv : D₀.toSeqDom.ef v ∈ C.toTorus P.O) ↦ C.toScales.toTorus_mono hT hv

end CoreLean.WilsonLoop

end
