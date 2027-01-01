module

public import CoreLean.WilsonLoop.Core.ChainCentreRegular
public import CoreLean.WilsonLoop.Core.ChainPairGeometry
public import CoreLean.WilsonLoop.Core.PairFlowBase

/-!
# The pairs of the constructions as bases of the first link

Core, `def:chain-base`(i), (iii), `lem:root-base`, `prop:membership-through`: let a chain be centred at a gauge field which is regular on the domain of a pair and in the axial gauge of the new sequence. Then the first link has a centre at the averages of the gauge field, and the base of every pair over this gauge field is a base of the flow
of the first link.

## Main statements

* `MinimiserConstants.IsSame.rootBases_eq`: the conditions on the bases for two equal systems of numbers.
* `HasSupportMovedMinimiser.exists_firstLinkBase`: **the centre and the bases of the first link**.

## References

* Core `def:chain-base`, `lem:root-base`, `prop:first-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedGauge RetainedSmallField Lattices SeqDom SequenceAverages PairConcrete Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- Equal systems of numbers of the minimiser give the same conditions on the bases. -/
theorem MinimiserConstants.IsSame.rootBases_eq {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L} (h : K'.IsSame K) (hr' : G.IsLogRadius r') (hr : G.IsLogRadius r) (hG : G.LieInput) (nb : BaseNumbers) (Kreg : ℝ) (reg : ℕ → ℝ) {C : CubeSystem} {R : ℕ} [NeZero R]
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) : rootBases K' hr' hG nb Kreg reg D₀ = rootBases K hr hG nb Kreg reg D₀ := by
  cases h
  rfl

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The centre and the bases of the first link** (Core, `def:chain-base`(i), (iii), `lem:root-base`, `prop:first-configuration`): let the gauge field `U` of the centre be regular with the constant `α` on `Y ∩ (W⁺ ∪ 𝒵)`, and in the axial gauge of the new sequence, and let `Y₃^∼ ⊆ Y`. Then the averages of `U` have a centre for the first link,
and for every pair of the constructions over `U` on `Y ∩ (W ∪ 𝒵)` the configuration of its base, with its form, is a base of the flow with the constant `A(C_Rα + t_b)`, and so is `U` with the form zero. -/
theorem HasSupportMovedMinimiser.exists_firstLinkBase [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL₀ : 28 ≤ L) (hav : K.a₀v ≤ baseRadius hr hG L) :
    ∃ c A ϱ₀ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd → 0 ≤ nb.ε → nb.ε ≤ c → 0 ≤ nb.η → A * nb.η ≤ nb.ε → ϱ₀ ≤ nb.ϱ → Kd.Cd' * nb.ε ≤ K.a₁v →
      ∀ {eMc : ℕ}, nb.ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {cR CR : ℝ}, K.IsLocalReferenceConstants hG eMc cR CR →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ (1 + ν.βd) / 2 → ν.radius ≤ Kd.Cd * nb.ε → ν.bound = Kd.B₆ →
      -- the chain and its gauge field
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc → 1 ≤ n →
      ∀ {Y Yp : Finset (C.pi n ℓ.ord_le).Idx}, Y.Nonempty → (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆ (C.pi n ℓ.ord_le).unionSites Yp →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Z : ℓ.ChainCentre G} {α : ℝ}, 0 ≤ α → α ≤ cR → (L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r L → 2 * ((L : ℝ) ^ 2 * α) ≤ nb.ε → CR * α ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳)) Z.base ∈ regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳)) hG α →
      (∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x, (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1) m x = 1) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data nb.ε →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd nb.ε (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data (h𝒳.firstLink 𝔫.toBoundaryParams hL Z) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, Z.boxField.toConfig b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig b.1 b.2) →
      ∃ Zr : MinimiserCentre G C.toScales, h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z (CR * α) ∧ Zr.radius = Kd.Cd * nb.ε ∧
        -- the pairs
        ∀ {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) {αr : ℕ → ℝ} {Kreg : ℝ} {reg : ℕ → ℝ} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {σ : PairSize} {p : PairData D₀.toSeqDom N × BaseForms N D₀.toSeqDom}, Q.βd = ν.βd →
        p ∈ formedSet Q ρ (stepRoots hG D₀.toSeqDom αr (rootBases K hr hG nb Kreg reg D₀)) σ → p.1.j = n → (∀ i, p.1.Ω i = C.toScales.toTorus ((h𝒳.chainNewSeq hL).Ω i)) → p.1.X = C.toScales.toTorus ((C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) →
        p.1.U = Z.base.toConfig.cast D₀.size_eq_N0 → ∀ {a tb : ℝ}, 0 ≤ a → a ≤ c → 2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → (∀ l ≤ n, αr l ≤ a) → 0 ≤ tb → tb ≤ c → (∀ i ≤ n, ρ.factor σ n i * ρ.ρ₁ i ≤ tb) → A * (CR * α + tb) ≤ nb.ε → A * (CR * α + tb) ≤ ν.radius →
        (∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase hG ν (SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base) Zr (A * (CR * α + tb))
          ⟨expMul (C.spacing 0 : ℂ) (Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom p.1.X) p.2.base)) Z.base.toConfig, Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom p.1.X) p.2.base), g₀⟩) ∧
        ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase hG ν (SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base) Zr (A * (CR * α + tb)) ⟨Z.base.toConfig, 0, g⟩ := by
  obtain ⟨c, A, ϱ₀, hc, hA, hflow⟩ := hS.exists_isFlowBase_of_mem_formedSet hK hL₀ hav
  refine ⟨c, A, ϱ₀, hc, hA, ?_⟩
  intro nb hKd hε hεc hη hηε hϱ hCd' eMc hϱ' hMc cR CR hR ν hν₀ hν₁ hβ hνr hνb C n ℓ P 𝒳 h𝒳 hL 𝔫 h𝔫 hn Y Yp hY hYp R s z Z α hα hαR hαc hαε hαt hreg hax hdata hcen hbox
  have hCL : C.L = L := h𝔫.L_eq
  have hXT : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X ⊆ (C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳) := inter_subset_inter_right hYp
  obtain ⟨Zr, -, h₂, h₃⟩ := MinimiserConstants.exists_isFirstCentre (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y := Y) (R := R) (s := s) (z := z) (Z := Z) (T := (C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳)) hS hK hMc hR h𝔫 hn hY hν₀ hν₁ hε hCd' hνr hνb hα hαR
    (by rw [hCL]; exact hαc) (by rw [hCL]; exact hαε) hXT hreg hax hdata hcen hbox
  refine ⟨Zr, h₃, h₂.radius_eq, ?_⟩
  intro R₀ _ D₀ αr Kreg reg Q ρ σ p hQ hp hpj hpΩ hpX hpU a tb ha hac haε hαr htb htbc hρ hAε hAν
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hO : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K.M₁_pos
  have hsupp : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsSupport K.eM₁ (hO.eM₁_le_eM.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) K.R₂ :=
    isSupport_firstSetting (h𝒳 := h𝒳) (hL := hL) (Y := Y) (𝔟 := 𝔫.toBoundaryParams) hM₁ hO.eM₁_le_eM hO.R₂_mul_M₁_le
  have hfit : K.Fits (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D' := K.fits_of_le (hL := rfl) (heMc := 𝔫.cubeTest.heMc) (hMc := hO.R₂_mul_M₁_le) (hR := by norm_num) (hle := le_rfl) _
  have hpow : C.L ^ 𝔫.toBoundaryParams.eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h𝒳.pairGeometry hL (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) (fun _ ↦ Subset.rfl) (V := (C.pi n ℓ.ord_le).unionSites Yp) (hXT.trans inter_subset_left) (eMc := 𝔫.toBoundaryParams.eMc) (eM₁ := K.eM₁) (R₂ := K.R₂)
    𝔫.toBoundaryParams.eMc_add_two_le hO.eM₁_le_eMc hO.R₂_mul_M₁_le
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at h₂
  exact hflow (nb := nb) hKd hε hεc hη hηε hϱ (C := C) rfl (hϱ'.trans (by exact_mod_cast Nat.mul_le_mul_left 27 hpow)) (hMc.trans hpow) (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) (ν := ν) hfit (hϱ.trans hϱ') hMc le_rfl hν₀ hν₁ hβ
    hsupp (V := Z.base) (Z := Zr) (t := CR * α) h₃.isReferenceField h₃.nonneg hαt h₃.isReferenceCentre h₂ D₀ (α := αr) (Kreg := Kreg) (reg := reg) (Q := Q) (ρ := ρ) (s := σ) (p := p) hQ hp (n := n) (Ωp := (h𝒳.chainNewSeq hL).Ω) (X₀ := (C.pi n ℓ.ord_le).unionSites Yp ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳))
    hpj hpΩ hpX hpU (a := a) (tb := tb) ha hac haε hαr htb htbc hρ (fun x _ ↦ g₁ x) (fun l _ ↦ g₂ l) g₃ g₄ g₅ hAε hAν

end CoreLean.WilsonLoop

end
