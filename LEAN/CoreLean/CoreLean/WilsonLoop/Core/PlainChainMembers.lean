module

public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.LinkStepFamily
public import CoreLean.WilsonLoop.Core.PlainChainAtCentre
public import CoreLean.WilsonLoop.Core.PlainChainFar

/-!
# The plain chain over a family of configurations

Let the averages of a family of configurations be small moves of those of the base, holomorphic along the segment from `-i` to `i`, and real at the real members. The three links of the plain chain keep these properties.

## Main definitions

* `DomainSeq.IsAverageFamily`: the averages of a family near those of a gauge field.

## Main statements

* `DomainSeq.exists_isAverageFamily_of_isFamilyMoveOn`: the averages of a family of moves.
* `MinimiserConstants.IsMinimalOrbit.exists_averageFamily_link`: one link without chain field.
* `MinimiserConstants.IsMinimalOrbit.exists_plainChain_members`: the plain chain.

## References

* Core, `def:plain-chain`, `prop:chain-membership`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Finset Label
open scoped Topology Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a family near those of a gauge field** (Core, `prop:chain-membership`(iii)): at every bond of `T^{(i)}` which meets `Ω_i` and whose blocks lie in `T`, the averages of `X(z)` are moves of those of `F` by at most `θ` on the segment from `-i` to `i`, holomorphic there, and real at the real `z` near zero. -/
structure DomainSeq.IsAverageFamily {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (F : GField G S.size) (X : ℂ → Config N S.size) (θ : ℝ) (T : Finset (Site S.size)) : Prop where
  move : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ T → G.IsMoveOn {b} ((Data.averages hr F).toComplex i) θ (S.complexAverages (X (y * Complex.I)) i)
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ T → AnalyticAt ℂ (fun z ↦ (S.complexAverages (X z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ T → S.complexAverages (X x) i b.1 b.2 ∈ G.carrier

omit [CompactSpace G.carrier] in
/-- A moved configuration with larger bounds. -/
theorem DomainSeq.IsMovedConfig.mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {U₀ : GField G S.size} {t t' s s' : ℝ} {U : Config N S.size} (h : D.IsMovedConfig U₀ t s U) (ht : t ≤ t') (hs : s ≤ s') : D.IsMovedConfig U₀ t' s' U := by
  obtain ⟨F, w, hF, h₁, h₂, h₃⟩ := h
  exact ⟨F, w, hF, fun μ x ↦ (h₁ μ x).trans ht, fun ν μ x ↦ (h₂ ν μ x).trans ht, fun x ↦ (h₃ x).trans hs⟩

/-- A family with a larger bound. -/
theorem DomainSeq.IsAverageFamily.mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {F : GField G S.size} {X : ℂ → Config N S.size} {θ θ' : ℝ} {T : Finset (Site S.size)} (h : D.IsAverageFamily hr F X θ T) (hθ : θ ≤ θ') : D.IsAverageFamily hr F X θ' T where
  move y hy i hi b hb hbT := (h.move y hy i hi b hb hbT).mono subset_rfl hθ
  analytic := h.analytic
  real := h.real

/-- **The averages of a family of moves** (Core, `prop:chain-membership`(iii), `lem:average-domain`): there are `c > 0` and `A ≥ 1`, depending on `G`, `r_G`, and `L` only, such that the averages of a family `IsFamilyMoveOn` over `U₀` without transformation, with a constant `0 ≤ ρ ≤ c`, are near those of every gauge field which is `U₀` on `T`, with the bound `Aρ`. -/
theorem DomainSeq.exists_isAverageFamily_of_isFamilyMoveOn [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {T : Finset (Site S.size)} {U₀ F : GField G S.size} {A₀ H : ℂ → Form1 N S.size} {X : ℂ → Config N S.size} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ c →
      restrict T U₀ = restrict T F → D.IsFamilyMoveOn G ρ T U₀ A₀ H (fun _ _ ↦ 1) X → D.IsAverageFamily hr F X (A * ρ) T := by
  obtain ⟨c₁, A, hc₁, hA, H₁⟩ := DomainSeq.exists_isMoveOn_averages_of_isComplexMoveOn (N := N) (G := G) hr hG L
  obtain ⟨c₂, hc₂, H₂⟩ := DomainSeq.exists_analytic_averages (N := N) (G := G) hr hG L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro S hS hmT e he R _ D hRM T U₀ F A₀ H X ρ hρ hρc hUF h
  obtain ⟨g₁, g₂⟩ := H₂ hS hmT hRM (h.mono (hρc.trans (min_le_right _ _)))
  refine ⟨fun y hy i hi b hb hbT ↦ ?_, g₁, g₂⟩
  intro b' hb'
  obtain rfl := Finset.mem_singleton.1 hb'
  obtain ⟨Y, hY, hYn, hYe⟩ := H₁ hS hmT D hRM hρ (hρc.trans (min_le_left _ _)) (h.isComplexMoveOn y hy).self_of_nhds hi hb hbT b' (Finset.mem_singleton_self b')
  have e : (Data.averages hr U₀).toComplex i b'.1 b'.2 = (Data.averages hr F).toComplex i b'.1 b'.2 := congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Data.averages_apply_congr_of_restrict_eq hUF hi hbT)
  exact ⟨Y, hY, hYn, by rw [hYe, e]⟩

variable [NeZero N] [ConnectedSpace G.carrier] {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **One link without chain field for a family** (Core, `def:plain-chain`, `prop:chain-membership`(iii)): there are `c > 0`, `ϱ`, and `A ≥ 1`, depending on the numbers of the minimisers only, with the following property. Let `Z` be the centre at the data which are the averages of `E` on the inner bonds and those of `F` on the outer ones, regular with the constant `0 < ε ≤ c`. Let the averages of `U(z)` be near those of `E` at the inner bonds and those of `X(z)` near those of `F` at the outer ones, both with the bound `η ≤ ε/18`. Then the data of the link are moves of those of `Z` by at most `η`, its configurations are moved configurations of the field of `Z` with the bounds `Aη`, and their averages are near those of this field with the bound `Aη`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_averageFamily_link (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 < ε → ε ≤ c →
      ∀ {e₀ R₀ : ℕ} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D₀ : DomainSeq S e₀ he₀ R₀} {E F : GField G S.size} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites Z.data ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z → Z.data = D₀.realLinkData hr (Data.averages hr E) F →
      ∀ {e₁ R₁ e₂ R₂ : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂} {T₁ T₂ : Finset (Site S.size)} {U X : ℂ → Config N S.size} {η : ℝ}, 0 ≤ η → 18 * η ≤ ε → D₁.IsAverageFamily hr E U η T₁ → D₂.IsAverageFamily hr F X η T₂ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W.sites → b ∈ D₀.layerBonds i hi → b ∈ S.bondsMeeting i hi (D₁.Ω i) ∧ S.bondCells hi b ⊆ T₁) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W.sites → b ∉ D₀.layerBonds i hi → b ∈ S.bondsMeeting i hi (D₂.Ω i) ∧ S.bondCells hi b ⊆ T₂) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (D₀.linkData (S.complexAverages (U (y * Complex.I))) 0 (X (y * Complex.I)) i)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, D.IsMovedConfig Z.field (A * η) (A * η) (D₀.linkMinimiser D hG W.sites Z (S.complexAverages (U (y * Complex.I))) 0 (X (y * Complex.I)))) ∧
      D.IsAverageFamily hr Z.field (fun z ↦ D₀.linkMinimiser D hG W.sites Z (S.complexAverages (U z)) 0 (X z)) (A * η) W.sites := by
  obtain ⟨c, ϱ, A, hc, hA, H⟩ := hK.exists_linkStep_family hS
  refine ⟨c, ϱ, A, hc, hA, ?_⟩
  intro S hmT e he R _ D hD hϱ hMe hR heM₁ W ε hε hεc e₀ R₀ he₀ _ D₀ E F Z hreg hZ hdata e₁ R₁ e₂ R₂ he₁ he₂ D₁ D₂ T₁ T₂ U X η hη hηε hU hX hin hout
  -- the data of the link on the inner and on the outer bonds
  have hi₀ (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb₀ : b ∈ D₀.layerBonds i hi) : Z.data.toComplex i b.1 b.2 = (Data.averages hr E).toComplex i b.1 b.2 ∧ ∀ z, D₀.linkData (S.complexAverages (U z)) 0 (X z) i b.1 b.2 = S.complexAverages (U z) i b.1 b.2 :=
    ⟨by rw [hdata]; exact congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Data.piecewise_apply_of_mem hi hb₀), fun z ↦ DomainSeq.linkData_of_mem hi hb₀⟩
  have ho₀ (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb₀ : b ∉ D₀.layerBonds i hi) : Z.data.toComplex i b.1 b.2 = (Data.averages hr F).toComplex i b.1 b.2 ∧ ∀ z, D₀.linkData (S.complexAverages (U z)) 0 (X z) i b.1 b.2 = S.complexAverages (X z) i b.1 b.2 :=
    ⟨by rw [hdata]; exact congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Data.piecewise_apply_of_notMem hi hb₀), fun z ↦ by rw [DomainSeq.linkData_zero]; exact ComplexData.piecewise_apply_of_notMem hi hb₀⟩
  have k₁ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (D₀.linkData (S.complexAverages (U (y * Complex.I))) 0 (X (y * Complex.I)) i) := by
    intro y hy i hi b hb
    obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    by_cases hb₀ : b ∈ D₀.layerBonds i hi
    · obtain ⟨g₁, g₂⟩ := hin i hi b hbl hbW hb₀
      obtain ⟨Y, hY, hYn, hYe⟩ := hU.move y hy i hi b g₁ g₂ b (Finset.mem_singleton_self b)
      exact ⟨Y, hY, hYn, by rw [(hi₀ i hi b hb₀).1, (hi₀ i hi b hb₀).2, hYe]⟩
    · obtain ⟨g₁, g₂⟩ := hout i hi b hbl hbW hb₀
      obtain ⟨Y, hY, hYn, hYe⟩ := hX.move y hy i hi b g₁ g₂ b (Finset.mem_singleton_self b)
      exact ⟨Y, hY, hYn, by rw [(ho₀ i hi b hb₀).1, (ho₀ i hi b hb₀).2, hYe]⟩
  have k₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, AnalyticAt ℂ (fun z ↦ (D₀.linkData (S.complexAverages (U z)) 0 (X z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    intro y hy i hi b hb
    obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    by_cases hb₀ : b ∈ D₀.layerBonds i hi
    · obtain ⟨g₁, g₂⟩ := hin i hi b hbl hbW hb₀
      exact (hU.analytic y hy i hi b g₁ g₂).congr (.of_forall fun z ↦ congrArg Units.val ((hi₀ i hi b hb₀).2 z).symm)
    · obtain ⟨g₁, g₂⟩ := hout i hi b hbl hbW hb₀
      exact (hX.analytic y hy i hi b g₁ g₂).congr (.of_forall fun z ↦ congrArg Units.val ((ho₀ i hi b hb₀).2 z).symm)
  have k₃ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, D₀.linkData (S.complexAverages (U x)) 0 (X x) i b.1 b.2 ∈ G.carrier := by
    filter_upwards [hU.real, hX.real] with x h₁ h₂ i hi b hb
    obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    by_cases hb₀ : b ∈ D₀.layerBonds i hi
    · obtain ⟨g₁, g₂⟩ := hin i hi b hbl hbW hb₀
      rw [(hi₀ i hi b hb₀).2]
      exact h₁ i hi b g₁ g₂
    · obtain ⟨g₁, g₂⟩ := hout i hi b hbl hbW hb₀
      rw [(ho₀ i hi b hb₀).2]
      exact h₂ i hi b g₁ g₂
  obtain ⟨h₁, h₂, h₃⟩ := H hmT hD hϱ hMe hR W hε hεc hreg hZ hη hηε (V := fun z ↦ D₀.linkData (S.complexAverages (U z)) 0 (X z)) k₁ k₂ k₃
  exact ⟨k₁, h₁, fun y hy i hi b hb hbW ↦ (h₂ y hy i hi b hb hbW).1, fun y hy i hi b hb hbW ↦ (h₂ y hy i hi b hb hbW).2, h₃⟩

/-- **The plain chain over a family** (Core, `def:plain-chain`, `prop:chain-membership`(iii)): there are `c > 0`, `ϱ`, and `A ≥ 1`, depending on the numbers of the minimisers only, with the following property. Let the data of the three links of the plain chain over the base of `Z` be regular with the constant `0 < ε ≤ c`, and let the configurations `U(z)` be a family of moves of the base on the support of the first link with a constant `ρ`, `Aρ ≤ ε`. Then the third configuration of the plain chain at the centre is regular with the constant `Aε`, those at `U(z)` are moved configurations of it with the bounds `Aρ`, and their averages are near its averages with the bound `Aρ`. The data of the three links at `U(z)` are moves of those of the centres by at most `Aρ`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainChain_members (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃ξ : ℓ.RChoice⦄ (h𝒳 : ℓ.AreSmallOld P ξ.treated) (hL : 28 ≤ C.L) ⦃Y : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams ξ.treated Y.Y₁ ((C.pi n ℓ.ord_le).unionSites Y.Y₂) ((C.pi n ℓ.ord_le).unionSites Y.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y.Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI Zp := h𝒳.plainChainCentre hL 𝔟 Kd ε Y Z
      letI W₃ := (C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion ξ.treated)
      letI W₂ := (C.pi n ℓ.ord_le).unionSites Y.Y₂ ∩ (ℓ.chainOuterRegion P ξ.treated ∩ ℓ.linkSupport)
      letI W₁ := Y.Y₁ ∩ ℓ.linkSupport
      IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)) W₃ ((h𝒳.chainNewSeq hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound).data ε →
      IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)) W₂ (outerSeq[h𝒳, hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound).data ε →
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y.Y₁) W₁ (ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound).data ε →
      ∀ ⦃U : ℂ → Config N C.size⦄ ⦃U₀ : GField G C.size⦄ ⦃A₀ : ℂ → Form1 N C.size⦄ ⦃ρ : ℝ⦄, 0 ≤ ρ → A * ρ ≤ ε → restrict W₃ U₀ = restrict W₃ Z.base → (h𝒳.chainNewSeq hL).IsFamilyMoveOn G ρ W₃ U₀ A₀ (fun _ ↦ 0) (fun _ _ ↦ 1) U →
        restrict W₁ Zp.field₁ ∈ regularFields (ℓ.labelSeqOn 𝔟 Y.Y₁) W₁ 𝔟.hG (A * ε) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, (ℓ.labelSeqOn 𝔟 Y.Y₁).IsMovedConfig Zp.field₁ (A * ρ) (A * ρ) (h𝒳.plainThird hL 𝔟 Y Zp (U (y * Complex.I)))) ∧
        (ℓ.labelSeqOn 𝔟 Y.Y₁).IsAverageFamily 𝔟.hr Zp.field₁ (fun z ↦ h𝒳.plainThird hL 𝔟 Y Zp (U z)) (A * ρ) W₁ ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).layerBonds i hi ∩ C.bondsWithin i hi W₃) (((h𝒳.chainNewSeq hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound).data.toComplex i) (A * ρ) ((h𝒳.chainNewSeq hL).linkData (C.complexAverages (U (y * Complex.I))) 0 (U (y * Complex.I)) i)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).layerBonds i hi ∩ C.bondsWithin i hi W₂) ((outerSeq[h𝒳, hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound).data.toComplex i) (A * ρ) (outerSeq[h𝒳, hL, 𝔟].linkData (C.complexAverages (U (y * Complex.I))) 0 (h𝒳.plainFirst hL 𝔟 Y Zp (U (y * Complex.I))) i)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔟 Y.Y₁).layerBonds i hi ∩ C.bondsWithin i hi W₁) ((ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound).data.toComplex i) (A * ρ) (ℓ.toDomainSeq.linkData (C.complexAverages (U (y * Complex.I))) 0 (h𝒳.plainSecond hL 𝔟 Y Zp (U (y * Complex.I))) i)) := by
  obtain ⟨c₁, ϱ, A₁, hc₁, hA₁, H₁⟩ := hK.exists_averageFamily_link hS
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := DomainSeq.exists_isAverageFamily_of_isFamilyMoveOn (N := N) (G := G) hr hG L
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hCd' : 1 ≤ Kd.Cd' := Kd.one_le_Cd'
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hA₁₀ : 0 ≤ A₁ := zero_le_one.trans hA₁
  have hA₂₀ : 0 ≤ A₂ := zero_le_one.trans hA₂
  have hp₃ : 0 ≤ A₁ * (A₁ * (A₁ * A₂)) := by positivity
  have hp₃₁ : 1 ≤ A₁ * (A₁ * (A₁ * A₂)) := one_le_mul_of_one_le_of_one_le hA₁ (one_le_mul_of_one_le_of_one_le hA₁ (one_le_mul_of_one_le_of_one_le hA₁ hA₂))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 18 * (A₁ * (A₁ * (A₁ * A₂))) + K.B₃ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith only [hA, hp₃₁, hB₃]
  refine ⟨min c₁ (min c₂ (K.a₁v / Kd.Cd')), ϱ, A, by positivity, hA1, ?_⟩
  intro eMc hMc hϱ C 𝔫 h𝔫 n ℓ P ξ h𝒳 hL Y Y' hdom hY₁ Z ε hε hεc hreg₃ hreg₂ hreg₁ U U₀ A₀ ρ hρ hρε hU₀ hfam
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hϱ' : ϱ ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := hϱ.trans (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.toBoundaryParams.eMc) (by norm_num : 0 < 27))
  have hfit (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have hεc₁ : ε ≤ c₁ := hεc.trans (min_le_left _ _)
  have hCdε : Kd.Cd' * ε ≤ K.a₁v := by
    have h : ε ≤ K.a₁v / Kd.Cd' := hεc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (zero_lt_one.trans_le hCd'), mul_comm] at h
  -- the numbers
  have hρA : ρ ≤ A * ρ := le_mul_of_one_le_left hρ hA1
  have hθ₀ : 0 ≤ A₂ * ρ := mul_nonneg hA₂₀ hρ
  have hθ₁ : 0 ≤ A₁ * (A₂ * ρ) := mul_nonneg hA₁₀ hθ₀
  have hθ₂ : 0 ≤ A₁ * (A₁ * (A₂ * ρ)) := mul_nonneg hA₁₀ hθ₁
  have g₁ : A₂ * ρ ≤ A₁ * (A₂ * ρ) := le_mul_of_one_le_left hθ₀ hA₁
  have g₂ : A₁ * (A₂ * ρ) ≤ A₁ * (A₁ * (A₂ * ρ)) := le_mul_of_one_le_left hθ₁ hA₁
  have g₃ : A₁ * (A₁ * (A₂ * ρ)) ≤ A₁ * (A₁ * (A₁ * (A₂ * ρ))) := le_mul_of_one_le_left hθ₂ hA₁
  have g₄ : 18 * (A₁ * (A₁ * (A₁ * (A₂ * ρ)))) ≤ A * ρ := by
    have h : A * ρ = 18 * (A₁ * (A₁ * (A₁ * (A₂ * ρ)))) + K.B₃ * ρ := by rw [hA]; ring
    have h' : 0 ≤ K.B₃ * ρ := mul_nonneg hB₃.le hρ
    linarith only [h, h']
  have g₅ : A₁ * (A₁ * (A₁ * (A₂ * ρ))) ≤ A * ρ := by linarith only [g₄, g₃, hθ₂]
  -- the supports and the domains
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₃ := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second
  have hY₁₂ : Y.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₂ := hdom.subset₁₂
  obtain ⟨W₃, W₂, W₁, hW₃, hW₂, hW₁, hout₂, hout₁⟩ := h𝔟.exists_plainChain_supports hK h𝒳 hL hdom hY₁
  have hX₂₃ : W₂.sites ⊆ W₃.sites := by
    rw [hW₂, hW₃]
    exact inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)
  have hX₁₃ : W₁.sites ⊆ W₃.sites := by
    rw [hW₁, hW₃]
    exact inter_subset_inter (hY₁₂.trans hY₂₃) subset_union_left
  have hΩ₃ (j : ℕ) : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hlayer (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) (W : D.Support K.eM₁ h𝔟.eM₁_le K.R₂) (hWX : W.sites ⊆ W₃.sites) (hΩ : ∀ j, D.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j) (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ D.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi W.sites) :
      b ∈ C.bondsMeeting i hi ((h𝒳.chainNewSeq hL).Ω i) ∧ C.bondCells hi b ⊆ W₃.sites :=
    ⟨Scales.mem_bondsMeeting.2 ((D.mem_layerBonds.1 hb).1.imp (fun h ↦ hΩ i h) fun h ↦ hΩ i h), ((hK.minimiserHyp (hfit D) W).toMinimiserUniquenessHyp.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2).trans hWX⟩
  have hmeet {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {Ω : Finset (Site C.size)} (h : C.bondCells hi b ⊆ Ω) : b ∈ C.bondsMeeting i hi Ω := Scales.mem_bondsMeeting.2 (.inl (h (C.centre_mem_bondCells_left hi b)))
  have v₃ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₃.sites K.a₀v K.a₁v Kd ε ((h𝒳.chainNewSeq hL).plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₃ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound).data ((h𝒳.chainNewSeq hL).plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₃ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound) := by
    rw [hW₃, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact h𝒳.isCentreAt_plainFirst hL 𝔫.toBoundaryParams Kd ε Y Z
  have v₂ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₂.sites K.a₀v K.a₁v Kd ε (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₃ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₂ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound).data (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₃ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₂ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound) := by
    rw [hW₂, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact h𝒳.isCentreAt_plainSecond hL 𝔫.toBoundaryParams Kd ε Y Z
  have v₁ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y.Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Kd ε (ℓ.toDomainSeq.plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₂ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₁ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound).data (ℓ.toDomainSeq.plainCentre 𝔫.cubeTest.hr (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).base (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₂ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₁ (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).radius (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).bound) := by
    rw [hW₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact h𝒳.isCentreAt_plainThird hL 𝔫.toBoundaryParams Kd ε Y Z
  rw [← hW₃] at hreg₃ hU₀ hfam
  rw [← hW₂] at hreg₂
  rw [← hW₁] at hreg₁
  have f₀ : (h𝒳.chainNewSeq hL).IsAverageFamily 𝔫.cubeTest.hr Z.base U (A₂ * ρ) W₃.sites :=
    H₂ rfl C.two_le_mT C.two_mul_L_le_mul_pow_eM hρ (by linarith only [hρA, hρε, hεc.trans ((min_le_right _ _).trans (min_le_left _ _))]) hU₀ hfam
  -- the three links
  obtain ⟨d₃, -, f₃⟩ := H₁ C.two_le_mT (hfit _) hϱ' hMc le_rfl W₃ hε hεc₁ hreg₃ v₃ rfl hθ₀ (by linarith only [g₁, g₂, g₃, g₄, hρε]) f₀ f₀ (fun i hi b hb hbW _ ↦ hlayer _ W₃ subset_rfl hΩ₃ i hi b hb hbW) (fun i hi b hb hbW _ ↦ hlayer _ W₃ subset_rfl hΩ₃ i hi b hb hbW)
  obtain ⟨d₂, -, f₂⟩ := H₁ C.two_le_mT (hfit _) hϱ' hMc le_rfl W₂ hε hεc₁ hreg₂ v₂ rfl hθ₁ (by linarith only [g₂, g₃, g₄, hρε]) (f₀.mono g₁) f₃ (fun i hi b hb hbW _ ↦ hlayer _ W₂ hX₂₃ (fun j ↦ (AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃ j).trans (hΩ₃ j)) i hi b hb hbW)
    (fun i hi b hb hbW hb₀ ↦ ⟨hmeet (hout₂ i hi b hb hbW hb₀).2, (hout₂ i hi b hb hbW hb₀).1⟩)
  obtain ⟨d₁, m₁, f₁⟩ := H₁ C.two_le_mT (hfit _) hϱ' hMc le_rfl W₁ hε hεc₁ hreg₁ v₁ rfl hθ₂ (by linarith only [g₃, g₄, hρε]) (f₀.mono (g₁.trans g₂)) f₂ (fun i hi b hb hbW _ ↦ hlayer _ W₁ hX₁₃ (fun j ↦ (h𝒳.labelSeqOn_Ω_subset_newSeqOn (hL := hL) (hY₁₂.trans hY₂₃) j).trans (hΩ₃ j)) i hi b hb hbW)
    (fun i hi b hb hbW hb₀ ↦ ⟨hmeet (hout₁ i hi b hb hbW hb₀).2, (hout₁ i hi b hb hbW hb₀).1⟩)
  have r₁ : restrict W₁.sites (h𝒳.plainChainCentre hL 𝔫.toBoundaryParams Kd ε Y Z).field₁ ∈ regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams Y.Y₁) W₁.sites 𝔫.cubeTest.hG (A * ε) := by
    have h := v₁.restrict_field
    refine h ▸ regularFields_mono (mul_le_mul_of_nonneg_right (by linarith only [hA, hp₃]) hε.le) ((hK.minimiserHyp (hfit _) W₁).toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields _ hε.le (Kd.le_of_Cd'_mul_le hε.le hCdε) hreg₁)
  rw [hW₃] at d₃ f₃ d₂ f₂ d₁ f₁ m₁
  rw [hW₂] at d₂ f₂ d₁ f₁ m₁
  rw [hW₁] at d₁ f₁ m₁ r₁
  have g₆ : A₁ * (A₁ * (A₂ * ρ)) ≤ A * ρ := g₃.trans g₅
  have g₇ : A₁ * (A₂ * ρ) ≤ A * ρ := g₂.trans g₆
  exact ⟨r₁, fun y hy ↦ (m₁ y hy).mono g₅ g₅, f₁.mono g₅, fun y hy i hi ↦ (d₃ y hy i hi).mono subset_rfl (g₁.trans g₇), fun y hy i hi ↦ (d₂ y hy i hi).mono subset_rfl g₇, fun y hy i hi ↦ (d₁ y hy i hi).mono subset_rfl g₆⟩

end CoreLean.WilsonLoop

end
