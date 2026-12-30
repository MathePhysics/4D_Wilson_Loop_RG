module

public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Core.TorusCollected
public import CoreLean.WilsonLoop.Core.TorusShift

@[expose] public section

/-!
# The New Terms of a Step on Two Tori

Two steps on two tori with the same constants have the same new regular terms along a map of the grids, if the old terms and the classes on which they are defined correspond
(`thm:small-field-step`(ii), `thm:collected-step`(ii)). The settings of the two steps have types which contain the constants; so the constants of the second torus are a variable, which the hypothesis
makes equal to those of the first.

## Main Definitions

* `StepConsts`, `StepWorld.consts`: the constants of the construction, one bundle for all tori.
* `StepConsts.HasCorr`: the conditions on the constants under which the terms of two settings are compared.
* `StepFrame.IsStepFamilies`: the new families are those of the step on the torus (`thm:step-density`(ii)).
* `StepFrame.HasStep`: the conclusion of the step on an invariant density, with these families.

## Main Statements

* `StepWorld.hasCorr`: the constants of a system satisfy the conditions.
* `termsCorr_of_carried`: the old regular terms of two steps correspond along a map of the grids.
* `newE_corr`: **the new regular terms along a map of the grids**.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The constants of the construction** which the comparison of two tori uses: the numbers of the setting, the potentials of `prop:localised-action`, and the numbers of the new `𝐑`-terms. -/
structure StepConsts (G : GaugeGroup N) where
  hG : G.LieInput
  R₀ : SeqDom
  P₀ : DerivedConstants hG R₀.L
  ν : SettingNumbers
  κ : ℝ
  ᾱ₀ : ℝ
  ᾱ₁ : ℝ
  a₀v : ℝ
  a₁v : ℝ
  B₃ : ℝ
  εBF : ℝ
  cloc : ℝ
  k : ℕ
  eM : ℕ
  𝔫 : FluctNums
  εmax : ℝ
  E₁ : ℝ
  ref : RefNumbers
  pots : ∀ n, LAFamily 𝔫 εmax hG R₀ P₀ ν κ ᾱ₀ a₀v a₁v B₃ εBF cloc k n eM ref ᾱ₀ ᾱ₁ E₁
  s : StepNumbers
  Br : ℝ
  fR : ℝ
  α₀ : ℕ → ℝ
  α₁ : ℕ → ℝ
  depth : ℕ → ℕ
  F : WalkNums
  Bv : ℝ
  κp : ℝ
  c₁₂ : ℝ
  C₁₉ : ℝ
  a₃ : ℝ
  a₅ : ℝ
  C₁₇ : ℝ
  mv : ℕ → MoveNums
  ϱ : ℕ → ℝ

/-- The constants of a system. -/
abbrev StepWorld.consts {Φ : StepFrame C G} (𝒲 : StepWorld Φ) : StepConsts G :=
  { hG := Φ.c.hG, R₀ := 𝒲.R₀, P₀ := 𝒲.P₀, ν := 𝒲.ν, κ := Φ.c.κ, ᾱ₀ := Φ.c.ᾱ₀, ᾱ₁ := Φ.c.ᾱ₁, a₀v := Φ.c.a₀v, a₁v := Φ.c.a₁v, B₃ := 𝒲.B₃, εBF := 𝒲.εBF, cloc := 𝒲.cloc
    k := C.k, eM := C.eM, 𝔫 := 𝒲.𝔫, εmax := 𝒲.εmax, E₁ := 𝒲.E₁, ref := Φ.ref, pots := 𝒲.pots, s := Φ.s, Br := Φ.Q₀.Br, fR := Φ.c.fR, α₀ := Φ.c.α₀, α₁ := Φ.c.α₁, depth := Φ.c.collection.depth C, F := 𝒲.F
    Bv := 𝒲.rn.Bv, κp := 𝒲.rn.κp, c₁₂ := 𝒲.rn.c₁₂, C₁₉ := 𝒲.rn.C₁₉, a₃ := 𝒲.rn.a₃, a₅ := 𝒲.rn.a₅, C₁₇ := 𝒲.rn.C₁₇
    mv := fun n => createdMoves C.L ((C.L : ℝ) ^ C.eM) Φ.Q₀.Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) (𝒲.rn.K.c * (Φ.s.α₀ n / 𝒲.rn.K.f)) (Φ.oldWeight n)
    ϱ := Φ.c.ϱ }

/-- **The conditions on the constants** under which the terms of two settings are compared (`region_corr`, `old_rep_map`). -/
structure StepConsts.HasCorr (K : StepConsts G) : Prop where
  conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)
  bounds : ∃ (r : ℝ) (hr : G.IsLogRadius r) (h28 : 28 ≤ K.R₀.L) (good : K.P₀.Good) (hh : 1 ≤ hS K.R₀) (hg : GridGood G K.hG G.isClosed_mats conn (hS K.R₀) hh K.P₀),
    K.𝔫.F.cGam ≤ polymerConst K.hG conn hr K.R₀ h28 K.P₀ good hh hg ∧ K.𝔫.γ ≤ polymerGamma K.hG conn hr K.R₀ h28 K.P₀ good hh hg
  ϱ_le : K.P₀.ϱ ≤ K.ν.layer.ϱb
  block_le : 2 * (27 + K.R₀.L) * K.R₀.L ^ K.ν.mc ≤ K.R₀.L ^ K.eM

/-- The constants of a system satisfy the conditions. -/
theorem StepWorld.hasCorr {Φ : StepFrame C G} (𝒲 : StepWorld Φ) : 𝒲.consts.HasCorr where
  conn := 𝒲.connected
  bounds := ⟨Φ.c.r, Φ.c.hr, (by norm_num : 28 ≤ 49).trans 𝒲.L49, 𝒲.good, 𝒲.one_le_hS, 𝒲.gridGood, 𝒲.cGam_le, 𝒲.γ_le⟩
  ϱ_le := 𝒲.ϱ_le
  block_le := by
    have h := 𝒲.block_le
    have h1 := 𝒲.L_eq
    show 2 * (27 + 𝒲.R₀.L) * 𝒲.R₀.L ^ 𝒲.ν.mc ≤ 𝒲.R₀.L ^ C.eM
    rwa [← h1]

/-- **The new families are those of the step on the torus** (Core, `thm:step-density`(ii)): `𝐄^{(n+1)}` is the family of `thm:small-field-step`, `𝐄^{(n+1)}_c` that of `thm:collected-step`, and `𝐑^{(n+1)}` that of
`prop:step-r-family`, for the couplings `Dc` and the `𝐑`-terms `Rf` of the old density, over the reference sequence of the step and with the constants `K`. -/
def StepFrame.IsStepFamilies {n : ℕ} (Φ : StepFrame C G) (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (K : StepConsts G) (Dc : DensityCouplings N C)
    (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) (Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Prop :=
  ∃ 𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)), 𝒲.consts = K ∧
    ∃ 𝒯 : TorusStep 𝒲 hk Rf Dc, (∀ hj, E hj = 𝒯.E) ∧ (∀ hj, Ec hj = 𝒯.Ec) ∧ Rf' = newRf Rf (n + 1) hk 𝒯.Rn

/-- **The conclusion of the step on an invariant density**: the families of the step on the torus have this property. -/
def StepFrame.HasStep {n : ℕ} (Φ : StepFrame C G) (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n) : Prop :=
  ∃ K E Ec Rf', Φ.IsStepFamilies hk Rf K ϱ.couplings E Ec Rf' ∧ Φ.HasStepWith hk Rf ϱ E Ec Rf'

/-- **The conditions on the constants** under which the walks of the new `𝐑`-terms of two settings are compared (`lem:walk-locality-layers`), and the representatives of the pairs exist. -/
structure StepConsts.HasWalks (K : StepConsts G) : Prop where
  log : ∃ r : ℝ, G.IsLogRadius r ∧ K.𝔫.γ ≤ Real.log (1 + r) / 3
  walks : ∃ (conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h28 : 28 ≤ K.R₀.L),
    (StepGrid.exists_walksCorr K.hG G.isClosed_mats conn K.R₀ h28 K.P₀ K.𝔫.rM K.F.β K.F.β_pos K.F.β_lt K.F.RW K.F.hRW).choose ≤ K.F.m' ∧
    (StepGrid.exists_walksCorr K.hG G.isClosed_mats conn K.R₀ h28 K.P₀ K.𝔫.rM K.F.β K.F.β_pos K.F.β_lt K.F.RW K.F.hRW).choose_spec.choose ≤ K.𝔫.mw ∧
    K.F.ccube ≤ (StepGrid.exists_walksCorr K.hG G.isClosed_mats conn K.R₀ h28 K.P₀ K.𝔫.rM K.F.β K.F.β_pos K.F.β_lt K.F.RW K.F.hRW).choose_spec.choose_spec.choose
  RWM : (20 + 2 * K.F.RW) * K.R₀.L * K.R₀.L ^ K.𝔫.mw ≤ K.R₀.L ^ K.eM
  e_eq : K.F.e = K.F.m' + 2
  RX_ge : 32 * K.R₀.L ≤ K.F.RX
  RW_ne : K.F.RW ≠ K.F.RX
  γ_pos : 0 < K.𝔫.γ

/-- The constants of a system satisfy the conditions on the walks. -/
theorem StepWorld.hasWalks {Φ : StepFrame C G} (𝒲 : StepWorld Φ) : 𝒲.consts.HasWalks where
  log := ⟨𝒲.r₀R, 𝒲.newR.1, 𝒲.γR_le.trans 𝒲.newR.2.2.2.2.2.1⟩
  walks := ⟨𝒲.connected, 𝒲.rn.h28, 𝒲.rn.walk_low, 𝒲.rn.walk_mw, 𝒲.rn.walk_c⟩
  RWM := by
    have h := 𝒲.rn.RWM
    have h1 := 𝒲.L_eq
    show (20 + 2 * 𝒲.F.RW) * 𝒲.R₀.L * 𝒲.R₀.L ^ 𝒲.𝔫.mw ≤ 𝒲.R₀.L ^ C.eM
    rwa [← h1]
  e_eq := 𝒲.rn.e_eq
  RX_ge := 𝒲.rn.RX_ge
  RW_ne := 𝒲.rn.RW_ne
  γ_pos := 𝒲.rn.γ_pos

section OldTerms

variable {K : StepConsts G} {n : ℕ} {𝒢 𝒢' : StepGeometry K.hG K.R₀ K.P₀ K.ν K.κ K.ᾱ₀ K.a₀v K.a₁v K.B₃ K.εBF K.cloc K.k n K.eM} {𝒞 : StepCouplings K.ref 𝒢 K.ᾱ₀ K.ᾱ₁ K.E₁}
  {𝒞' : StepCouplings K.ref 𝒢' K.ᾱ₀ K.ᾱ₁ K.E₁} {x : ℝ}

/-- **The old regular terms of two steps correspond** along a map of the grids, if they agree at the pairs of the classes with representatives and the classes are carried. -/
theorem termsCorr_of_carried (hK : K.HasCorr) (X : FluctStep (K.𝔫.withThreshold x) 𝒢 𝒞) (X' : FluctStep (K.𝔫.withThreshold x) 𝒢' 𝒞') (hBr : 𝒢.Q.Br = K.Br) (hBr' : 𝒢'.Q.Br = K.Br)
    (hR : X.SpaceRadii K.Br K.ᾱ₀ K.ᾱ₁) (hs : SameScales 𝒢.S 𝒢'.S n) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) (τ : GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S (X.gs W)))
    {Z' : Set 𝒢'.Tr} (hZΛ' : Z' ⊆ 𝒢'.Λ) (hon : τ.map '' fineSet 𝒢.S (X.gs W) = fineSet 𝒢'.S Z') {𝒪 : ℕ → RealPairSets 𝒢.S N} {𝒪' : ℕ → RealPairSets 𝒢'.S N}
    (hset : ∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ q ∈ (𝒞.T j).dom.set Y, ∃ U A', (q, U) ∈ 𝒪 j Y ∧ PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A')
    (h𝒪 : ∀ j, 1 ≤ j → j ≤ n → CarriedBy τ (X.gs W) j (𝒪 j) (𝒪' j))
    (hE : ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ Y', IsLocDomain 𝒢'.S j Y' → τ.map '' fineSet 𝒢.S Y = fineSet 𝒢'.S Y' → ∀ x ∈ fineSet 𝒢.S Y, 𝒢.S.ef x ∈ 𝒢.S.TL j →
      ∀ (q : RetainedSmallField.PairOn (N := N) 𝒢.S Y) (q' : RetainedSmallField.PairOn (N := N) 𝒢'.S Y') U U', PairCorrOn τ q q' → (q, U) ∈ 𝒪 j Y → (∃ A', PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A') →
      (q', U') ∈ 𝒪' j Y' → (∃ A'', PairSpaceRep 𝒢'.Q j Y' K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q' U' A'') → (𝒞'.T j).E Y' q' (𝒢'.S.ef (τ.map x)) = (𝒞.T j).E Y q (𝒢.S.ef x)) :
    TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ (X.gs W) := by
  obtain ⟨conn, ⟨r, hr, h28, good, hh, hgrid, hc, hγ⟩, hϱ, hM⟩ := hK
  have hQ : 𝒢'.Q.Br = 𝒢.Q.Br := hBr'.trans hBr.symm
  let D₀ : ActGrid X.A X'.A W :=
    { hk := StepGrid.k_same 𝒢 𝒢'
      hL := StepGrid.L_same 𝒢 𝒢'
      hmM := StepGrid.mM_same 𝒢 𝒢'
      wide := 𝒢.wide
      wide' := 𝒢'.wide
      R4 := (by norm_num : 4 ≤ 27).trans 𝒢.step.sep
      R4' := (by norm_num : 4 ≤ 27).trans 𝒢'.step.sep
      τ := τ
      sub := fun _ hx => X.inner.sub (X.gset_ΛF.subset (gset_mono hW hx))
      sub' := fun x hx => X'.inner.sub (hZΛ' (hon.subset ⟨x, hx, rfl⟩))
      RW_ge := X.walks.1
      mw_ge := X.walks.2.1
      hΩ := 𝒢.step.empty _ (Nat.lt_succ_self _)
      hΩ' := 𝒢'.step.empty _ (Nat.lt_succ_self _)
      RX_ge := X.walks.2.2.1
      RWX := X.walks.2.2.2.1
      γ_pos := X.dom.2.2.2.2.2.1
      γr_pos := X.walks.2.2.2.2 }
  have hrepmap := (old_rep_map K.hG G.isClosed_mats conn K.R₀ K.P₀ good hh hgrid).choose_spec.2 X X' (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) hϱ hM hQ
    (a₀ := K.ᾱ₀) (a₁ := K.ᾱ₁) (hBr.symm ▸ hR) D₀
  intro j hj1 hjn Y hYZ hY Y' hY' hYY x hx hxT q hq q' hqq _
  obtain ⟨U, A', h𝒪q, hr⟩ := hset j hj1 hjn Y q hq
  have hYX := preimage_mono (f := 𝒢.S.ef) hYZ
  obtain ⟨U', hU⟩ := exists_realCorrOn (τ := τ) (X' := Y') hYX U
  obtain ⟨A'', hr'⟩ := hrepmap j hj1 hjn Y hYZ hY Y' hY' hYY q U A' hr q' U' hqq hU
  exact hE j hj1 hjn Y hYZ hY Y' hY' hYY x hx hxT q q' U U' hqq h𝒪q ⟨A', hr⟩ (h𝒪 j hj1 hjn Y hYZ hY Y' hY' hYY _ h𝒪q _ (pairsMatch_of_corr hs hYX hYY hqq hU)) ⟨A'', hr'⟩

end OldTerms

section Compare

variable {K K' : StepConsts G} {n : ℕ} {𝒢 : StepGeometry K.hG K.R₀ K.P₀ K.ν K.κ K.ᾱ₀ K.a₀v K.a₁v K.B₃ K.εBF K.cloc K.k n K.eM}
  {𝒢' : StepGeometry K'.hG K'.R₀ K'.P₀ K'.ν K'.κ K'.ᾱ₀ K'.a₀v K'.a₁v K'.B₃ K'.εBF K'.cloc K'.k n K'.eM} {𝒞 : StepCouplings K.ref 𝒢 K.ᾱ₀ K.ᾱ₁ K.E₁} {𝒞' : StepCouplings K'.ref 𝒢' K'.ᾱ₀ K'.ᾱ₁ K'.E₁}

/-- **The new regular terms along a map of the grids**: two steps with the same constants, couplings, and cut-offs; `τ` maps a domain `Z` of the scale `n + 1` onto `Z'`. The pairs on which the old
terms of the first step are defined lie in classes `𝒪_j`, and have representatives; `τ` carries `𝒪_j` to `𝒪'_j`, and the old terms agree at the pairs of the classes with representatives. The classes of
the arguments are carried too. Then the new terms agree at every pair with a representative whose restrictions are arguments, and the transported pair has a representative. -/
theorem newE_corr (e : K' = K) (hK : K.HasCorr) (X : FluctStep (K.𝔫.withThreshold (5 / 3 * K.s.ϑ n)) 𝒢 𝒞) (X' : FluctStep (K'.𝔫.withThreshold (5 / 3 * K'.s.ϑ n)) 𝒢' 𝒞')
    {h0 : 0 < 5 / 3 * K.s.ϑ n} {h1 : 5 / 3 * K.s.ϑ n ≤ K.εmax} {h0' : 0 < 5 / 3 * K'.s.ϑ n} {h1' : 5 / 3 * K'.s.ϑ n ≤ K'.εmax} (hBr : 𝒢.Q.Br = K.Br) (hBr' : 𝒢'.Q.Br = K'.Br) (hB1 : 1 ≤ K.Br)
    (hB1' : 1 ≤ K'.Br) (hg : 𝒞.g = K.s.g n) (hg' : 𝒞'.g = K'.s.g n) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b s, X.cut.χ b s = if s < K.s.ϑ n then 1 else 0)
    (hχ' : ∀ b s, X'.cut.χ b s = if s < K'.s.ϑ n then 1 else 0) (hR : X.SpaceRadii K.Br K.ᾱ₀ K.ᾱ₁) (hs : SameScales 𝒢.S 𝒢'.S n) {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z) (hZn : Z.Nonempty)
    (hZΛ : Z ⊆ 𝒢.Λ) (τ : GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (hσ : τ.σ = 1) {Z' : Set 𝒢'.Tr} (hZ' : IsLocDomain 𝒢'.S (n + 1) Z') (hZΛ' : Z' ⊆ 𝒢'.Λ) (hon : τ.map '' fineSet 𝒢.S Z = fineSet 𝒢'.S Z')
    {𝒪 : ℕ → RealPairSets 𝒢.S N} {𝒪' : ℕ → RealPairSets 𝒢'.S N}
    (hset : ∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ q ∈ (𝒞.T j).dom.set Y, ∃ U A', (q, U) ∈ 𝒪 j Y ∧ PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A')
    (h𝒪 : ∀ j, 1 ≤ j → j ≤ n → CarriedBy τ Z j (𝒪 j) (𝒪' j))
    (hE : ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y → ∀ Y', IsLocDomain 𝒢'.S j Y' → τ.map '' fineSet 𝒢.S Y = fineSet 𝒢'.S Y' → ∀ x ∈ fineSet 𝒢.S Y, 𝒢.S.ef x ∈ 𝒢.S.TL j →
      ∀ (q : RetainedSmallField.PairOn (N := N) 𝒢.S Y) (q' : RetainedSmallField.PairOn (N := N) 𝒢'.S Y') U U', PairCorrOn τ q q' → (q, U) ∈ 𝒪 j Y → (∃ A', PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A') →
      (q', U') ∈ 𝒪' j Y' → (∃ A'', PairSpaceRep 𝒢'.Q j Y' K'.ᾱ₀ K'.ᾱ₁ K'.ᾱ₀ q' U' A'') → (𝒞'.T j).E Y' q' (𝒢'.S.ef (τ.map x)) = (𝒞.T j).E Y q (𝒢.S.ef x))
    (harg : ∀ j, 1 ≤ j → j ≤ n → CarriedBy τ Z j (fun Y => (𝒞.T j).dom.arg Y) fun Y => (𝒞'.T j).dom.arg Y)
    {q : RetainedSmallField.PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ}
    (hrep : PairSpaceRep (𝒢.Q.withBr K.Br hB1) (n + 1) Z K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A')
    (ha : ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y → (restrictPairTo 𝒢.S Z Y q, restrictRealTo 𝒢.S Z Y U) ∈ (𝒞.T j).dom.arg Y)
    {q' : RetainedSmallField.PairOn (N := N) 𝒢'.S Z'} (hqq : PairCorrOn τ q q') :
    q' ∈ pairSpace₂ (𝒢'.Q.withBr K'.Br hB1') (n + 1) Z' K'.ᾱ₀ K'.ᾱ₁ ∧
      ∀ z z', X'.newE ((K'.pots n).pots h0' h1') K'.Br hB1' Z' q' z' = X.newE ((K.pots n).pots h0 h1) K.Br hB1 Z q z := by
  subst e
  obtain ⟨conn, ⟨r, hr, h28, good, hh, hgrid, hc, hγ⟩, hϱ, hM⟩ := hK
  have hQ : 𝒢'.Q.Br = 𝒢.Q.Br := hBr'.trans hBr.symm
  have hgg : 𝒞'.g = 𝒞.g := hg'.trans hg.symm
  have hcut : ∀ b b', X'.cut.χ b' = X.cut.χ b := fun b b' => funext fun s => (hχ' b' s).trans (hχ b s).symm
  obtain ⟨W, hW, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S 𝒢.step.lt_k Z) = Z := gset_cubesIn 𝒢.step.lt_k hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff 𝒢.step.lt_k).1 ?_, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  -- the old terms correspond
  have hT : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ (X.gs W) :=
    termsCorr_of_carried ⟨conn, ⟨r, hr, h28, good, hh, hgrid, hc, hγ⟩, hϱ, hM⟩ X X' hBr hBr' hR hs hW τ hZΛ' hon hset h𝒪 hE
  -- the arguments
  have hA : PairArgs 𝒢.OD 𝒞.T (X.gs W) q U := fun j Y z hm hYZ => ha j hm.1 hm.2.1 Y hYZ hm.2.2.2.1
  have hA' : ArgsCarried 𝒞' τ Z' q U := by
    intro q₁ U₁ h1 h2 j Y' z hm hYZ'
    obtain ⟨Y, hYZ, hY, hYY⟩ := exists_domain_map τ hs subset_rfl hon hm.2.1 (isCubeUnion_of_le (hm.2.1.trans (Nat.le_succ n)) 𝒢.step.lt_k hZ.isCubeUnion) hm.2.2.2.1 hYZ'
    exact harg j hm.1 hm.2.1 Y hYZ hY Y' hm.2.2.2.1 hYY _ (ha j hm.1 hm.2.1 Y hYZ hY) _ ((pairsMatch_of_corr hs subset_rfl hon h1 h2).restrict hs subset_rfl hYZ hYY)
  have H := (region_corr K'.hG G.isClosed_mats conn NeZero.one_le K'.R₀ h28 K'.P₀ good hh hgrid).choose_spec.2.choose_spec.2 X X' ((K'.pots n).pots h0 h1) (hc.trans (min_le_right _ _))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) hϱ hM hQ hgg hβ hcut hB1 hBr.ge hR _ hZ hZn hZΛ τ Z' hZ' hZΛ' hon hT q U A' hrep hA (.inl hσ) q' hqq hA'
  exact ⟨H.1, H.2.2⟩

end Compare

end CoreLean.WilsonLoop

end
