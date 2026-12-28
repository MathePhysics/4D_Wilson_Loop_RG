module

public import CoreLean.WalkLocalDomains

@[expose] public section

/-! # `def:unit-walks`(iii) and the statement of `thm:unit-lattice`(v)

BALABAN_CORE.tex (`2c432bb53cdf`, l. 7870, 10642–10659).

* `dataKind`: the data on the layers (functions on the layer bonds of the old sequence), with the block norm
  `[ν]_y = max_{c₋ = y}‖ν(c)‖`, the restriction to a set of sites (by the first end), and the adjoint action;
* `formOfData`: a function on a set `S ⊂ 𝖻^*(𝒪)` of bonds of `T^{(n)}`, read from the data on the layer `n`;
* `GammaS`: the operator `Γ_S(𝐔, 𝐉)` with `Σ_{b ∈ S}tr B̃(b)(Γ_SB̃')(b) = ⟨CB̃, Δ^{(n)}CB̃'⟩`;
* `WalkConfig`: a configuration "as in `thm:walks`" (the hypotheses of `retained_walk_series_and_holder_bounds`);
* `UnitLatticeVStatement`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The data on the layers** as a kind of objects of the block norms: `[ν]_y = max‖ν(c)‖` over the layer bonds with
`c₋ = y` (the centre of the block of the first end), the restriction to the bonds whose first end lies in a set, and
the adjoint action at the first end. -/
def dataKind (S : SeqDom) : ObjKind (N := N) (S := S) (LBond S → Mat) where
  blk _ ν y := sSup {t | ∃ c : LBond S, WalkLocal.layerInitialCenter c = y ∧ t = ‖ν c‖}
  rest Y ν c := if BlockFormDirichlet.LayerBump.initialFine S c ∈ Y then ν c else 0
  act u ν c := Ad (u (BlockFormDirichlet.LayerBump.initialFine S c)) (ν c)

variable {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **A function on `S` read from the data on the layer `n`** of the old sequence: its value at a bond `b ∈ S` is the
value of the data at the layer bond `(n, b₋, μ_b)`, `0` off `S`. -/
def formOfDataL (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (LBond (oldSeq S n) → Mat) →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
  LinearMap.pi fun μ => LinearMap.pi fun z =>
    if h : (μ, z) ∈ Sb ∧ ∃ c : LBond (oldSeq S n),
        ((n, levelPoint S n z, μ) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
      LinearMap.proj h.2.choose
    else 0

open Classical in
/-- **`Γ_S(𝐔, 𝐉)`** (`def:unit-walks`(iii)) at a coordinate setting `σ` of the pair: the operator on the data on the
layer `n` (vanishing off `S`) with `Σ_{b ∈ S}tr B̃(b)(Γ_SB̃')(b) = ⟨CB̃, Δ^{(n)}CB̃'⟩`; for `b ∈ S`,
`(Γ_SB̃')(b) = Σ_a⟨Cδ_be_a, Δ^{(n)}CB̃'⟩e_a` (the basis of `𝔤` being orthonormal for `tr XY` on `𝔤`). -/
def GammaSL (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (LBond (oldSeq S n) → Mat) →ₗ[ℂ] (LBond (oldSeq S n) → Mat) :=
  LinearMap.pi fun c =>
    if h : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
      ∑ a : Fin (Module.finrank ℝ (HS hG)),
        LinearMap.smulRight
          ((unitBilL hG S n ΩD U J σ (σ.Cmap (deltaB h.choose ((hsBasis hG a : ↥(lieSub hG)) : Mat)))) ∘ₗ
            CmapL σ ∘ₗ formOfDataL S n Sb)
          ((hsBasis hG a : ↥(lieSub hG)) : Mat)
    else 0

/-- `Γ_S` as a continuous linear map (finite dimension). -/
def GammaS (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat) :=
  LinearMap.toContinuousLinearMap (GammaSL hG S n ΩD U J σ Sb)

/-- **A configuration as in `thm:walks`** (the hypotheses of `retained_walk_series_and_holder_bounds`, for the old
sequence `T` with its Dirichlet domain): `𝐔 = e^{iA}U₀` near the domain, `U₀` with values in `G` and regular on the
wide class with `α₀`, `A` with values in `𝔤^c` and covariantly regular with `α₁`, `L^{m_M}α₀ + α₁ ≤ a_w`; and `𝐔` has
values in `G^c` at all bonds. -/
def WalkConfig (G : GaugeGroup N) (T : SeqDom) (ΩD : Set (Tor (ellT T.L T.mT))) (aw : ℝ)
    (U : Config N (SequenceAverages.N0 T)) : Prop :=
  ∃ (U₀ : Config N (SequenceAverages.N0 T)) (α₀ : ℝ) (A : Form1 N (SequenceAverages.N0 T)) (α₁ : ℝ),
    0 ≤ α₀ ∧ LatticeKappa.IsGField G U₀ ∧ T.toDomSeq.RegWide G T.mM U₀ α₀ (dirichletRegularSites T ΩD) ∧
    (∀ μ x, x ∈ SFBounds.nearD T (T.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) ∧ 0 ≤ α₁ ∧
    RegCovFieldOn T (SFBounds.nearD T (T.ef ⁻¹' ΩD)) U₀ A α₁ ∧
    (∀ μ x, x ∈ SFBounds.nearD T (T.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) ∧
    (T.L : ℝ) ^ T.mM * α₀ + α₁ ≤ aw ∧ ∀ μ x, U μ x ∈ G.complexified

open Classical in
/-- **The restriction `1_S`** of the data on the layers to the layer bonds of the bonds of `S`. -/
def restrS (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun c =>
    if ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then LinearMap.proj c
    else 0)

open Classical in
/-- **`thm:unit-lattice`(v), Walks** (core l. 7870): with the constants of the setting of `lem:unit-second-entry`
(the thresholds of the local domains `𝔔_{ΓX}`, with `c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/48` as in `def:unit-walks`,
`lem:block-extension`, `lem:cube-setting`, the radii `R_X`, `R_W`, the block size `M_w = L^{m_w}`, `γ_r`, the
number `a_w` of `thm:walks`), for every step and every set `S ⊂ 𝖻^*(𝒪)`: (a) `Γ_S` has an expansion into walks by a
family of walk terms on `𝔔_{ΓX}` (data to data, constants `(B, 0, δ)`) at every quadruple on `T^{(0)}` admissible for
`𝔔_{ΓX}` whose configuration is as in `thm:walks` (where the coordinate settings exist); (b) for `x ∈ [0, γ_r]` the
operators `(x + Γ_S)⁻¹` on the functions on `S` exist there and have expansions by families of walk terms on
`𝔔_{ΓX}` whose constants do not depend on `x` and whose terms are continuous in `x`. The old sequence is regarded with
the block size `M_w` (`retainedBaseReblock`; its layer bonds and fine lattice are those of the old sequence).
`C^{(n)}(Λ) = Γ_{𝖻^*(Λ)}⁻¹` is (b) at `x = 0`, `S = 𝖻^*(Λ)`. -/
def UnitLatticeVStatement : Prop :=
  ∀ (R₀ : SeqDom) {rM : ℝ}, 28 ≤ R₀.L → 0 < rM →
  ∃ (ccube cE cGam cGam' γ β aw γr B δ ϱw : ℝ) (RX RW mw Rw : ℕ),
    0 < ccube ∧ 0 < cE ∧ 0 < cGam ∧ 0 < cGam' ∧ 0 < γ ∧ 0 < β ∧ β < 1 ∧ 0 < aw ∧ 0 < γr ∧ 0 ≤ B ∧ 0 < δ ∧
    cGam' ≤ cGam ∧ cGam ≤ cE ∧ cE ≤ ccube ∧ ccube ≤ 1 / 48 ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ →
    10 * S.L ^ S.mM < S.L ^ S.mT → (hmw : mw ≤ S.mM) →
    (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM → ϱw ≤ ((S.L ^ S.mM : ℕ) : ℝ) →
    Rw * S.L ^ mw ≤ 27 * S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
    SFBounds.WideDom T (T.ef ⁻¹' ΩD) →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
    let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
    -- (a) the walks of `Γ_S`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : I → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)),
      IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b K ∧
      ∀ Φ, good Φ →
        (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
          σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) ∧
        ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
          σ.Vref = Vq (hS S) S.mT S.k Φ.U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) →
          IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U Φ.J σ Sb)) ∧
    -- (b) the walks of `(x + Γ_S)⁻¹`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : ℝ → I → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b (K x)) ∧
      (∀ ι Φ, ContinuousOn (fun x => K x ι Φ) (Set.Icc 0 γr)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ →
        ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
          σ.Vref = Vq (hS S) S.mT S.k Φ.U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) →
          ∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
            ((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb) ∘L Inv = restrS S n Sb ∧
            Inv ∘L ((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb) = restrS S n Sb ∧
            Inv ∘L restrS S n Sb = Inv ∧ restrS S n Sb ∘L Inv = Inv ∧
            IsWalkExpansion (K x) Φ Inv)

end WalkFamilies
end CoreLean

end
