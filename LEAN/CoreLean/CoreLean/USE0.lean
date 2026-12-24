module

public import CoreLean.MW4c2c
public import CoreLean.UnitInverseWalksT

@[expose] public section

/-! # `lem:unit-second-entry` (core l. 10780), on the torus: the statement

BALABAN_CORE.tex, `lem:unit-second-entry` (l. 10780–10790), for `Ω_D = 𝕋`, with the actual operators.

The local domains `𝔔_{ΓX}` are `QGamXT`: the quadruples whose pair lies in `𝔔'_Γ(□, r)` and which lie in `𝔔^γ_v(□)` if
`r = 0`, with `𝔔^γ_v = QvT` (the sizes of the second entry inside the plaquettes, bonds and sites of `□̃⁹`; the family
`QGamX` of `WalkLocalDomains` is formed with `Qv`, which is defective, FINDINGS 9 Dec 2026, 02:21).

The numbers. The core takes the constants of the lemmata of its proof as given; their statements here have existential
constants, and the local domains are monotone in `c_cube`, `c_E`, `c_Γ`, `a_w` and `γ`, so the statement gives thresholds
`c⁰_cube`, `c⁰_E`, `c⁰_Γ`, `a⁰_w` and holds for all smaller numbers. The family of `(x + Γ_S(𝐔, 0))^{-1}` of
`lem:unit-inverse-walks`(iv) enters through its properties, with its constants `C^U_inv`, `θ_U` (rate `θ_U/8`) and `γ_r`
(as `UnitInverseWalksStatementT` takes the family of `lem:unit-form-walks`); `δ_I = 2^{-24}min{δ_D, θ_U}` with the `δ_D`
of `lem:minimiser-walks`. `C_I` and `γ_U` depend on `L`, `G`, `β` and on the block size `m_M` of the walk sequence
(fixed in the setting of `thm:unit-lattice`(v)), as the constants of `MinimiserWalksStatementX`.

The quadruples "as in (i)" are those admissible for `𝔔_{ΓX}`, with a configuration as in `thm:walks`, and with `K`
antisymmetric and `ψ` in `𝔤^c` (the quadruples of the core, as in `MinimiserWalksStatementX`). (i) gives the families of
`G` and of `𝔰 ↦ Gf_𝔰` and the families `O`, `O'` of `G₁ - G`, `𝔰 ↦ (G₁ - G)f_𝔰`; (ii) the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`
with its norm; (iii) the family of `(x + Γ_S(𝐔, 𝐉))^{-1}` on the `𝔤^c`-valued functions on `S` (as in
`UnitInverseWalksStatementT`(iv)).
* `QGamXT`, `UnitSecondEntryStatementT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Dom

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **`𝔔_{ΓX}`** (`lem:unit-second-entry`): the quadruples whose pair lies in `𝔔'_Γ(□, r)` and which lie in `𝔔^γ_v(□)`
(`QvT`) if `r = 0`. -/
def QGamXT (G : GaugeGroup N) (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' γ β : ℝ) :
    DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  QGam' G ccube cE RX cGam RW n cGam' q r ∩ QvT (hM := hM) (hR := hR) G ccube γ β q r

end Dom

open Classical in
/-- **`lem:unit-second-entry`** (core l. 10780), on the torus (see the module documentation). -/
def UnitSecondEntryStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (Mst cc₀ cE₀ cG₀ aw₀ δD : ℝ), 0 < cc₀ ∧ 0 < cE₀ ∧ 0 < cG₀ ∧ 0 < aw₀ ∧ 0 < δD ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (ccube cE cGam cGam' aw : ℝ), 0 < ccube → ccube ≤ cc₀ → 0 < cE → cE ≤ cE₀ → 0 < cGam → cGam ≤ cG₀ →
    0 < cGam' → cGam' ≤ cGam → 0 < aw → aw ≤ aw₀ →
  ∀ (CinvU θU γr : ℝ), 0 ≤ CinvU → 0 < θU → 0 < γr →
  let δI := min δD θU / 2 ^ 24
  ∀ mM : ℕ, ∃ (CI γU : ℝ), 0 ≤ CI ∧ 0 < γU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  T.mM = mM →
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT T.L T.mT)))),
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  let D := T.ef ⁻¹' (Set.univ : Set (Tor (ellT T.L T.mT)))
  let E := LBond T → Mat
  let F1 := Form1 N (SequenceAverages.N0 T)
  let E3 := Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Gv := fun Φ : Quad T N => GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T)
  let G1 := fun Φ : Quad T N => g1D hG D Φ
  -- the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv)
  ∀ {J₀ : Type} (ω₀ : J₀ → RWalk hD RW) (b₀ : J₀ → ℝ) (K₀ : ℝ → J₀ → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω₀ b₀ (K₀ x)) →
    (∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) (Set.Icc 0 γr)) →
    (∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → ∀ σ, goodσ Φ σ →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
        (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) (Inv μ) = R μ ∧
          Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) = R μ) ∧
        IsWalkExpansion (K₀ x) Φ Inv) →
  -- (i)
  (∃ (IW IW' IO IO' : Type) (ωW : IW → RWalk hD RW) (ωW' : IW' → RWalk hD RW) (ωO : IO → RWalk hD RW)
      (ωO' : IO' → RWalk hD RW) (bO : IO → ℝ) (bO' : IO' → ℝ)
      (KW : IW → Quad T N → F1 →L[ℂ] F1) (KW' : IW' → Quad T N → E3 →L[ℂ] F1)
      (KO : IO → Quad T N → F1 →L[ℂ] F1) (KO' : IO' → Quad T N → E3 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO bO KO ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO' bO' KO' ∧
    (∃ b : IW ⊕ IO → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW ωO) b
      (Sum.elim KW KO)) ∧
    (∃ b : IW' ⊕ IO' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW' ωO') b
      (Sum.elim KW' KO')) ∧
    ∀ Φ, good Φ →
      IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T) -
        deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)) ∧
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (Gv Φ)) ∧
      IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (Gv Φ ∘ₗ fSource Φ.U)) ∧
      IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (G1 Φ - Gv Φ)) ∧
      IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((G1 Φ - Gv Φ) ∘ₗ fSource Φ.U))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (CI * γ) 0 δI ω b K ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb) ∧
      ‖GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb‖ ≤ 1 / 2) ∧
  -- (iii)
  ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : ℝ → J → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * CinvU) 0 δI ω b (K x)) ∧
    (∀ j Φ, ContinuousOn (fun x => K x j Φ) (Set.Icc 0 γr)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
        ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) = R μ ∧
        Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) = R μ) ∧
      IsWalkExpansion (K x) Φ Inv

end WalkFamilies
end CoreLean

end
