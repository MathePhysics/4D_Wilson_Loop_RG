import CoreLean.P3V0
import CoreLean.UnitLatticeVStatementT

/-! # `thm:unit-lattice`(v) on the torus: the repaired statement

`UnitLatticeVStatementT'`: `UnitLatticeVStatementT` (core l. 7869–7878, 10648–10660) in the form in which the lemmata of
the walk layer prove it (FINDINGS 9 Dec 2026, 19:14):
* the order of the choices: the bound `r_max` of the radius of the coordinate settings first (`G`, `L` only), the numbers
  `c_cube, c_E, c_Γ, c'_Γ, a_w, γ_r` and the thresholds on `m₀, e₀, m_w, M⋆` next, then for every `m_M` the constants
  `B, δ` of the families and the bound `γ_U` of `γ` (the constants of `lem:unit-second-entry` depend on `m_M`);
* the local domains `𝔔_{ΓX}` of `lem:unit-second-entry` (`QGamXT`, reading the second entry on `□̃⁹`);
* the good quadruples with `K` a `2`-form and `ψ` with values in `𝔤^c` (as in `lem:unit-second-entry`);
* the hypotheses on the sequence of `lem:unit-inverse-walks` and `thm:walks` (`WalkSetting`, `27(20 + 2R_W)L ≤ R`, the
  thresholds `M₁, R₁, ϱ_b`, the old sequence wide), and `R_X = 50L`, `R_W = 200L`.
(b) is stated, as in `UnitLatticeVStatementT`, on the functions with values in `𝔤^c`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **`thm:unit-lattice`(v), Walks**, on the torus, repaired (see the module documentation). -/
def UnitLatticeVStatementT' : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
  ∃ (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb ccube cE cGam cGam' aw γr : ℝ),
    0 < ccube ∧ 0 < cE ∧ 0 < cGam ∧ 0 < cGam' ∧ 0 < aw ∧ 0 < γr ∧
    cGam' ≤ cGam ∧ cGam ≤ cE ∧ cE ≤ ccube ∧ ccube ≤ 1 / 48 ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ mM : ℕ, ∃ (B δ γU : ℝ), 0 ≤ B ∧ 0 < δ ∧ 0 < γU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 12 * S.L ≤ S.R → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  (walkSeq S n mw' hmw hC).mM = mM →
  ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
    (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ},
    m' + 1 ≤ e → e + 1 ≤ (walkSeq S n mw' hmw hC).mM →
    WalkSetting R₀ m₀ e₀ mw Mst (walkSeq S n mw' hmw hC) e m' →
    27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
  ∀ (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR
    (Set.univ : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT)))),
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    let T := walkSeq S n mw' hmw hC
    let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
    let R := restrS (N := N) S n Sb
    let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
    let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
      σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
    -- (a) the walks of `Γ_S`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ)),
      IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b K ∧
      ∀ Φ, good Φ → (∃ σ, goodσ Φ σ) ∧
        ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb)) ∧
    -- (b) the walks of `(x + Γ_S)⁻¹` on the `𝔤^c`-valued functions on `S`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : ℝ → I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ)),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b (K x)) ∧
      (∀ ι Φ, ContinuousOn (fun x => K x ι Φ) (Set.Icc 0 γr)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        ∃ Inv : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ), Inv = R.comp (Inv.comp R) ∧
          (∀ μ : LBond T → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) = R μ ∧
            Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) = R μ) ∧
          IsWalkExpansion (K x) Φ Inv)

end WalkFamilies
end CoreLean

end
