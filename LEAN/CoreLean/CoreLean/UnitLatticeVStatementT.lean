module

public import CoreLean.WalkIsWide
public import CoreLean.UnitWalksStatement

@[expose] public section

/-! # The statement of `thm:unit-lattice`(v) on a wide Dirichlet domain `Ω_D`, with the inverses on the `𝔤^c`-valued functions

BALABAN_CORE.tex (`16ab808a179a`, l. 7869–7878, 10648–10660), with `Ω_D = 𝕋` (decision (A)).

`UnitLatticeVStatement` (`UnitWalksStatement.lean`) states (b) with `(x + Γ_S)⁻¹` inverting `x1_S + Γ_S` on all the
matrix-valued data on `S`. For `x = 0` this cannot hold when `𝔤^c ≠ M_N(ℂ)`: `Γ_S` maps into the `𝔤^c`-valued
functions. The core means the functions on `S` with values in `𝔤^c` (l. 10763; `C^{(n)}(Λ) = Γ_{𝖻^*(Λ)}⁻¹`), as in
FINDINGS (7 Dec 2026, 22:00). `UnitLatticeVStatementT` states (b) in the form of `UnitInverseWalksStatementT`(iv):
`Inv = 1_S Inv 1_S`, `Inv` maps the `𝔤^c`-valued functions to such functions, and on these it is a two-sided inverse
of `x1_S + Γ_S`. Everything else is `UnitLatticeVStatement` on a wide Dirichlet domain `Ω_D`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **`thm:unit-lattice`(v), Walks** (core l. 7877), on a wide Dirichlet domain `Ω_D`: `UnitLatticeVStatement` with `Ω_D = 𝕋` and (b)
on the functions on `S` with values in `𝔤^c`. -/
def UnitLatticeVStatementT : Prop :=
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
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)],
    SFBounds.WideDom T (T.ef ⁻¹' ΩD) →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
    let R := restrS (N := N) S n Sb
    let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
    let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
      σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
    -- (a) the walks of `Γ_S`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ)),
      IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b K ∧
      ∀ Φ, good Φ → (∃ σ, goodσ Φ σ) ∧
        ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U Φ.J σ Sb)) ∧
    -- (b) the walks of `(x + Γ_S)⁻¹` on the `𝔤^c`-valued functions on `S`
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : ℝ → I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ)),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ ω b (K x)) ∧
      (∀ ι Φ, ContinuousOn (fun x => K x ι Φ) (Set.Icc 0 γr)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        ∃ Inv : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond T → Matrix (Fin N) (Fin N) ℂ), Inv = R.comp (Inv.comp R) ∧
          (∀ μ : LBond T → Matrix (Fin N) (Fin N) ℂ,(∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb) (Inv μ) = R μ ∧
            Inv (((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb) μ) = R μ) ∧
          IsWalkExpansion (K x) Φ Inv)

end WalkFamilies
end CoreLean

end
