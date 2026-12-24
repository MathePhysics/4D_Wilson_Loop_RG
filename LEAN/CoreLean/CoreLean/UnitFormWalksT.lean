module

public import CoreLean.UnitFormGammaFamily
public import CoreLean.UnitFormLong
public import CoreLean.UnitFormDomains
public import CoreLean.UnitFormSetting
public import CoreLean.UnitFormIndex

@[expose] public section

/-! # `lem:unit-form-walks` (core l. 10673), on the torus: the statement

The statement of the core for `Ω_D = 𝕋` (SECTION10_PLAN.md, 7 Dec 2026), in the frame of the repaired block inverse
(`BlockInverseWalksStatementT`): the inputs of `lem:block-inverse-walks` (the walk setting of the walk sequence `T`, the
family of `Y` on `𝔔_u` with its smallness condition, and the condition of (iv)), the radii `R_X = 50L`, `R_W = 200L`
and `K_Γ = R_W - 20L = 180L` of `def:unit-walks` and `def:block-size`, and the local domains `𝔔_Γ` (`QGam`).

(i) There is a family `(Γ_ι)` on `𝔔_Γ` from data to data with the constants `(C_U, 0, δ_U)` (numbers which depend on
`L`, `G`, `β`, `c_cube` and `r_M` only), whose terms do not depend on the second entry, whose walks have the radii `0`
and `R_X`, whose outputs vanish off `S` and which read their inputs on `S`, such that at every pair `(𝐔, 0)` on
`T^{(0)}` admissible for `𝔔_Γ` and as in `thm:walks` the objects of `def:unit-form` exist (a setting `σ` of the step
with `V^{ref} = Mⁿ(𝐔)`, `c' = 𝖼(𝒪)`, `b' = bOext`) and the family is an expansion of `Γ_S(𝐔, 0)`; the entries are at
most `b_ιe^{-δ_Ud_{ω(ι)}(c₋, c'₋)}‖Z‖`.

(ii) For `□ ∈ 𝒟_n`, `I^U_□ = {ι | X(ω(ι)) ⊂ □̃^{K_Γ}}` and `x ≥ 0`, `F^U_□ = 1_{S_□}(x + Σ_{I^U_□}Γ_ι)1_{S_□}` is defined,
local, holomorphic in the `𝔤^c`-valued variables and covariant as in (W2) at the pairs on `□̃^{K_Γ}` admissible for
`𝔔_Γ`; if `S_□ ≠ ∅`, the terms `ι ∉ I^U_□` satisfy `eq:unit-long-terms` on `S_□`, and at the pairs of (i)
`E^U_□ = 1_{S_□}(x + Γ_S(𝐔, 0))1_{S_□} - F^U_□` satisfies `eq:unit-truncation`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:unit-form-walks`** (core l. 10673), on the torus (see the module documentation). -/
def UnitFormWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube → ∀ rM : ℝ, 0 < rM →
  ∃ (m₀ e₀ mw : ℕ) (Mst aw cE γb δ₀ θΓ Cent cGam CU δU : ℝ), 0 < aw ∧ 0 < cE ∧ 0 < γb ∧ 0 < δ₀ ∧ 0 < θΓ ∧
    0 < Cent ∧ 0 < cGam ∧ 0 ≤ CU ∧ 0 < δU ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT T.L T.mT)))),
  let 𝔔u := Qu (hM := hM) (hR := hR) G ccube
  let 𝔔 := QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam
  let D := T.ef ⁻¹' (Set.univ : Set (Tor (ellT T.L T.mT)))
  let δY := δ₀ / 16
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  ∀ (CY : ℝ) {J : Type} (ωY : J → RWalk hD RW) (bY : J → ℝ)
    (KY : J → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)), 0 ≤ CY →
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔u CY 2 δY ωY bY KY →
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0) → (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ Φ : Quad T N, Admissible hD RW 𝔔u Set.univ Φ → WalkConfig G T Set.univ aw Φ.U →
      IsWalkExpansion KY Φ (yop T hG D Φ.U)) →
    4 * (T.toContSeq).c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((T.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(11 * δY * Mw))))) ≤ γb / 8 →
    (T.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 T.L RW *
      (8 * (T.toContSeq).c1 (1 / 4) θΓ * (T.L : ℝ) ^ (2 : ℤ).natAbs * countN2 T.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (T.L : ℝ) ^ 2) * (Cpu T.L * (T.L : ℝ) ^ 2) * T.L *
        ((δY * Mw)⁻¹ + Real.exp (-(11 * δY * Mw)))) ≤ 1 / 2 →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let E := LBond T → Mat
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let KΓ := RW - 20 * T.L
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    IsLocalDomains G 𝔔 ∧
    -- (i)
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K ∧
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0 ∨ c.2 = RX) ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    (∀ ι Φ, (projD hG T).comp (K ι Φ) = K ι Φ) ∧
    (∀ Φ, good Φ → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb)) ∧
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    ∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      let Sq := {c : LBond T | (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧
        cm c ∈ enl q 0}
      let Iq := {ι : I | (ω ι).X ⊆ enl q KΓ}
      ∀ x : ℝ, 0 ≤ x →
      let F := fun Φ : Quad T N => (restrBonds Sq).comp
        (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq, K ι.1 Φ).comp (restrBonds Sq))
      (∀ Φ, Admissible hD RW 𝔔 (enl q KΓ) Φ → Summable fun ι : Iq => K ι.1 Φ) ∧
      (∀ Φ Φ', Φ.EqOn Φ' (enl q KΓ) → F Φ = F Φ') ∧
      (∀ (U : Config N (SequenceAverages.N0 T))
          (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
            Form1 N (SequenceAverages.N0 T))
          {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
          (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
            Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
        (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (enl q KΓ) (Quad.move U v) →
        AnalyticAt ℂ (fun w => F (Quad.move U (v + φ w))) 0) ∧
      (∀ Φ (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
        Admissible hD RW 𝔔 (enl q KΓ) Φ →
        Admissible hD RW 𝔔 (enl q KΓ) (Φ.gauge u) → ∀ f,
          F (Φ.gauge u) ((dataKind T).act u f) = (dataKind T).act u (F Φ f)) ∧
      (Sq.Nonempty → ∀ ι, ι ∉ Iq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
          Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        let Aq := (restrBonds Sq).comp (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb).comp (restrBonds Sq))
        ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry Aq c c' Z - entry (F Φ) c c' Z‖ ≤
          countND RW * CU * Real.exp (-(11 * δU * Mw)) * Real.exp (-(δU / 2 * T.dF (cm c) (cm c'))) * ‖Z‖

end WalkFamilies
end CoreLean

end
