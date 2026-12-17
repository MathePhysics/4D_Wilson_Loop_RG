import CoreLean.P3V2
import CoreLean.US15f7a

/-! # `thm:unit-lattice`(v), P3V2b: the bodies of the statements used by the assembly

The statements of `lem:unit-form-walks` (UFW2), `lem:unit-inverse-walks` (UIW3), `lem:unit-second-entry` (USE2, after
`m_M`) and of `thm:unit-lattice`(v) (after `m_M`) after their constants, as definitions with the constants as parameters
(their text verbatim), so that the assembly on one sequence is a declaration of its own.
* `UFW2Body`, `UIW3Body`, `USE2mBody`, `ULVBody`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- The body of `UnitFormWalksStatementT2` after its constants. -/
def UFW2Body {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β ccube rM aw δ₀ : ℝ) (m₀ e₀ mw : ℕ) (Mst cE γb θΓ Cent cGam CU δU : ℝ) : Prop :=
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 12 * S.L ≤ S.R →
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
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ Φ : Quad T N, Admissible hD RW 𝔔u Set.univ Φ → WalkConfig G T Set.univ aw Φ.U →
      IsWalkExpansion KY Φ (yop T hG D Φ.U)) →
    4 * (T.toContSeq).c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((T.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(8 * δY * Mw))))) ≤ γb / 8 →
    (T.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 T.L RW *
      (8 * (T.toContSeq).c1 (1 / 4) θΓ * (T.L : ℝ) ^ (2 : ℤ).natAbs * countN2 T.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (T.L : ℝ) ^ 2) * (Cpu T.L * (T.L : ℝ) ^ 2) * T.L *
        ((δY * Mw)⁻¹ + Real.exp (-(8 * δY * Mw)))) ≤ 1 / 2 →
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
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧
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

open Classical in
/-- The body of `UnitInverseWalksStatementT3` after its constants. -/
def UIW3Body {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (rMax β ccube cE cGam CU δU aw : ℝ) (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb Ch cGam' : ℝ) : Prop :=
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  let γf : ℝ := ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹
  let c1 := fun (α δ : ℝ) => (R₀.toContSeq).c1 α δ
  let ND := countND RW
  let γr := max (4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) + 1)
    (2 * c1 (1 / 2) (δU / 2) * countN2 R₀.L RW * CU)
  let κU := Real.sqrt N * ND * CU + 2 * γr + 1
  let θU := min (δU / 4) (γf * δU / (24 * κU * c1 (1 / 2) (δU / 2)))
  let CΓU := 16 * Real.sqrt N / γf
  let CinvU := CΓU * (1 + c1 (1 / 4) (θU / 4))
  let AU := N * CU + (1 + Real.sqrt N)
  ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 12 * S.L ≤ S.R → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT T.L T.mT)))),
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  let θΘU := 8 * c1 (1 / 4) θU * countN2 R₀.L RW * CΓU * AU * Ch * R₀.L * ((δU * Mw)⁻¹ + Real.exp (-(11 * δU * Mw)))
  4 * Real.sqrt N * ND * CU * c1 (1 / 2) (δU / 2) * Real.exp (-(11 * δU * Mw)) ≤ γf / 8 →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let 𝔔 := QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  let E := LBond T → Mat
  let R := restrS S n Sb
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let KΓ := RW - 20 * T.L
  let Sq := fun q : Cube T hM hR => {c : LBond T |
    (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧ cm c ∈ enl q 0}
  let hbar := fun q : Cube T hM hR => LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c => (((hWDir T hM hR hD q (cm c) : ℝ) : ℂ)) • (LinearMap.proj c : E →ₗ[ℂ] Mat))
  ∀ {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    -- the family of `lem:unit-form-walks`(i), (ii)
    IsLocalDomains G 𝔔 →
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K →
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') →
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX) →
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) →
    (∀ ι Φ, (projD hG T).comp (K ι Φ) = K ι Φ) →
    (∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb)) →
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      (Sq q).Nonempty → ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ Sq q, ∀ c' ∈ Sq q, ∀ Z,
          ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
  let Iq := fun q : Cube T hM hR => {ι : I | (ω ι).X ⊆ enl q KΓ}
  let F := fun (q : Cube T hM hR) (x : ℝ) (Φ : Quad T N) => (restrBonds (Sq q)).comp
    (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq q, K ι.1 Φ).comp (restrBonds (Sq q)))
  -- (i)
  (∃ ΓU : Cube T hM hR → ℝ → Quad T N → E →L[ℂ] E,
    (∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty → x ∈ Set.Icc 0 γr →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      ΓU q x Φ = (ΓU q x Φ).comp (restrBonds (Sq q)) ∧ ΓU q x Φ = (restrBonds (Sq q)).comp (ΓU q x Φ) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, (ΓU q x Φ μ) c ∈ G.lieC) ∧
        F q x Φ (ΓU q x Φ μ) = restrBonds (Sq q) μ ∧ ΓU q x Φ (F q x Φ μ) = restrBonds (Sq q) μ) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sq q → μ c = 0) →
        3 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq q),
          ntr ((μ c).conjTranspose * F q x Φ μ c)).re) ∧
      ∀ c c' Z, ‖entry (ΓU q x Φ) c c' Z‖ ≤ 2 * Real.sqrt N / γf * Real.exp (-(θU * T.dF (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    let Dq := {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q ∧ (q.1 : ℕ) = n}
    ∀ ω₁ : Dq → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RW)]) →
      ∀ x ∈ Set.Icc (0 : ℝ) γr,
      (∃ b₁ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₁
        (fun q Φ => (hbar q.1).comp ((ΓU q.1 x Φ).comp (hbar q.1)))) ∧
      (∃ b₂ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₂
        (fun q Φ => (ΓU q.1 x Φ).comp (hbar q.1))) ∧
      ∀ (q : Dq) Φ, ContinuousOn (fun x => ΓU q.1 x Φ) (Set.Icc 0 γr)) ∧
  -- (iv)
  (c1 (1 / 2) (θU / 4) * countN2 R₀.L RW * θΘU ≤ 1 / 2 →
    ∃ (J : Type) (ω' : J → RWalk hD RW) (b' : J → ℝ) (K' : ℝ → J → Quad T N → E →L[ℂ] E),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω' b' (K' x)) ∧
      (∀ j Φ, ContinuousOn (fun x => K' x j Φ) (Set.Icc 0 γr)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K' x j Φ)) ∧
      ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → ∀ σ, goodσ Φ σ →
        ‖GammaS hG S n Set.univ Φ.U 0 σ Sb‖ ≤ γr - 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) (Inv μ) = R μ ∧
            Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) = R μ) ∧
          IsWalkExpansion (K' x) Φ Inv)

open Classical in
/-- The body of `UnitSecondEntryStatementT''` after its constants. -/
def USE2mBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β CinvU θU γr : ℝ) (m₀ e₀ mw : ℕ) (Mst : ℝ) (RX RW : ℕ) (ccube cE cGam cGam' aw δI : ℝ) (mM : ℕ) (CI γU : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 12 * S.L ≤ S.R →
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
  USEBody mw' hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb

open Classical in
/-- The body of `UnitLatticeVStatementT'` after its constants. -/
def ULVBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β rM : ℝ) (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb ccube cE cGam cGam' aw γr : ℝ) (RX RW mM : ℕ) (B δ γU : ℝ) : Prop :=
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
