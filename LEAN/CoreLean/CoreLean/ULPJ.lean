module

public import CoreLean.WalkAS7
public import CoreLean.UIW3
public import CoreLean.ULPI

@[expose] public section

/-!
# `lem:unit-localised-positivity` in the setting of `lem:unit-inverse-walks`

`UnitLocalisedPositivityStatementT`, `unit_localised_positivity_T`: the lemma with its inputs from the earlier lemmata.
In the setting of `UnitInverseWalksStatementT3` (the family `(Γ_ι)` of `lem:unit-form-walks` with the long terms
`eq:unit-long-terms` as there), for a family `(Γ'_κ)` on `𝔔_{ΓX} ⊂ 𝔔_Γ, 𝔔'_Γ` with the constants `(C_Iγ, 0, δ_I)`,
`δ_I ≤ θ_U`, under `eq:unit-inverse-conditions` and `eq:localised-positivity-conditions` (the conditions on `M` of the
rates `δ_U/2` and `δ_I` following from `27M ≥ r₁(½, δ_I/4)`, `r₁(½, ·)` being decreasing): (i) with the inverse, and
(ii) under `eq:localised-positivity-parameters`, with the inverse. The local positivity `eq:unit-local-positivity` at
`x = 0` is `lem:unit-inverse-walks`(i) (`unit_inverse_walks_T3`); for the cubes with `S_□ = ∅` it is trivial.
-/

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **`lem:unit-localised-positivity`** (core l. 10821), on a wide Dirichlet domain `Ω_D`, in the setting of `lem:unit-inverse-walks`
(see the module documentation). -/
def UnitLocalisedPositivityStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube →
  ∀ cE cGam CU δU aw : ℝ, 0 < cE → 0 < cGam → 0 ≤ CU → 0 < δU → 0 < aw →
  ∃ (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb Ch cGam' : ℝ), 1 ≤ Ch ∧ 0 < cGam' ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  let γf : ℝ := ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹
  let c1 := fun (α δ : ℝ) => (R₀.toContSeq).c1 α δ
  let ND := countND RW
  let γr := max (4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) + 1)
    (2 * c1 (1 / 2) (δU / 2) * countN2 R₀.L RW * CU)
  let κU := Real.sqrt N * ND * CU + 2 * γr + 1
  let θU := min (δU / 4) (γf * δU / (24 * κU * c1 (1 / 2) (δU / 2)))
  ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)],
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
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
  ∀ {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    -- the family of `lem:unit-form-walks`(i), (ii)
    IsLocalDomains G 𝔔 →
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K →
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') →
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX) →
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) →
    (∀ ι Φ, (projD hG T).comp (K ι Φ) = K ι Φ) →
    (∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)) →
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      (Sq q).Nonempty → ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ Sq q, ∀ c' ∈ Sq q, ∀ Z,
          ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
  -- the family of `lem:unit-second-entry`(ii) on `𝔔_{ΓX} ⊂ 𝔔_Γ, 𝔔'_Γ`, with `δ_I ≤ θ_U`
  ∀ (𝔔X : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)), (∀ q r, 𝔔X q r ⊆ 𝔔 q r) →
    (∀ q r, 𝔔X q r ⊆ 𝔔' q r) →
  ∀ {I' : Type} (ω' : I' → RWalk hD RW) (b' : I' → ℝ) (K' : I' → Quad T N → E →L[ℂ] E) (CIγ δI : ℝ),
    0 ≤ CIγ → 0 < δI → δI ≤ θU → IsWalkFamily G (dataKind T) (dataKind T) 𝔔X CIγ 0 δI ω' b' K' →
  -- `eq:localised-positivity-conditions`, with `C_hL = C_{pu}L²·L`
  96 * Real.sqrt N * ND ^ 2 * (Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L) ^ 2 * CU * c1 (1 / 2) (δU / 2) ≤
    γf * δU ^ 2 * Mw ^ 2 →
  32 * Real.sqrt N * ND * CIγ * c1 (1 / 2) δI ≤ γf →
  (R₀.toContSeq).r1 (1 / 2) (δI / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
  -- (i)
  (∀ (Y : Set (Site (SequenceAverages.N0 T))),
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty →
      enl q (RW + 9) ⊆ Y) →
    ∀ (J : Set I) (J' : Set I'), (∀ ι ∈ J, (ω ι).X ⊆ Y) → (∀ κ ∈ J', (ω' κ).X ⊆ Y) →
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty →
      ∀ ι, (ω ι).X ⊆ enl q KΓ → ι ∈ J) →
    ∀ Φ : Quad T N, Admissible hD RW 𝔔X Y Φ →
      Summable (fun ι : J => K ι.1 Φ) ∧ Summable (fun κ : J' => K' κ.1 Φ) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
        3 / 8 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw' hmw hC Sb),
          ntr ((μ c)ᴴ * ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ c)).re) ∧
      (∀ V : Submodule ℂ E, (∀ μ ∈ V, (∀ c, μ c ∈ G.lieC) ∧ ∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
        ∀ A : V →ₗ[ℂ] V, (∀ μ : V, ∀ c ∈ ulpS S mw' hmw hC Sb,
          (A μ : E) c = ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ c) →
        Function.Bijective A ∧ ∀ μ : V, (γf / 4) ^ 2 * ∑ c, hs2 ((μ : E) c) ≤ ∑ c, hs2 ((A μ : E) c))) ∧
  -- (ii)
  ∀ {m nT : ℕ}, 4 < T.L → (20 + 2 * RW) * T.L * T.L ^ T.mM ≤ T.L ^ m → T.Ω (nT + 1) = ∅ →
    m + nT ≤ T.mT + T.k →
  ∀ (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (κp : ℝ),
    0 ≤ κp → 2 ^ 14 * κp ≤ δI * (T.L : ℝ) ^ m →
    (∀ c ∈ paramCubes (S := T) m nT Yc, ‖s c‖ ≤ Real.exp κp) →
    (∀ c ∈ paramCubes (S := T) m nT Yc, c ∉ σ → s c = 0) →
  ∀ D : ℝ, 0 < D →
    (∀ c ∈ ulpS S mw' hmw hC Sb, ∀ q' : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q' → ∀ r ≤ RW,
      (∃ x ∈ enl q' (r + 9), ∃ c0 ∈ paramCubes (S := T) m nT Yc, T.ef x ∈ cell (piSide (S := T) m nT) c0) →
      ∀ z ∈ enl q' (r + 9), D ≤ T.dF (cm c) z) →
    -- `eq:localised-positivity-parameters`
    32 * Real.sqrt N * ND * (CU + CIγ) * c1 (1 / 2) (δI / 4) * Real.exp (16 * κp) * Real.exp (-(δI / 2 * D)) ≤
      γf →
  ∀ Φ : Quad T N, Admissible hD RW 𝔔X (YSigma (S := T) m nT Yc σ) Φ →
    (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
      1 / 4 * γf * ∑ c, hs2 (μ c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw' hmw hC Sb), ntr ((μ c)ᴴ *
          (opParam (S := T) m nT Yc ω K s Φ μ + opParam (S := T) m nT Yc ω' K' s Φ μ) c)).re) ∧
    (∀ μ : E, (∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
      ∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw' hmw hC Sb), hs2 ((opParam (S := T) m nT Yc ω K s Φ μ +
          opParam (S := T) m nT Yc ω' K' s Φ μ -
          ((∑' ι : {ι | meetCells (S := T) m nT Yc (ω ι) = ∅}, K ι.1 Φ) +
            ∑' κ : {κ | meetCells (S := T) m nT Yc (ω' κ) = ∅}, K' κ.1 Φ) μ) c) ≤
        (4 * Real.sqrt N * c1 (1 / 2) (δI / 4) * ND * (CU + CIγ) * Real.exp (16 * κp) *
          Real.exp (-(δI / 2 * D))) ^ 2 * ∑ c, hs2 (μ c)) ∧
    (∀ V : Submodule ℂ E, (∀ μ ∈ V, (∀ c, μ c ∈ G.lieC) ∧ ∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
      ∀ A : V →ₗ[ℂ] V, (∀ μ : V, ∀ c ∈ ulpS S mw' hmw hC Sb, (A μ : E) c =
        (opParam (S := T) m nT Yc ω K s Φ μ + opParam (S := T) m nT Yc ω' K' s Φ μ) c) →
      Function.Bijective A ∧ ∀ μ : V, (γf / 4) ^ 2 * ∑ c, hs2 ((μ : E) c) ≤ ∑ c, hs2 ((A μ : E) c))

open Classical in
/-- **`lem:unit-localised-positivity`** (core l. 10821) on a wide Dirichlet domain `Ω_D`, in the setting of `lem:unit-inverse-walks`
(see the module documentation). -/
theorem unit_localised_positivity_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitLocalisedPositivityStatementT G hG := by
  intro R₀ hL28
  obtain ⟨rMax, hr0, h⟩ := unit_inverse_walks_T3 hG hGc hconn R₀ hL28
  refine ⟨rMax, hr0, fun β hβ hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw => ?_⟩
  obtain ⟨m₀, e₀, mw, M₁, R₁, Mst, ϱb, Ch, cGam', hCh, hcG', h'⟩ :=
    h β hβ hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
  refine ⟨m₀, e₀, mw, M₁, R₁, Mst, ϱb, Ch, cGam', hCh, hcG', ?_⟩
  intro RX RW γf c1 ND γr κU θU rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC T
    hM hR e m' hme heM hWS hsep ΩD hD hWD Mw hc1 Sb hSb 𝔔 𝔔' E R goodσ KΓ Sq I ω b K h𝔔 hK hind hrad hRK hπK hexpU
    hentK hlongK 𝔔X hX hX' I' ω' b' K' CIγ δI hCIγ hδI hδIθ hK' hc2 hc3 hr3
  obtain ⟨⟨ΓU, hΓU, -⟩, -⟩ := h' rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC hM hR hme heM hWS
    hsep hD hc1 Sb hSb ω b K h𝔔 hK hind hrad hRK hπK hexpU hentK hlongK
  -- the numbers
  have hTL : T.L = R₀.L := hWS.1
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (show 0 < R₀.L by omega)
  have hγf : 0 < γf := by show 0 < ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹; positivity
  have hc1T : ∀ α δ, c1 α δ = (T.toContSeq).c1 α δ := fun α δ => CoreLean.SFBounds.c1_congr hTL.symm α δ
  have hγr0 : 0 ≤ γr := le_max_of_le_left (by
    have := c1_nonnegS R₀ (1 / 2) (2 * δU)
    have hN := Real.sqrt_nonneg (N : ℝ)
    have hND : (0 : ℝ) ≤ ND := by show (0 : ℝ) ≤ countND RW; unfold countND; positivity
    show 0 ≤ 4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) + 1
    have : 0 ≤ 4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) := by positivity
    linarith)
  have hδIU : δI ≤ δU := by
    have h1 : θU ≤ δU / 4 := min_le_left _ _
    linarith
  have hR3 : 3 ≤ S.R := by have := S.three_le_L; omega
  have hr3T : (T.toContSeq).r1 (1 / 2) (δI / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [r1_congrL hTL (1 / 2) (δI / 4)]; exact hr3
  have hr1 : (T.toContSeq).r1 (1 / 2) (δU / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
    (r1_anti T (by norm_num) (by positivity) (by linarith)).trans hr3T
  have hr2 : (T.toContSeq).r1 (1 / 2) δI ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
    (r1_anti T (by norm_num) (by positivity) (by linarith)).trans hr3T
  have hc1' : 4 * Real.sqrt N * countND RW * CU * (T.toContSeq).c1 (1 / 2) (δU / 2) *
      Real.exp (-(11 * δU * (T.L : ℝ) ^ T.mM)) ≤ γf / 8 := by rw [← hc1T]; exact hc1
  have hc2' : 96 * Real.sqrt N * countND RW ^ 2 * (Cpu T.L * (T.L : ℝ) ^ 2 * T.L) ^ 2 * CU *
      (T.toContSeq).c1 (1 / 2) (δU / 2) ≤ γf * δU ^ 2 * ((T.L : ℝ) ^ T.mM) ^ 2 := by
    have e : Cpu T.L * (T.L : ℝ) ^ 2 * T.L = Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L := by rw [hTL]
    rw [← hc1T, e]; exact hc2
  have hc3' : 32 * Real.sqrt N * countND RW * CIγ * (T.toContSeq).c1 (1 / 2) δI ≤ γf := by rw [← hc1T]; exact hc3
  -- the long terms and the local positivity at `x = 0`
  have hlong : ∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ ι, ¬ (ω ι).X ⊆ enl q (RW - 20 * T.L) → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ ulpSq S mw' hmw hC Sb q, ∀ c' ∈ ulpSq S mw' hmw hC Sb q, ∀ Z,
          ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * (T.L : ℝ) ^ T.mM)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ :=
    fun q hq hqn ι hX Φ hadm c hc c' hc' Z => hlongK q hq hqn ⟨c, hc⟩ ι hX Φ hadm c hc c' hc' Z
  have hpos : ∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ Φ, Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      ∀ ν : LBond T → Mat, (∀ c, ν c ∈ G.lieC) → (∀ c, c ∉ ulpSq S mw' hmw hC Sb q → ν c = 0) →
        3 / 4 * γf * ∑ c, hs2 (ν c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpSq S mw' hmw hC Sb q),
          ntr ((ν c)ᴴ * ((restrBonds (ulpSq S mw' hmw hC Sb q)).comp ((((0 : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (LBond T → Mat) +
            ∑' ι : {ι : I | (ω ι).X ⊆ enl q (RW - 20 * T.L)}, K ι.1 Φ).comp
              (restrBonds (ulpSq S mw' hmw hC Sb q)))) ν c)).re := by
    intro q hq hqn Φ hadm ν hνL hνS
    by_cases hne : (Sq q).Nonempty
    · have hU := hΓU q 0 Φ hq hqn hne ⟨le_rfl, hγr0⟩ hadm
      have hU4 := hU.2.2.2.1 ν hνL hνS
      beta_reduce at hU4
      convert hU4 using 4
      · exact Iff.rfl
      · rfl
    · have hν0 : ∀ c, ν c = 0 := fun c => hνS c fun hc => hne ⟨c, hc⟩
      have h1 : ∑ c, hs2 (ν c) = 0 := Finset.sum_eq_zero fun c _ => by rw [hν0 c]; simp [hs2, ntr]
      have h2 : ∀ c, ntr ((ν c)ᴴ * ((restrBonds (ulpSq S mw' hmw hC Sb q)).comp ((((0 : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (LBond T → Mat) +
            ∑' ι : {ι : I | (ω ι).X ⊆ enl q (RW - 20 * T.L)}, K ι.1 Φ).comp
              (restrBonds (ulpSq S mw' hmw hC Sb q)))) ν c) = 0 := fun c => by
        rw [hν0 c, Matrix.conjTranspose_zero, Matrix.zero_mul]; simp [ntr]
      rw [h1, Finset.sum_eq_zero fun c _ => h2 c]
      simp
  refine ⟨fun Y hY J J' hJ hJ' hIq Φ hΦ => ?_, ?_⟩
  · obtain ⟨hs1, hs2', hp⟩ := unit_localised_positivity_i S hn mw' hmw hC hG hD hR3 hsep 𝔔 𝔔' 𝔔X hX hX' Sb hSb ω b
      K hCU hδU hK hlong hpos ω' b' K' hCIγ hδI hK' hc1' hc2' hc3' hr1 hr2 Y hY J J' hJ hJ' hIq Φ hΦ
    exact ⟨hs1, hs2', hp, unit_localised_positivity_i_inverse S hn mw' hmw hC hG hD hR3 hsep 𝔔 𝔔' 𝔔X hX hX' Sb hSb
      ω b K hCU hδU hK hlong hγf hpos ω' b' K' hCIγ hδI hK' hc1' hc2' hc3' hr1 hr2 Y hY J J' hJ hJ' hIq Φ hΦ⟩
  · intro m nT h4L hMw hnT hmn Yc σ s κp hκ hδM hs hs0 D hD0 hDist hc4 Φ hΦ
    have hc4' : 32 * Real.sqrt N * countND RW * (CU + CIγ) * (T.toContSeq).c1 (1 / 2) (δI / 4) *
        Real.exp (16 * κp) * Real.exp (-(δI / 2 * D)) ≤ γf := by rw [← hc1T]; exact hc4
    obtain ⟨hA, hB, hC'⟩ := unit_localised_positivity_ii S hn mw' hmw hC hG hD hR3 hsep 𝔔 𝔔' 𝔔X hX hX' Sb hSb ω b K
      hCU hδU hK hlong hγf hpos ω' b' K' hCIγ hδI hK' hc1' hc2' hc3' hδIU h4L hMw hnT hmn Yc σ s hκ hδM hs hs0 hD0
      hDist hc4' hr3T Φ hΦ
    refine ⟨hA, fun μ hμ => ?_, hC'⟩
    have h := hB μ hμ
    rw [← hc1T] at h
    exact h

end WalkFamilies
end CoreLean

end
