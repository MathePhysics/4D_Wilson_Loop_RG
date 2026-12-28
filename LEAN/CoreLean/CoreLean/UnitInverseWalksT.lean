module

public import CoreLean.UnitFormWalksT
public import CoreLean.UnitInverseForm
public import CoreLean.PresLieBase

@[expose] public section

/-! # `lem:unit-inverse-walks` (core l. 10740), on a wide Dirichlet domain `Ω_D`: the statement

The statement of the core for `Ω_D = 𝕋`, for the family `(Γ_ι)` of `lem:unit-form-walks`(i), (ii): here any family
with the conclusions of `UnitFormWalksStatementT` for given numbers `c_E`, `c_Γ`, `C_U`, `δ_U` and `a_w` (the constants of
that statement are existential, and its family is passed through its properties). The numbers
`eq:unit-inverse-constants` are formed from `C_U`, `δ_U`, `γ_f = (120·2^{17}L^{16})^{-1}` (`lem:unit-form-trivial`) and
`C_h`; `c'_Γ` is a number of the statement, small enough for `lem:block-extension`(d) and for the admissibility of the
configurations `e^{ia₀t𝐁}` of the proof (core: `c'_Γ = c_Γ/(2t₀C_E)`); `𝔔'_Γ = QGam'`.

The operators of the core act on the functions with values in `𝔤^c` (`Γ_S` takes its values there, `GammaSL`); on the
matrix-valued data of the formalisation `x + Γ_S` is not onto for `x = 0` when `𝔤^c ≠ M_N`, so the inverses are
stated on the `𝔤^c`-valued functions: they map them to such functions and invert the operators there. The proof shifts
the operators by `1 − π` off `𝔤^c` (the family `(π𝒦_ιπ)` with the terms `h̄_□(1 − π)h̄_□`, as for the block form), which
changes the numbers of the core as follows: `κ_U = √NN_𝒟C_U + 2γ_r + 1` (the entries of `x + πΓ_Sπ` on `𝔤^c` and
`x + 1` off it, `decay_embK`), `C^U_Γ = 16√N/γ_f` is the
entry bound `2√N/γ_f` times `8` (the bonds at a point in the block norm, `gam_family`), `A_U = NC_U + 1 + √N` is the
constant of the shifted family (`‖πZ‖ ≤ √N‖Z‖`, `‖(1 − π)Z‖ ≤ (1 + √N)‖Z‖`), and `θ^U_Θ` has the factor `8` of
`ParametrixWalksStatement` with `A_U`. The family is assumed to satisfy `π𝒦_ι = 𝒦_ι` (its terms are `1_Sπ(⋯)`,
`UnitFormWalksStatementT`), so that `F^U_□` and the shifted operator agree on the `𝔤^c`-valued functions.

(i) For `□ ∈ 𝒟_n` with `S_□ ≠ ∅`, `x ∈ [0, γ_r]` and every pair on `□̃^{R_W+9}` admissible for `𝔔'_Γ`, `F^U_□` is
invertible on the functions on `S_□`, `eq:unit-local-positivity` holds (with the core's `‖μ‖_2² = Σ_c|μ(c)|²`, the
Hilbert–Schmidt norm of the normalised trace, `hs2`; core l. 101, 693), and `Γ^U_□ = (F^U_□)^{-1}1_{S_□}` has the entries
`‖Γ^U_□[c, c']Z‖ ≤ 2√Nγ_f^{-1}e^{-θ_Ud(c₋, c'₋)}‖Z‖`;
(ii) `h̄_□Γ^U_□h̄_□` and `Γ^U_□h̄_□` with the walks `((□, R_W))` form families on `𝔔'_Γ` with `(C^U_Γ, 0, θ_U)`, continuous
in `x`;
(iv) if `c₁(½, θ_U/4)N''θ^U_Θ ≤ ½`, there is a family on `𝔔'_Γ` with `(C^U_inv, 0, θ_U/8)`, continuous in `x`, and at every
pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔'_Γ` and as in `thm:walks`, `‖Γ_S(𝐔, 0)‖ ≤ γ_r - 1`, `x + Γ_S(𝐔, 0)` is
invertible on the functions on `S`, and the family is an expansion of its inverse. Part (iii) of the core is the
hypothesis (c) and the conclusion (i) of `lem:parametrix-walks` in the proof of (iv). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:unit-inverse-walks`** (core l. 10740), on a wide Dirichlet domain `Ω_D` (see the module documentation). -/
def UnitInverseWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube →
  ∀ cE cGam CU δU aw : ℝ, 0 < cE → 0 < cGam → 0 ≤ CU → 0 < δU → 0 < aw →
  ∃ (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb rMax Ch cGam' : ℝ), 0 < rMax ∧ 1 ≤ Ch ∧ 0 < cGam' ∧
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
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)],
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
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0 ∨ c.2 = RX) →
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
      ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T ΩD aw Φ.U → ∀ σ, goodσ Φ σ →
        ‖GammaS hG S n ΩD Φ.U 0 σ Sb‖ ≤ γr - 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb) (Inv μ) = R μ ∧
            Inv (((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb) μ) = R μ) ∧
          IsWalkExpansion (K' x) Φ Inv)

end WalkFamilies
end CoreLean

end
