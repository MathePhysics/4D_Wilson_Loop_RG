module

public import CoreLean.UIW2

@[expose] public section

/-! # `lem:unit-inverse-walks` (core l. 10740) on a wide Dirichlet domain `Ω_D`, for the family of `Γ_S(𝐔, 0)` with the radii at most `2`
or `R_X`

`UnitInverseWalksStatementT3`, `unit_inverse_walks_T3`: `UnitInverseWalksStatementT` with the hypothesis on the radii
of the family of `lem:unit-form-walks` weakened from `0` or `R_X` to at most `2` or `R_X` (the family of
`unit_form_walks_T2`; FINDINGS 9 Dec, radius defect). The proof of `unit_inverse_walks_T` does not use the radii. The bound `r_max` of the radius of the coordinate settings
is chosen first: it depends on `G` and `L` only (`log_mem_lie`), and `thm:unit-lattice`(v) needs it before the numbers
of `lem:unit-form-walks`, which depend on the radius. -/

open scoped Matrix.Norms.L2Operator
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
/-- **`lem:unit-inverse-walks`** (core l. 10740), on a wide Dirichlet domain `Ω_D` (see the module documentation). -/
def UnitInverseWalksStatementT3 (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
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
    let ω' := uipW hD ω KΓ
    let K' := uipKR hG hD 𝔔' K ω KΓ {c : LBond T | c ∈ sBondSet S n Sb}
    ∃ b' : uipIdx hD ω KΓ → ℝ,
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


open Classical in
/-- **`lem:unit-inverse-walks`** (BALABAN_CORE.tex, l. 10740–10770) on a wide Dirichlet domain `Ω_D`. -/
theorem unit_inverse_walks_T3 {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitInverseWalksStatementT3 G hG := by
  intro R₀ hL28
  obtain ⟨r, hr0, hr4, hlogG⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨r / (16 * Lr (hS R₀)), div_pos hr0 (mul_pos (by norm_num) (Lr_pos (hS R₀))), ?_⟩
  intro β hβ hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
  obtain ⟨M₁a, R₁a, ϱa, hTriv⟩ := trivLandau_final hG hGc hconn R₀
  obtain ⟨M₁b, R₁b, ϱbb, hLow⟩ := gammaS_trivial_lower hG hGc hconn R₀
  obtain ⟨hγf0, hγf1, hCent1, hcG'0, hc256, hc32, ht₀', hthr, hθU0, hθU4, hθ1, hθ8a, hθ8b, hθ8c, hpow, hA, hθx,
    hsmT0⟩ := uiw_numbers (N := N) R₀ hccube hcE hcGam hCU hδU
  have hLr := Lr_pos (hS R₀)
  refine ⟨0, 0, max M₁a M₁b, max M₁a M₁b, max R₁a R₁b, uiwMst N R₀ CU δU, max ϱa ϱbb,
    Cpu R₀.L * (R₀.L : ℝ) ^ 2, uiwCG N R₀ ccube cE cGam CU δU, ?_, hcG'0, ?_⟩
  · have h3 := three_le_Cpu R₀.L
    have hL1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast R₀.Lpos)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h3]) hL1
  intro RX RW γf c1 ND γr κU θU CΓU CinvU AU rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw
    hC T hM hR e m' hme heM hWS hsep ΩD hD hWD Mw θΘU hsmE Sb hSb 𝔔 𝔔' E R goodσ KΓ Sq hbar I ω b K h𝔔 hK hind hrad
    hRK hπK hexpU hentK hlongK Iq F
  have hγf0' : 0 < γf := hγf0
  have hγf1' : γf ≤ 1 := hγf1
  have hCent1' : 1 ≤ 2 * Real.sqrt N / γf := hCent1
  have hθU0' : 0 < θU := hθU0
  have hθU4' : θU ≤ δU / 4 := hθU4
  have hθ1' : θU ≤ 1 := hθ1
  -- the basic facts
  obtain ⟨hTL, h10T, -, -, -, hmwM, -, hlevT, hRM21, hMstT⟩ := hWS
  have hTLr : (T.L : ℝ) = R₀.L := by exact_mod_cast hTL
  have hRM1 : T.L ≤ T.R * T.L ^ T.mM := L_le_RM hR
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMw1 : (1 : ℝ) ≤ (T.L : ℝ) ^ T.mM := one_le_pow₀ hL1
  have hRMe : ((T.R * T.L ^ T.mM : ℕ) : ℝ) = (T.R : ℝ) * (T.L : ℝ) ^ T.mM := by push_cast; ring
  have hMwRM : (T.L : ℝ) ^ T.mM ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hRMe]
    have hR1' : (1 : ℝ) ≤ T.R := by exact_mod_cast T.one_le_R
    have := mul_le_mul_of_nonneg_right hR1' (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ T.mM)
    linarith only [this]
  have hL3 := S.three_le_L
  have hR4 : 4 ≤ S.R := by omega
  have hRW0 : RW ≠ 0 := by show 200 * R₀.L ≠ 0; omega
  have hRWX : RW ≠ RX := by show 200 * R₀.L ≠ 50 * R₀.L; omega
  have hKW : KΓ ≤ RW := Nat.sub_le _ _
  have hKW9 : KΓ ≤ RW + 9 := hKW.trans (Nat.le_add_right _ _)
  have h32 : 32 * T.L ≤ KΓ := by show 32 * T.L ≤ 200 * R₀.L - 20 * T.L; rw [hTL]; omega
  have hhS : hS S = hS R₀ := by show (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hh : 1 ≤ hS S := by show 1 ≤ (S.L - 1) / 2; omega
  have hmT : 1 ≤ S.mT := by
    by_contra h0
    have e0 : S.mT = 0 := by omega
    rw [e0, pow_zero] at h10
    have := Nat.one_le_pow S.mM S.L (by omega)
    omega
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    refine Nat.mul_le_mul hR4 (Nat.le_self_pow (fun h0 => ?_) _)
    have h1 : mw' ≤ S.mM := hmw
    have h2 : 12 ≤ S.L ^ mw' := hM
    rw [show mw' = 0 by omega, pow_zero] at h2
    omega
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW hWr =>
    (hlogG W hW r hWr le_rfl).1
  have hrMG : rM ≤ r / (16 * Lr (hS S)) := by rw [hhS]; exact hrMmax
  have hmax6 : 6 * S.L * R₁a * M₁a ≤ S.R * S.L ^ S.mM ∧ 6 * S.L * R₁b * M₁b ≤ S.R * S.L ^ S.mM :=
    ⟨le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hR1,
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (le_max_right _ _)) hR1⟩
  -- `M₁ ≤ L^{m_w}`, and the domain is the torus or a union of cubes of the walk grid
  have hM1w : max M₁a M₁b ≤ S.L ^ mw' :=
    (Nat.lt_pow_self (by omega : 1 < S.L)).le.trans (Nat.pow_le_pow_right S.Lpos hmwM)
  have hcells := cells_of_gridDirichlet T hM hR hD
  have hTriv' := hTriv S n hSL mw' hmw ((le_max_left _ _).trans hM1w) hmax6.1 ((le_max_left _ _).trans hϱ) h10 ΩD
    (isWide_oldSeq n hWD.out) hcells
  have hcomp := AverageHolo.carrier_le_complexified G hGc hconn
  -- the lower bound `γ_f` at the trivial pair
  have hlow : ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = RelativeAverage.oneC →
      σ.cset = Finset.univ.filter (· ∈ cO S n) → (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
      ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
        γf * ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
          (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ
            (GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ)).re := by
    intro σ hV hc hbs μ hμ
    have h := hLow S n hn hSL mw' hmw ((le_max_right _ _).trans hM1w) hmax6.2 ((le_max_right _ _).trans hϱ) h10 hRM4 hΩ2
      ΩD hWD.out hcells σ hV hc hbs hh hmT (le_trans (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4) (hlevT n)) hLog hrM hrMG hSb μ hμ
    have e : ((2 * hS S + 1 : ℕ) : ℝ) = R₀.L := by rw [← L_eq S, hSL]
    rw [e] at h
    exact h
  have hsmT : 4 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) δU *
      (Real.sqrt N * (2 * (countND RW * CU) / uiwT0 N R₀ CU δU)) ≤ γf / 8 := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    exact hsmT0
  have hsmE' : 4 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (δU / 2) * (Real.sqrt N * (countND RW * CU *
      Real.exp (-(11 * δU * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM)))) ≤ γf / 8 := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    have h := hsmE
    convert h using 1
    ring
  -- the conditions on `M`
  have hr1 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) (δU / 2) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8a).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  have hr2 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) δU ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8b).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  have hr3 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) (2 * δU) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8c).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  -- the facts of (i) at the pairs of the statement
  have hPF : ∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q →
      {c : LBond (walkSeq S n mw' hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}.Nonempty → 0 ≤ x → x ≤ γr →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      UIPairFacts hG (fun q => {c : LBond (walkSeq S n mw' hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0})
        (fun q Φ => ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x γf θU q Φ := by
    intro q x Φ hq hne hx0 hxr hΦ
    have hqn := sbond_index S hn mw' hmw hC hD hR4 hSb q hq hne.choose hne.choose_spec.1 hne.choose_spec.2
    exact uip_facts hG hGc hcomp S n hn hmw hC hD hRW0 hRWX hKW hsep hcG'0 hc32 hCU hδU haw h𝔔 hK hind hπK Sb hSb
      hexpU q (fun ι h Φ' hΦ' c hc c' hc' Z => hlongK q hq hqn hne ι h Φ' hΦ' c hc c' hc' Z) hTriv' hh hmT hLog
      hrM hrMG hγf0' hγf1' hlow ht₀' hthr hsmT hsmE' hr1 hr2 hq hqn hx0 Φ hΦ
      (by rw [CoreLean.SFBounds.c1_congr hTL]; exact hθx x hx0 hxr)
  have h𝔔' : IsLocalDomains G 𝔔' := qGam'_localDomains (n := n) hG hc256 RX RW h𝔔
  have hMc : ∀ k : ℕ, k ≤ 3 → (T.toContSeq).r1 (1 / 4) (θU / 2 ^ k) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      (T.toContSeq).r1 (1 / 2) (θU / 2 ^ k) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      4 * |((0 : ℤ) : ℝ)| * Real.log T.L ≤ θU / 2 ^ k * ((T.R * T.L ^ T.mM : ℕ) : ℝ) := fun k hk => by
    refine ⟨?_, ?_, ?_⟩
    · rw [CoreLean.SFBounds.r1_congr hTL]
      exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) (hpow k hk)).trans
        ((le_max_left _ _).trans (hMstT.trans hMwRM))
    · rw [CoreLean.SFBounds.r1_congr hTL]
      exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) (hpow k hk)).trans
        ((le_max_right _ _).trans (hMstT.trans hMwRM))
    · simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
      positivity
  have hγr' : 4 * Real.sqrt N * countND RW * CU * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (2 * δU) + 1 ≤
      γr := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    exact le_max_left _ _
  have hCinv : CinvU = 8 * (2 * Real.sqrt N / γf) *
      (1 + ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (θU / 4)) := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    show 16 * Real.sqrt N / γf * (1 + (R₀.toContSeq).c1 (1 / 4) (θU / 4)) = _
    ring
  -- (i) and (ii)
  obtain ⟨ΓU, hi, hii⟩ := uip_i_ii hG hD hRM1 h𝔔 h𝔔' (fun Y Φ h => adm_QGam_of_QGam' hRW0 hRWX h) hδU.le hK hKW9
    n Sq (fun q c hc => hc.2) hγf0' hθU0'.le (CΓU := CΓU)
    (by show 16 * Real.sqrt N / γf = 8 * (2 * Real.sqrt N / γf); ring) hPF F (fun _ _ _ => rfl) hbar (fun _ => rfl)
  refine ⟨⟨ΓU, fun q x Φ hq hqn hne hx hΦ => ?_, hii⟩, fun hsmall => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hi q x Φ hq hqn hne hx hΦ
    refine ⟨a1, a2, a3, fun μ hμ h0 => ?_, a5⟩
    convert a4 μ hμ h0 using 4
  -- (iv)
  have hsm : (T.toContSeq).c1 (1 / 2) (θU / 4) * countN2 T.L RW *
      (8 * (T.toContSeq).c1 (1 / 4) θU * (T.L : ℝ) ^ (0 : ℤ).natAbs * countN2 T.L RW * (8 * (2 * Real.sqrt N / γf)) *
        (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) * (Cpu T.L * (T.L : ℝ) ^ 2) * T.L *
        ((δU * (T.L : ℝ) ^ T.mM)⁻¹ + Real.exp (-(11 * δU * (T.L : ℝ) ^ T.mM)))) ≤ 1 / 2 := by
    have hN2 : 0 ≤ countN2 T.L RW := by unfold countN2; positivity
    have hc1a := c1_pos T (α := 1 / 2) (δ := θU / 4) (by norm_num) (div_pos hθU0' (by norm_num))
    have hc1b := c1_pos T (α := 1 / 4) (δ := θU) (by norm_num) hθU0'
    have hCpu := three_le_Cpu T.L
    exact aux_small (by rw [CoreLean.SFBounds.c1_congr hTL]) (by rw [CoreLean.SFBounds.c1_congr hTL]) (by rw [hTL]) (by ring) (by rw [hTL]) hTLr
      (by simp) hA hc1a.le hc1b.le hN2 (by positivity) (by positivity) (by positivity) (by positivity) hsmall
  exact uip_iv hG S n hn hmw hC hD hRW0 hRWX hsep h32 hKW9 hR4 hc256 hCU hδU h𝔔 hK hπK Sb hSb hRK goodσ hexpU hlongK
    hγf0' hθU0' hθU4' hθ1' hCent1' hPF hMc hsm hr3 hγr' hCinv

end WalkFamilies
end CoreLean

end
