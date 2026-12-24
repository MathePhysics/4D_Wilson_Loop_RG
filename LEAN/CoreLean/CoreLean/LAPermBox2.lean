module

public import CoreLean.LAPermBox1
public import CoreLean.LAIVNear
public import CoreLean.LAIVReal
public import CoreLean.LACubeBoxBg

@[expose] public section

/-! # The functions `F^Z` of corresponding boxes agree

BALABAN_CORE.tex, `lem:permuted-grid-maps`. `WGrid.boxF_grid` for the box function of a term `(j, X, z)` and of an action term
`(j, z)`, for configurations `C`, `C'` which correspond at the bonds of the box `Z`, `C` small on `Z` in some gauge. The box functions
agree at the carried real data (`boxFn_triple_rowMapN`, `boxFn_pair_rowMapN`), where the pair of `e^{ia₀𝓗(B)}` is real
(`zoneHK_mem_lie`) and lies in the space of the term (`zone_pair_mem`); both are invariant under the real gauge transformations
(`invReal_term`, `invReal_action`). The terms of the two families need to correspond at real pairs only. The geometry is given.
* `zoneE_real`, `boxF_full_triple`, `boxF_full_pair`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The configuration `e^{ia₀𝓗(B)}` of a chart of a box and its current are real at real data.** -/
lemma zoneE_real {Gg : GaugeGroup N} {hG : Gg.LieInput} {S : SeqDom} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) {B : LBond (zoneT S Q Z j hj) → Gg.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBr : ∀ cb, (B cb : Matrix (Fin N) (Fin N) ℂ) ∈ Gg.lie) :
    (∀ μ x, zoneE c (dataL hG _ B) μ x ∈ Gg.carrier) ∧
      ∀ μ x, current (aC S) hG (zoneE c (dataL hG _ B)) μ x ∈ Gg.lie := by
  have h : ∀ μ x, zoneE c (dataL hG _ B) μ x ∈ Gg.carrier := fun μ x => by
    rw [zoneE_eq c hB]
    change expU ((Complex.I * aC S) • liftForm hG (zoneHK c B) μ x) * 1 ∈ Gg.carrier
    rw [mul_one, mul_smul]
    exact expU_mem_of_lie (Gg.smul_mem_lie (zoneHK_mem_lie c hB hBr μ x) (a0 S))
  exact ⟨h, fun μ x => current_mem_lie hG (a0 S) h μ x⟩

/-- **The functions `F^Z` of a term `(j, X, z)` and of its image agree** (see the module documentation). -/
theorem boxF_full_triple {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats) (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cr rr : ℝ, 0 < a ∧ 0 < cr ∧ 0 < rr ∧
    ∀ (G : WGrid) {j : ℕ}
    (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (Z') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (n' : ℕ)
    (hvdN : G.τ.isId = false → ∀ μ, ((G.T.L ^ (Q.P.m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ) (hmn' : j ≤ Q.P.m₁ + n' + 1)
    (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj
        Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hΩDX : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q Z j hj) =
      G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (hΩW : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.T.ef ⁻¹' Z)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q Z j hj → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ i ≤ j, 2 * (Blocks.half G.T.L i : ℤ) + (radW (SequenceAverages.hS G.T) i : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ i ≤ j, (radL (SequenceAverages.hS G.T) i 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ i ≤ j, (G.S.L : ℤ) ^ (i - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ i : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le))
        G.T.mT G.T.k i : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (Z') j hj' hmcS))
        G.T'.mT G.T'.k i : ℤ))
    -- the setting
    (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {nd : ℕ} (hnk : nd ≤ G.S.k) (hnk' : nd ≤ G.S'.k) (hj1 : 1 ≤ j) (hjn : j ≤ nd)
    (hZ : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (j - 1)) Z)
    (hZ' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) Z')
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    -- the terms
    {E₀ κ : ℝ} (T : RegularTerms (S := G.S) Q j α₀ α₁ E₀ κ)
    (T' : RegularTerms (S := G.S') (Q.transport G.S' G.hL hSmM hmcS) j α₀ α₁ E₀ κ)
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S') (hET : E j = T.E) (hET' : E' j = T'.E)
    {X : Set (Tor (ellT G.S.L G.S.mT))} {X' : Set (Tor (ellT G.S'.L G.S'.mT))}
    (hXl : IsLocDomain G.S j X) (hXl' : IsLocDomain G.S' j X')
    (hfar : ∀ p ∈ X, ∀ w ∉ Z, gridSide G.S (G.S.L ^ G.S.mM) nd / 2 ≤ dist p w)
    (hfar' : ∀ p ∈ X', ∀ w ∉ Z', gridSide G.S' (G.S'.L ^ G.S'.mM) nd / 2 ≤ dist p w)
    (z : Tor (ellT G.S.L G.S.mT)) (z' : Tor (ellT G.S'.L G.S'.mT)) (hz : z ∈ G.S.TL j ∩ X)
    (hz' : z' ∈ G.S'.TL j ∩ X')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (hE : ∀ p : PairOn (N := N) G.T X, p ∈ pairSpace₂ Q j X α₀ α₁ → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
      E' j X' (pairPush hXX hXX' p) z' = E j X p z)
    (hX4 : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X)
    (hnn : G.τ.σ = 1 ∨ ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
    -- the configurations
    (C : Config N (SequenceAverages.N0 G.T)) (C' : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → C' (G.τ.σ μ) (G.τ.map x) = C μ x)
    {rZ : ℝ} (hrZ1 : rZ ≤ rr) (hrZ2 : rZ ≤ cr * min α₀ α₁) (hex : ∃ v B, SmallInGauge Q Z j hj rZ C v B),
    boxF (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' rZ (boxFn E' (.triple j X' z') hj' c') C' =
      boxF Q Z j hj rZ (boxFn E (.triple j X z) hj c) C := by
  obtain ⟨a₁, c₁, r₁, ha₁, hc₁, hr₁, hIT⟩ := invReal_term Gg hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ha₂, hc₂, hZP⟩ := zone_pair_mem Gg hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨min a₁ a₂, min c₁ (2 * c₂), min r₁ (P₀.C_d * (P₀.aV1' / P₀.C_d')), lt_min ha₁ ha₂, lt_min hc₁ (by positivity),
    lt_min hr₁ (by positivity), ?_⟩
  intro G j Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM n' hvdN hmn' hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN'
    hRR hRrad hRb hRs hRs' hNbig hNbig' hSL hSame hϱ hM hβd nd hnk hnk' hj1 hjn hZ hZ' α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ
    T T' E E' hET hET' X X' hXl hXl' hfar hfar' z z' hz hz' hXX hXX' hE hX4 hnn C C' hC rZ hrZ1 hrZ2 hex
  have hm0 : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hrC : rZ ≤ Q.P.C_d * cubeEps G.S Q := by
    have e : Q.P.C_d * cubeEps G.S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
      unfold cubeEps
      rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
    rw [e]; exact hrZ1.trans (min_le_right _ _)
  -- the second setting
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hM' : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [G.hL, hSmM]; exact hM
  obtain ⟨hcol, hRMz, -⟩ := zone_setting_facts Gg hG R₀ P₀ hP₀ G.S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hcol', hRMz', -⟩ := zone_setting_facts Gg hG R₀ P₀ hP₀ G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hj1 hj' hZ'
  have hrc : rZ ≤ min r₁ (c₁ * min α₀ α₁) :=
    le_min (hrZ1.trans (min_le_left _ _)) (hrZ2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0))
  have hinv := (hIT G.S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
    (hα₁a.trans (min_le_left _ _)) T z hz).mono hrc
  have hinv' := (hIT G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hβd hnk' hj1 hjn hZ' c' hXl' hfar' hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T' z' hz').mono hrc
  rw [← hET] at hinv
  rw [← hET'] at hinv'
  refine G.boxF_grid Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad hcol hcol' hRMz hRMz' hinv hinv'
    (fun y hyr hy hyz => ?_) C C' hC hex
  have hyC : ‖y‖ < Q.P.C_d * cubeEps G.S Q := by rw [← norm_dataL]; exact hy.trans_le hrC
  obtain ⟨hr₁, hr₂⟩ := zoneE_real c hyC hyr
  exact G.boxFn_triple_rowMapN hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM n' hvdN hmn' hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' hnn E E' hXX hXX' z z' hX4 y (hy.trans_le hrC) hyz
    (hE _ (hZP G.S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) T z hz y
      (by rw [← norm_dataL]; exact hy.trans_le (hrZ2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0))) hyC)
      (fun b => hr₁ _ _) (fun b => hr₂ _ _))

/-- **The functions `F^Z` of an action term `(j, z)` and of its image agree** (see the module documentation). -/
theorem boxF_full_pair {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats) (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cr rr : ℝ, 0 < a ∧ 0 < cr ∧ 0 < rr ∧
    ∀ (G : WGrid) {j : ℕ}
    (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (Z') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (n' : ℕ)
    (hvdN : G.τ.isId = false → ∀ μ, ((G.T.L ^ (Q.P.m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ) (hmn' : j ≤ Q.P.m₁ + n' + 1)
    (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj
        Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hΩDX : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q Z j hj) =
      G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (hΩW : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.T.ef ⁻¹' Z)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q Z j hj → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ i ≤ j, 2 * (Blocks.half G.T.L i : ℤ) + (radW (SequenceAverages.hS G.T) i : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ i ≤ j, (radL (SequenceAverages.hS G.T) i 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ i ≤ j, (G.S.L : ℤ) ^ (i - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ i : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le))
        G.T.mT G.T.k i : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (Z') j hj' hmcS))
        G.T'.mT G.T'.k i : ℤ))
    -- the setting
    (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {nd : ℕ} (hnk : nd ≤ G.S.k) (hnk' : nd ≤ G.S'.k) (hj1 : 1 ≤ j) (hjn : j ≤ nd)
    (hZ : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (j - 1)) Z)
    (hZ' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) Z')
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    -- the terms
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (z : Site (SequenceAverages.N0 G.T))
    (hfar : ∀ p ∈ actSet G.S j z, ∀ w ∉ Z, gridSide G.S (G.S.L ^ G.S.mM) nd / 2 ≤ dist p w)
    (hfar' : ∀ p ∈ actSet G.S' j (G.τ.map z), ∀ w ∉ Z', gridSide G.S' (G.S'.L ^ G.S'.mM) nd / 2 ≤ dist p w)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X)
    (hcs : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hcs' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ))
    (hX3 : ∀ x ∈ DirectAction.cubeX G.T.L j z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X)
    (hnn : G.τ.σ = 1 ∨ ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
    -- the configurations
    (C : Config N (SequenceAverages.N0 G.T)) (C' : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → C' (G.τ.σ μ) (G.τ.map x) = C μ x)
    {rZ : ℝ} (hrZ1 : rZ ≤ rr) (hrZ2 : rZ ≤ cr * min α₀ α₁) (hex : ∃ v B, SmallInGauge Q Z j hj rZ C v B),
    boxF (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' rZ (boxFn E' (.pair j (G.τ.map z)) hj' c') C' =
      boxF Q Z j hj rZ (boxFn E (.pair j z) hj c) C := by
  obtain ⟨r₃, hr₃, hAI⟩ := invReal_action Gg hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨1, 1, min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d')), one_pos, one_pos, lt_min hr₃ (by positivity), ?_⟩
  intro G j Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM n' hvdN hmn' hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN'
    hRR hRrad hRb hRs hRs' hNbig hNbig' hSL hSame hϱ hM hβd nd hnk hnk' hj1 hjn hZ hZ' α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E'
    z hfar hfar' hdeep hcs hcs' hX3 hnn C C' hC rZ hrZ1 hrZ2 hex
  have hm0 : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hrC : rZ ≤ Q.P.C_d * cubeEps G.S Q := by
    have e : Q.P.C_d * cubeEps G.S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
      unfold cubeEps
      rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
    rw [e]; exact hrZ1.trans (min_le_right _ _)
  -- the second setting
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hM' : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [G.hL, hSmM]; exact hM
  obtain ⟨hcol, hRMz, -⟩ := zone_setting_facts Gg hG R₀ P₀ hP₀ G.S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hcol', hRMz', -⟩ := zone_setting_facts Gg hG R₀ P₀ hP₀ G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hj1 hj' hZ'
  have hrc : rZ ≤ min r₃ (Q.P.C_d * cubeEps G.S Q) := le_min (hrZ1.trans (min_le_left _ _)) hrC
  have hinv := (hAI G.S Q hSL hSame hϱ hM hj1 hj hZ c (hBase G.S.L j z) (corner_of_far G.S z hfar)).mono hrc
  have hinv' := (hAI G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hj1 hj' hZ' c' (hBase G.S'.L j (G.τ.map z))
    (corner_of_far G.S' _ hfar')).mono hrc
  exact G.boxF_grid Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad hcol hcol' hRMz hRMz' hinv hinv'
    (fun y hyr hy hyz => G.boxFn_pair_rowMapN hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM n' hvdN hmn' hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' hnn E E' z hdeep hcs hcs' hX3 y
      (hy.trans_le hrC) hyz) C C' hC hex

end WGrid
end GridMaps
end CoreLean

end
