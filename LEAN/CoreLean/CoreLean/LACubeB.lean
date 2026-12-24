module

public import CoreLean.CubeObjects
public import CoreLean.LACubeMoved
public import CoreLean.LACubeU

@[expose] public section

/-! # The form `X(q)` and the deviation `B''(q)` of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: for corresponding pairs `q`, `q'` on corresponding
cubes `□₀`, `□₀'`, the form `X(q) = (ia₀)⁻¹ log 𝐔^u` on the bonds of `□₀` (`CubeChart.X`) is carried bond by bond
(`X_map`): the gauge transforms by the gauges of contours agree (`gauge_cubeU_map`). So the moved configurations
`e^{ia₀X}` on the supports correspond (`supportMove_X_map`), the trivial configurations do, and the deviations
`B''(q) = devRow(1, e^{ia₀X(q)})` are carried by `devRow_push'` (`B_map`).
* `PairSetting.transport`, `X_map`, `scv_restrict_one`, `cubeOne_map`, `B_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) [G.DirFixed] {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N]

/-- **The pair setting of a second sequence with the same constants**: the constants of a pair setting depend on `L`,
`m_M`, and `G` only (`def:pair-space`, the constants of the theorems used), so a sequence `S'` with the same `L` and
`m_M` and `M_c ≤ L^{m_𝕋'}` carries the same pair setting. Its block size `M_c`, the constants `P` (recast), and the data
of the conditions are those of `Q`, as terms. -/
def _root_.CoreLean.RetainedSmallField.PairSetting.transport {S : SeqDom} (Q : PairSetting hG S) (S' : SeqDom)
    (hL : S'.L = S.L) (hmM : S'.mM = S.mM) (hmc : Q.mc ≤ S'.mT) : PairSetting hG S' where
  βd := Q.βd
  βd_pos := Q.βd_pos
  βd_lt_one := Q.βd_lt_one
  Br := Q.Br
  one_le_Br := Q.one_le_Br
  P := Q.P.recast hL
  mc := Q.mc
  mc_le := hmc
  m₁_le := Q.m₁_le
  layer := Q.layer
  layer_M₁ := by
    show Q.layer.M₁ = (S'.L : ℝ) ^ Q.P.m₁
    rw [hL]; exact Q.layer_M₁
  layer_R₂ := Q.layer_R₂
  layer_R₁ := Q.layer_R₁
  isMc := hL ▸ Q.isMc
  layer_δ₂ := Q.layer_δ₂
  block := Q.block
  κ₁ := Q.κ₁
  one_le_κ₁ := Q.one_le_κ₁
  block_L := by rw [hL]; exact Q.block_L
  block_Mc := by rw [hL]; exact Q.block_Mc
  block_R₁ := Q.block_R₁
  block_Mw := Q.block_Mw
  block_RW := Q.block_RW
  isBlock := by rw [hL, hmM]; exact Q.isBlock

/-- **The forms `X` of corresponding pairs agree at corresponding bonds of the cubes** (see the module
documentation); every fine site of `□₀` is a point of the box of the side `K - 1` from the corner. -/
theorem X_map {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hn : n + 1 ≤ G.S.k) (hn' : n + 1 ≤ G.S'.k)
    (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))
    (hcX : cubeCorner G.S n k ∈ G.X) (hcorner : G.τ.map (cubeCorner G.S n k) = cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hbox : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
    (hcube : ∀ x ∈ fineSet G.S (cube0 G.S n k), ∃ m : Fin 4 → ℕ, (∀ ν, m ν + 1 ≤ K) ∧
      x = CoreLean.pt (cubeCorner G.S n k) m)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 G.T))
    (hb : (μ, x) ∈ supportBondSet (cubeT G.S Q n hn k) (SeqDom.ef (cubeT G.S Q n hn k) ⁻¹' cube0 G.S n k))
    (hb' : (μ, G.τ.map x) ∈
      supportBondSet (cubeT G.S' Q' n hn' k') (SeqDom.ef (cubeT G.S' Q' n hn' k') ⁻¹' cube0 G.S' n k')) :
    CubeChart.X Q' n hn' k' q' ⟨(μ, G.τ.map x), hb'⟩ = CubeChart.X Q n hn k q ⟨(μ, x), hb⟩ := by
  obtain ⟨m, hm, rfl⟩ := hcube x hb.1
  have hg := G.gauge_cubeU_map q q' hcX hcorner hLL hbox hK hK' h6 hU m μ (fun ν => (Nat.le_succ _).trans (hm ν))
    (hm μ)
  unfold CubeChart.X
  show (Complex.I * aC G.S')⁻¹ • LogM (((pairConfig G.S' q').gauge (cubeU G.S' n k' q') μ
      (G.τ.map (CoreLean.pt (cubeCorner G.S n k) m)) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) =
    (Complex.I * aC G.S)⁻¹ • LogM (((pairConfig G.S q).gauge (cubeU G.S n k q) μ
      (CoreLean.pt (cubeCorner G.S n k) m) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  rw [hg, show aC G.S' = aC G.S from G.aC_eq]

omit [NeZero N] in
/-- **The continuation of the trivial configuration on a support is the trivial configuration.** -/
lemma scv_restrict_one (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) :
    supportedConfigValue T W (restrictSupport T W (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ))) =
      fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  funext μ x
  unfold supportedConfigValue
  split_ifs <;> rfl

/-- **The trivial configurations of corresponding cubes correspond** at the bonds of the supports. -/
lemma cubeOne_map {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hn : n + 1 ≤ G.S.k) (hn' : n + 1 ≤ G.S'.k)
    (μ' μ : Fin 4) (x : Site (SequenceAverages.N0 G.T)) :
    supportedConfigValue G.T' (G.T'.ef ⁻¹' cube0 G.S' n k') (cubeOne G.S' Q' n hn' k') μ' (G.τ.map x) =
      supportedConfigValue G.T (G.T.ef ⁻¹' cube0 G.S n k) (cubeOne G.S Q n hn k) μ x := by
  unfold cubeOne supportedConfigValue restrictSupport
  split_ifs <;> rfl

/-- **The deviations of corresponding pairs correspond**: `B''(q') = B''(q)` carried by `τ` (see the module
documentation), the second pair setting being that of the same constants (`PairSetting.transport`). -/
theorem B_map {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Q : PairSetting hG G.S) (hn : n + 1 ≤ G.S.k) (hn' : n + 1 ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))
    (hW : G.T.ef ⁻¹' cube0 G.S n k ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' cube0 G.S n k) = G.T'.ef ⁻¹' cube0 G.S' n k')
    (hΩ : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i ⊆ G.X)
    (hmM : n + 1 ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ n + 1, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn
        Q.mc_le)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le)) j 0 + 1) <
        SequenceAverages.N0 G.T')
    (hcX : cubeCorner G.S n k ∈ G.X) (hcorner : G.τ.map (cubeCorner G.S n k) = cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hbox : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
    (hcube : ∀ x ∈ fineSet G.S (cube0 G.S n k), ∃ m : Fin 4 → ℕ, (∀ ν, m ν + 1 ≤ K) ∧
      x = CoreLean.pt (cubeCorner G.S n k) m) :
    CubeChart.B (Q.transport G.S' G.hL hSmM hmcS) n hn' k' q' =
      G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') hW hΩ hΩX hmM
        hsm hsm' (CubeChart.B Q n hn k q) := by
  -- the moved configurations correspond at the bonds of the supports
  have hV : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cube0 G.S n k) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' cube0 G.S' n k')
          (supportMove (cubeOne G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
            (CubeChart.X (Q.transport G.S' G.hL hSmM hmcS) n hn' k' q')) μ (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' cube0 G.S n k)
          (supportMove (cubeOne G.S Q n hn k) (CubeChart.X Q n hn k q)) μ x := by
    intro μ x hx
    have hx' : G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' cube0 G.S' n k') μ := hWW ▸ G.bondsOf_map₁ hW hx
    have hX := G.X_map Q (Q.transport G.S' G.hL hSmM hmcS) hn hn' q q' hcX hcorner hLL hbox hK hK' h6 hU hcube μ x
      hx hx'
    unfold supportedConfigValue
    rw [dif_pos (show (μ, G.τ.map x) ∈ supportBondSet G.T' (G.T'.ef ⁻¹' cube0 G.S' n k') from hx'),
      dif_pos (show (μ, x) ∈ supportBondSet G.T (G.T.ef ⁻¹' cube0 G.S n k) from hx)]
    show expU ((Complex.I * aC G.S') • CubeChart.X (Q.transport G.S' G.hL hSmM hmcS) n hn' k' q'
        ⟨(μ, G.τ.map x), hx'⟩) * 1 = expU ((Complex.I * aC G.S) • CubeChart.X Q n hn k q ⟨(μ, x), hx⟩) * 1
    rw [hX, show aC G.S' = aC G.S from G.aC_eq]
  have hO : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cube0 G.S n k) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' cube0 G.S' n k')
          (cubeOne G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k') (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' cube0 G.S n k) (cubeOne G.S Q n hn k) μ x := fun μ x _ =>
    G.cubeOne_map Q _ hn hn' (G.τ.σ μ) μ x
  unfold CubeChart.B
  exact (supportDeviation_eq (Q := cubeDQ G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
      (P := (Q.transport G.S' G.hL hSmM hmcS).P) (hm := (Q.transport G.S' G.hL hSmM hmcS).m₁_le)
      (Y := cube0 G.S' n k') _ _).trans
    ((G.devRow_push' hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') hW hΩ hΩX hmM hsm hsm' hrad _ _ hWW _ _
      hO (fun μ x hx => by rw [G.σ_fix]; exact hV μ x hx)).trans (congrArg (G.rowMap hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') hW hΩ hΩX hmM hsm hsm')
        (supportDeviation_eq (Q := cubeDQ G.S Q n hn k) (P := Q.P) (hm := Q.m₁_le) (Y := cube0 G.S n k) _ _).symm))

end WGrid
end GridMaps
end CoreLean

end
