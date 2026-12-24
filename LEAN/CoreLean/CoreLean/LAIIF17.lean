module

public import CoreLean.LABox3
public import CoreLean.LAIIF12

@[expose] public section

/-! # The representatives of the cubes at transported critical data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, and `lem:layer-pair`(iv): the restriction of the
critical pair `q^Y` to a cube `□₀` of the step, with the real part `U₀` and the form `𝓗`, is a representative of
`𝔘^c_{n+1}(□₀; …)` (`CubePairRep`). For configurations `𝐔_t`, `U_{0,t}` and a form `F_t` of the second setting which agree
with `𝐔^Y`, `U₀`, `F` at the corresponding bonds (`𝐔_t` on the boxes of the radius `4` about the fine sites of `□₀`, which
the current reads), the restricted objects of the second setting are the transports of those of the first
(`currentPair_push`, `restrictRep_push`), so `cubePairRep_push` carries the representative (`cubeRep_transported`); the
condition (iv) in the second setting is its hypothesis (`lem:derived-grid-maps`).
* `restrictRep_push`, `cubeRep_transported`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators RetainedVariational RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

namespace WGrid

variable {G : WGrid}

omit [NeZero N] in
/-- **The restricted real part and form of the second setting are the transports**, when they agree at the
corresponding bonds of `X`. -/
theorem restrictRep_push {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T))
    (U₀t : Config N (SequenceAverages.N0 G.T')) (Ft : Form1 N (SequenceAverages.N0 G.T'))
    (hU : ∀ μ x, x ∈ bondsOf (fineSet G.T X) μ → U₀t (G.τ.σ μ) (G.τ.map x) = U₀ μ x)
    (hF : ∀ μ x, x ∈ bondsOf (fineSet G.T X) μ → Ft (G.τ.σ μ) (G.τ.map x) = F μ x) :
    ((restrictSupport G.T' (fineSet G.T' X') U₀t, restrictForm G.T' X' Ft) : PairOn (N := N) G.T' X') =
      pairPush hXX hXX' ((restrictSupport G.T (fineSet G.T X) U₀, restrictForm G.T X F) : PairOn (N := N) G.T X) := by
  have hpre : ∀ (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T')), y ∈ bondsOf (fineSet G.T' X') (G.τ.σ μ) →
      ∃ x, x ∈ bondsOf (fineSet G.T X) μ ∧ G.τ.map x = y := fun μ y hy => by
    rw [← hXX'] at hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, (supportBond_map_iff hXX (hXX hx) μ).1 hy, rfl⟩
  refine Prod.ext ?_ ?_
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hv := G.scv_pushTo hXX hXX' (restrictSupport G.T (fineSet G.T X) U₀) μ x hxb
    have hb' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (fineSet G.T' X') := hy
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold supportedConfigValue at hv
    rw [dif_pos hb', dif_pos hb] at hv
    show restrictSupport G.T' (fineSet G.T' X') U₀t ⟨(G.τ.σ μ, G.τ.map x), hy⟩ =
      G.pushTo hXX hXX' (restrictSupport G.T (fineSet G.T X) U₀) ⟨(G.τ.σ μ, G.τ.map x), hb'⟩
    rw [hv]
    exact hU μ x hxb
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hxX := hXX hxb.1
    show Ft (G.τ.σ μ) (G.τ.map x) =
      G.τ.transportF1 (fineSet G.T X) (formValue G.T X (restrictForm G.T X F)) (G.τ.σ μ) (G.τ.map x)
    rw [transportF1_apply_map hxX hxb.1]
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold formValue
    rw [dif_pos hb]
    exact hF μ x hxb

/-- **The representative of a cube at the transported critical data** (see the module documentation). -/
theorem cubeRep_transported {GG : GaugeGroup N} {hG : GG.LieInput} {Q : PairSetting hG G.S}
    {Q' : PairSetting hG G.S'} (hβ : Q'.βd = Q.βd) {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))}
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    {j : ℕ} (hjk : j ≤ G.S.k) (hjk' : j ≤ G.S'.k) (hNj : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T') {α₀ α₁ : ℝ}
    (UY U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T))
    (UYt U₀t : Config N (SequenceAverages.N0 G.T')) (Ft : Form1 N (SequenceAverages.N0 G.T'))
    (hUY : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
      ofs x w ∈ G.X ∧ ∀ μ, UYt (G.τ.σ μ) (G.τ.map (ofs x w)) = UY μ (ofs x w))
    (hU₀ : ∀ μ x, x ∈ bondsOf (fineSet G.T X) μ → U₀t (G.τ.σ μ) (G.τ.map x) = U₀ μ x)
    (hF : ∀ μ x, x ∈ bondsOf (fineSet G.T X) μ → Ft (G.τ.σ μ) (G.τ.map x) = F μ x)
    (hrep : CubePairRep Q j hjk X α₀ α₁ (restrictPair G.T X UY (current (aC G.T) hG UY))
      (restrictSupport G.T (fineSet G.T X) U₀) (restrictForm G.T X F))
    (hdd : DerivedHypotheses G.S' hG Q'.P Q'.mc j hjk' Q'.mc_le Q'.m₁_le X'
      (supportedConfigValue G.S' (fineSet G.S' X') (restrictSupport G.T' (fineSet G.T' X') U₀t))
      (pairConfig G.S' (restrictPair G.T' X' UYt (current (aC G.T') hG UYt))))
    (hdp : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) 2 X')) μ ν x →
      hs ((plaq (derivedMinimiser G.S' hG Q'.P Q'.mc j hjk' Q'.mc_le Q'.m₁_le X'
        (supportedConfigValue G.S' (fineSet G.S' X') (restrictSupport G.T' (fineSet G.T' X') U₀t))
        (pairConfig G.S' (restrictPair G.T' X' UYt (current (aC G.T') hG UYt)))) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α₀ * (SequenceAverages.a0 G.S' / sp G.S'.L G.S'.k j) ^ 2)
    (hdc : ∀ μ x, x ∈ bondsOf (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) 2 X')) μ →
      sp G.S'.L G.S'.k j ^ 3 * ‖current (PairConcrete.aC G.S') hG (derivedMinimiser G.S' hG Q'.P Q'.mc j hjk'
        Q'.mc_le Q'.m₁_le X' (supportedConfigValue G.S' (fineSet G.S' X') (restrictSupport G.T' (fineSet G.T' X') U₀t))
        (pairConfig G.S' (restrictPair G.T' X' UYt (current (aC G.T') hG UYt)))) μ x‖ ≤ α₀) :
    CubePairRep Q' j hjk' X' α₀ α₁ (restrictPair G.T' X' UYt (current (aC G.T') hG UYt))
      (restrictSupport G.T' (fineSet G.T' X') U₀t) (restrictForm G.T' X' Ft) := by
  have e1 := currentPair_push hG hXX hXX' UY UYt hUY
  have e2 := restrictRep_push hXX hXX' U₀ F U₀t Ft hU₀ hF
  have e2a : restrictSupport G.T' (fineSet G.T' X') U₀t =
      (pairPush hXX hXX' ((restrictSupport G.T (fineSet G.T X) U₀, restrictForm G.T X F) :
        PairOn (N := N) G.T X)).1 := congrArg Prod.fst e2
  have e2b : restrictForm G.T' X' Ft =
      (pairPush hXX hXX' ((restrictSupport G.T (fineSet G.T X) U₀, restrictForm G.T X F) :
        PairOn (N := N) G.T X)).2 := congrArg Prod.snd e2
  rw [e1, e2a] at hdd hdp hdc
  rw [e1, e2a, e2b]
  exact cubePairRep_push hβ hC hC' hXc hXc' hXX hXX' hjk hjk' hNj hNj' _
    ((restrictSupport G.T (fineSet G.T X) U₀, restrictForm G.T X F) : PairOn (N := N) G.T X) hrep hdd hdp hdc

end WGrid

end GridMaps
end CoreLean
