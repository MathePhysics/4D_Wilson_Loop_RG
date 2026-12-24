module

public import CoreLean.LAVJTransport

@[expose] public section

/-! # The gauge-fixing terms of `𝐕_g(Y)` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): for a site `y ∈ Γ_{n+1}` whose union is `Y`, the gauge-fixing
term at the site `y'` of `ySitesEquiv` (`up y' = τ_n(up y)`) at `τ_*B` is the term at `y` at `B` (`gaugeY_term_transport`):
the fine site of `up y` is deep in `X̂` (`ysite_deep`), so the configurations agree on the boxes of the radius
`radL_n(20h + 5)` and the frames correspond on the boxes of the radius `20h + 5` (`base_props`, `frame_box`), when
`(2h + 1)^n(28h + 7) ≤ 2L^{m_M+n}`, and `gaugeYW_transport` applies.
* `gaugeY_term_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

namespace WGrid

variable {N : ℕ} [NeZero N] {G : WGrid}

variable (G) in
/-- **The transports in the gauge-fixing terms with the union `Y` do not depend on the first path**: unless the permutation `σ` of the
directions is trivial, the averages `Vⁿ(U)` and those moved by `B'(gB)`, `B ∈ O`, are good at the points `up y` of the sites `y`
of these terms. -/
def GaugeGood (Y : Finset (Tor (ellT G.T.L G.T.mT))) (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n)) (rM g : ℝ) (U : Config N (SequenceAverages.N0 G.T))
    (O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))) : Prop :=
  G.τ.σ = 1 ∨ ∀ y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1)),
    RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1) → yUnion G.S G.n y = Y → ∀ B ∈ O,
      RelativeAverage.GoodAt (Vq (hS G.T) G.T.mT G.T.k U G.n) (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S) ∧
      RelativeAverage.GoodAt (AverageHolo.moveC (Vq (hS G.T) G.T.mT G.T.k U G.n)
        (BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) ((g : ℂ) • B)))
          (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S)

/-- **The gauge-fixing terms at corresponding sites with corresponding unions agree at `B` and `τ_*B`.** -/
theorem gaugeY_term_transport (hmM : G.S'.mM = G.S.mM)
    (hn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (Y : Finset (Tor (ellT G.T.L G.T.mT)))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (h1 : 1 ≤ hS G.T)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hUτ : ∀ x ∈ G.X, ∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x)
    (y) (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hg : G.τ.σ = 1 ∨
      RelativeAverage.GoodAt (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n) (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y.1) (hS G.S) ∧
      RelativeAverage.GoodAt (AverageHolo.moveC (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n)
        (BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n) ((g : ℂ) • B)))
          (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y.1) (hS G.S)) :
    gaugeYW G.S' G.n cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k Φ'.U G.n) g
        (ySitesEquiv hmM hn hn' hvd hsm hsm' hO2 Y hreg hYL y).1 (G.transportNL B) =
      gaugeYW G.S G.n cset bset rM (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n) g y.1 B := by
  have hST : hS G.T = hS G.S := rfl
  set Q : ℤ := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) with hQ
  set P : ℤ := ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) with hP
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  have hQ0 : 0 ≤ Q := Int.natCast_nonneg _
  have hT0 : 0 ≤ hT := Int.natCast_nonneg _
  have hP0 : 0 ≤ P := Int.natCast_nonneg _
  have hDP' : Q * (28 * hT + 7) ≤ 2 * P := by
    have : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * hT + 7 := by rw [hhT, hST]; push_cast; ring
    rw [← this]; exact hDP
  have h6 : 2 * (3 * P) < (SequenceAverages.N0 G.T : ℤ) := by rw [hP]; exact_mod_cast hsm
  have h6' : 2 * (3 * P) < (SequenceAverages.N0 G.T' : ℤ) := by rw [hP]; exact_mod_cast hsm'
  have hQh : Q * hT ≤ 2 * P := (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * (Q * hT) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQh, h6, hP0]
  have hsN' : 2 * (Q * hT) < (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQh, h6', hP0]
  -- the radii: boxes of the radius `D = 21h + 5`, agreement on `radL_n(20h + 5)`
  have eD : (((21 * hS G.S + 5 : ℕ) : ℕ) : ℤ) = 21 * hT + 5 := by rw [hhT, hST]; push_cast; ring
  have eR : (((20 * hS G.S + 5 : ℕ) : ℕ) : ℤ) = 20 * hT + 5 := by rw [hhT, hST]; push_cast; ring
  have hDb : Q * (hT + (((21 * hS G.S + 5 : ℕ) : ℕ) : ℤ)) ≤ 2 * P := by
    rw [eD]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hRb : Q * ((((20 * hS G.S + 5 : ℕ) : ℕ) : ℤ) + 8 * hT + 2) ≤ 2 * P := by
    rw [eR]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hQD : Q * (((21 * hS G.S + 5 : ℕ) : ℕ) : ℤ) ≤ 2 * P := by
    rw [eD]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * (Q * (((21 * hS G.S + 5 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQD, h6, hP0]
  have hsD' : 2 * (Q * (((21 * hS G.S + 5 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQD, h6', hP0]
  have hQR : Q * (((20 * hS G.S + 5 : ℕ) : ℕ) : ℤ) ≤ 2 * P := by
    rw [eR]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsR : 2 * (Q * (((20 * hS G.S + 5 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQR, h6, hP0]
  have hsR' : 2 * (Q * (((20 * hS G.S + 5 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQR, h6', hP0]
  -- the site and its image
  obtain ⟨y, hy⟩ := y
  have hy1 := Finset.mem_filter.1 hy
  have hyΓ := (Finset.mem_filter.1 hy1.1).2
  set y' := (ySitesEquiv hmM hn hn' hvd hsm hsm' hO2 Y hreg hYL ⟨y, hy⟩) with hy'def
  have hy'Γ := (Finset.mem_filter.1 (Finset.mem_filter.1 y'.2).1).2
  have hyy := ySitesEquiv_up hmM hn hn' hvd hsm hsm' hO2 Y hreg hYL ⟨y, hy⟩
  set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) := MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y
    with hz
  have hd := ysite_deep hsm Y hreg y hy1.2
  obtain ⟨hzv, hA⟩ := base_props (z₀ := z) hUτ h1 _ _ hDb hRb hsm hsm' hd 0 fun i => by
    rw [Pi.zero_apply, abs_zero]; exact hT0
  rw [GridMaps.ofs_zero] at hzv hA
  obtain ⟨hstar, hcO⟩ := frame_box cset bset cset' bset' hbset hcset hsN hsN' (z := z) (21 * hS G.S + 5)
    (20 * hS G.S + 5) hzv hsD hsD' (by omega)
  rw [← hyy] at hstar hcO
  exact gaugeYW_transport cset bset cset' bset' rM g Φ.U Φ'.U y y'.1 hyy (iff_of_true hy'Γ hyΓ) hA
    (fun v hv => hzv v fun i => (hv i).trans (by rw [eD, eR]; linarith only [hT0]))
    (by have := hsR; rw [hQ] at this; exact this) (by have := hsR'; rw [hQ] at this; exact this) hRn hRn' hstar
    (fun u hu μ => hcO u (fun i => (hu i).trans (by
      have : (((4 * hS G.S + 1 + 8 * hS G.S + 2 : ℕ) : ℕ) : ℤ) = 12 * hT + 3 := by rw [hhT, hST]; push_cast; ring
      rw [this, eR]; linarith only [hT0])) μ) B hg

end WGrid
end GridMaps
end CoreLean
