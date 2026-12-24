module

public import CoreLean.GridU5
public import CoreLean.GridU7

@[expose] public section

/-! # The operator `𝒢` of the gauge fixing under grid maps

For two lattices whose numbers `h` are equal only as numbers, `g2opG_corr₂` is `g2opG_corr` after the substitution.
Near `X` the sites of `T^{(n+1)}` correspond under `τ` (`range_up_corr`), their points lie in `Ω_{n+1} ∩ T_{n+1}` in
both settings (`hO`, `hO'`), and they lie in `Ω_{n+2}` in one setting exactly when in the other, which is the
hypothesis `hO2` (both are empty in `def:step-setting`); so `Γ_{n+1}` corresponds near `X` (`gamma_corr`), and `𝒢` at
`(μ, τₙz)` is `𝒢` at `(μ, z)` (`g2op_tr`).
* `g2opG_corr₂`, `WGrid.gamma_corr`, `WGrid.g2op_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit BlockPaths MultiscaleAverages SequenceAverages

variable {N : ℕ} [NeZero N]

/-- `g2opG_corr` for two values of `h` known to be equal. -/
theorem g2opG_corr₂ {σ : Equiv.Perm (Fin 4)} (h h' : ℕ) (e : h' = h) {m k m' k' n : ℕ} [NeZero (nn h m k n)] [NeZero (nn h' m' k' n)]
    (hk : n < k) (hk' : n < k') (P : Site (nn h m k (n + 1)) → Prop) (P' : Site (nn h' m' k' (n + 1)) → Prop)
    (V : Config N (nn h m k n)) (V' : Config N (nn h' m' k' n)) (B : Form1 N (nn h m k n))
    (B' : Form1 N (nn h' m' k' n)) (μ : Fin 4) (z : Site (nn h m k n)) (z' : Site (nn h' m' k' n)) (R : ℕ)
    (hR : 8 * h + 2 ≤ R) (hRn : 2 * (R : ℤ) < (nn h m k n : ℤ)) (hRn' : 2 * (R : ℤ) < (nn h' m' k' n : ℤ))
    (hV : AgreeP σ V V' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hcorr : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) →
      ((∃ y, up h m k n y = ofs z w ∧ P y) ↔ (∃ y', up h' m' k' n y' = ofs z' (w ∘ σ.symm) ∧ P' y')))
    (hg : σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → (∃ y, up h m k n y = ofs z w ∧ P y) →
      GoodAt V (ofs z w) h) :
    g2opG h' m' k' n P' V' B' (σ μ) z' = g2opG h m k n P V B μ z := by
  subst e
  exact g2opG_corr h' hk hk' P P' V V' B B' μ z z' R hR hRn hRn' hV hB hcorr hg

namespace WGrid

variable (G : WGrid)

/-- **`Γ_{n+1}` corresponds near `X`**: the sites of `T^{(n+1)}` whose first ends are `z + w` and `τₙz + w`, for a
site `z + w` with its fine site in `X`, both lie in `Γ_{n+1}` or neither, when `Ω_{n+2}` corresponds at that fine
site. -/
lemma gamma_corr {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (w : Fin 4 → ℤ)
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) (hzw : upN (hS G.T) G.T.mT G.T.k G.n (ofs z w) ∈ G.X)
    (hs : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * w i| < (SequenceAverages.N0 G.T : ℤ))
    (hs' : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * w i| < (SequenceAverages.N0 G.T' : ℤ))
    (hO2 : G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w)) ∈ G.S.Ω (G.n + 2) ↔
      G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w))) ∈ G.S'.Ω (G.n + 2)) :
    (∃ y, up (hS G.S) G.S.mT G.S.k G.n y = ofs z w ∧ RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1)) ↔
      (∃ y', up (hS G.S') G.S'.mT G.S'.k G.n y' = ofs (G.τn z) (w ∘ G.τ.σ.symm) ∧
        RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1)) := by
  have hk1 : G.n < G.S.k := G.hjk
  have hk1' : G.n < G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  have hτ := G.τn_ofs w hz hzw hs hs'
  -- the point of a coarse site with a first end
  have hpt : ∀ y, up (hS G.S) G.S.mT G.S.k G.n y = ofs z w →
      RetainedGauge.levelPoint G.S (G.n + 1) y = G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w)) := fun y e => by
    rw [← RetainedGauge.levelPoint_up G.S hk1 y, levelPoint_eq_ef G.S (by omega)]
    exact congrArg (fun u => G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n u)) e
  have hpt' : ∀ y', up (hS G.S') G.S'.mT G.S'.k G.n y' = ofs (G.τn z) (w ∘ G.τ.σ.symm) →
      RetainedGauge.levelPoint G.S' (G.n + 1) y' =
        G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w))) := fun y' e => by
    rw [← RetainedGauge.levelPoint_up G.S' hk1' y', levelPoint_eq_ef G.S' (by omega)]
    have e2 := congrArg (fun u => G.S'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n u)) (e.trans hτ.symm)
    exact e2.trans (congrArg G.S'.ef (G.upN_τn hzw))
  have hΓ : ∀ y y', up (hS G.S) G.S.mT G.S.k G.n y = ofs z w → up (hS G.S') G.S'.mT G.S'.k G.n y' = ofs (G.τn z) (w ∘ G.τ.σ.symm) →
      (RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1) ↔
        RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1)) := fun y y' e e' => by
    have hL := RetainedGauge.levelPoint_mem_lattice G.S (j := G.n + 1) hk1 y
    have hL' := RetainedGauge.levelPoint_mem_lattice G.S' (j := G.n + 1) hk1' y'
    have hOc : G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w))) ∈ G.S'.Ω (G.n + 1) ↔
        G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w)) ∈ G.S.Ω (G.n + 1) := G.hOcorr _ hzw
    show RetainedGauge.levelPoint G.S (G.n + 1) y ∈ (G.S.Ω (G.n + 1) ∩ G.S.TL (G.n + 1)) \ G.S.Ω (G.n + 1 + 1) ↔
      RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ (G.S'.Ω (G.n + 1) ∩ G.S'.TL (G.n + 1)) \ G.S'.Ω (G.n + 1 + 1)
    rw [Set.mem_diff, Set.mem_diff, hpt y e, hpt' y' e']
    rw [hpt y e] at hL
    rw [hpt' y' e'] at hL'
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨hOc.2 h1, hL'⟩, fun h3 => h2 (hO2.2 h3)⟩,
      fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨hOc.1 h1, hL⟩, fun h3 => h2 (hO2.1 h3)⟩⟩
  have hR := G.range_up_corr hzw
  constructor
  · rintro ⟨y, e, hy⟩
    obtain ⟨y', e'⟩ := hR.1 ⟨y, e⟩
    have e'' : up (hS G.S') G.S'.mT G.S'.k G.n y' = ofs (G.τn z) (w ∘ G.τ.σ.symm) := e'.trans hτ
    exact ⟨y', e'', (hΓ y y' e e'').1 hy⟩
  · rintro ⟨y', e', hy'⟩
    obtain ⟨y, e⟩ := hR.2 ⟨y', e'.trans hτ.symm⟩
    exact ⟨y, e, (hΓ y y' e e').2 hy'⟩

/-- **`𝒢` at `(μ, τₙz)` is `𝒢` at `(μ, z)`** on forms agreeing on the box of the radius `R ≥ 8h + 2`, at a site
whose fine sites within `R` lie in `X`, with the configurations agreeing on the fine box of the radius `radL_n R`,
and `Ω_{n+2}` corresponding at those fine sites. -/
theorem g2op_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (z : Site (nn (hS G.T) G.T.mT G.T.k G.n)) (R : ℕ) (hR : 8 * hS G.T + 2 ≤ R)
    (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (hO2 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      (G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) ∈ G.S.Ω (G.n + 2) ↔
        G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v))) ∈ G.S'.Ω (G.n + 2)))
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n R))
    (hnn : 2 * (R : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ))
    (hnn' : 2 * (R : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ))
    (B : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) (B' : Form1 N (nn (hS G.T') G.T'.mT G.T'.k G.n))
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) = B ν (ofs z v))
    (hg : G.τ.σ = 1 ∨ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) ∈ G.S.Ω (G.n + 1) →
      LevGood (hS G.T) G.T.mT G.T.k U (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) (G.n + 1)) (μ : Fin 4) :
    WalkFamilies.g2op G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) B' (G.τ.σ μ) (G.τn z) =
      WalkFamilies.g2op G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) B μ z := by
  have hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp)
    rwa [ofs_zero] at this
  refine g2opG_corr₂ (hS G.T) (hS G.T') G.hS_eq G.hjk (by have := G.hjk; show G.n < G.S'.k; rw [G.hk]; exact this)
    _ _ _ _ B B' μ z (G.τn z) R hR hnn hnn' (G.Vq_agree hz R hA) hB (fun w hw => ?_)
    (hg.imp id fun hg w hw hy => by
      obtain ⟨y, ey, hy⟩ := hy
      have hk1 : G.n < G.S.k := G.hjk
      have e1 : RetainedGauge.levelPoint G.S (G.n + 1) y = G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z w)) := by
        rw [← RetainedGauge.levelPoint_up G.S hk1 y, levelPoint_eq_ef G.S (by omega)]
        exact congrArg (fun u => G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n u)) ey
      have h2 : RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Ω (G.n + 1) := hy.1.1
      rw [e1] at h2
      exact (hg w (fun i => (hw i).trans (by push_cast; omega)) h2 G.n (Nat.lt_succ_self _) _ rfl).1)
  have hwR : ∀ i, |w i| ≤ (R : ℤ) := fun i => by have := hw i; push_cast at this; omega
  exact G.gamma_corr w hz (hX w hwR) (hsm w hwR).1 (hsm w hwR).2 (hO2 w hwR)

end WGrid

end GridMaps
end CoreLean
