module

public import CoreLean.GridU5
public import CoreLean.GridUJ1

@[expose] public section

/-! # `hL C̃^{(2)}` at corresponding bonds

The form `hL(c ↦ C̃^{(2)}(B, B')(c))` of the current (`curW`) at a bond `(μ, z)` of the level `n` is, at the central
bond of a coarse bond `c` of `𝖼(𝒪)`, `q_c^{-1}(C̃^{(2)}(B, B')(c))`, and `0` at the other bonds (`hmapV_at_of`,
`hmapV_at_none`). For configurations and forms agreeing on the box of the radius `R ≥ 8h + 2` around `z` and `z'`, with
the bond central in both sequences or in neither, `q_c` agrees (`qc_agree`) and so does `C̃^{(2)}` (`Ct2bil_agree`,
on the box of the radius `7h + 2` around `c₋`), and the two forms agree at the bond (`hmapV_Ct2_corr`); under a grid
map this holds at `(μ, τₙz)` and `(μ, z)` (`hmapV_Ct2_tr`, with `Vq_agree` and `central_corr`).
* `hmapV_Ct2_corr`, `WGrid.hmapV_Ct2_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages Blocks

variable {N : ℕ} [NeZero N]

/-- **`hL C̃^{(2)}` at corresponding bonds of two sequences**: for configurations and forms agreeing on the box of the
radius `R ≥ 8h + 2` around the sites, the bond central for `𝖼(𝒪)` in both sequences or in neither, and
`2(7h + 2)` below the sides. -/
theorem hmapV_Ct2_corr {σ : Equiv.Perm (Fin 4)} (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hn' : n < S'.k) (hhh : hS S' = hS S)
    (V : Config N (nn (hS S) S.mT S.k n)) (V' : Config N (nn (hS S') S'.mT S'.k n))
    (a b : Form1 N (nn (hS S) S.mT S.k n)) (a' b' : Form1 N (nn (hS S') S'.mT S'.k n)) (μ : Fin 4)
    (z : Site (nn (hS S) S.mT S.k n)) (z' : Site (nn (hS S') S'.mT S'.k n)) (R : ℕ) (hR : 8 * hS S + 2 ≤ R)
    (hRn : 2 * ((7 * hS S + 2 : ℕ) : ℤ) < (nn (hS S) S.mT S.k n : ℤ))
    (hRn' : 2 * ((7 * hS S + 2 : ℕ) : ℤ) < (nn (hS S') S'.mT S'.k n : ℤ))
    (hV : AgreeP σ V V' z z' R)
    (ha : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, a' (σ ν) (ofs z' (v ∘ σ.symm)) = a ν (ofs z v))
    (hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, b' (σ ν) (ofs z' (v ∘ σ.symm)) = b ν (ofs z v))
    (hcO : (∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (μ, z)) ↔ (∃ c' ∈ cO S' n, cb (hS S') S'.mT S'.k n c' = (σ μ, z'))) :
    hmapV S' n V' (fun c => Ct2bil V' a' b' (cm (hS S') S'.mT S'.k n c) c.1 (hS S')) (σ μ) z' =
      hmapV S n V (fun c => Ct2bil V a b (cm (hS S) S.mT S.k n c) c.1 (hS S)) μ z := by
  classical
  by_cases hex : ∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (μ, z)
  · obtain ⟨c, hc, hcb⟩ := hex
    obtain ⟨c', hc', hcb'⟩ := hcO.1 ⟨c, hc, hcb⟩
    rw [hmapV_at_of S' n V' _ hn' hc' (b := (σ μ, z')) hcb', hmapV_at_of S n V _ hn hc (b := (μ, z)) hcb]
    obtain ⟨ec, e1⟩ := cm_of_cb S n hcb
    obtain ⟨ec', e2⟩ := cm_of_cb S' n hcb'
    have hhz : ((hS S' : ℕ) : ℤ) = ((hS S : ℕ) : ℤ) := by rw [hhh]
    rw [hhz] at e2
    set w₀ : Fin 4 → ℤ := -(Pi.single μ ((hS S : ℕ) : ℤ)) with hw₀
    have hw₀' : -(Pi.single (σ μ) ((hS S : ℕ) : ℤ)) = w₀ ∘ σ.symm := (neg_single_comp_symm σ μ _).symm
    rw [hw₀'] at e2
    have hw : ∀ i, |w₀ i| + ((7 * hS S + 2 : ℕ) : ℤ) ≤ (R : ℤ) := fun i => by
      have : |w₀ i| ≤ ((hS S : ℕ) : ℤ) := by
        rw [hw₀, Pi.neg_apply, abs_neg]
        by_cases hi : i = μ
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      push_cast
      omega
    have hVs := hV.shift w₀ (7 * hS S + 2) hw
    have hsh : ∀ {F : Form1 N (nn (hS S) S.mT S.k n)} {F' : Form1 N (nn (hS S') S'.mT S'.k n)},
        (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, F' (σ ν) (ofs z' (v ∘ σ.symm)) = F ν (ofs z v)) →
        ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * hS S + 2 : ℕ) : ℤ)) → ∀ ν,
          F' (σ ν) (ofs (ofs z' (w₀ ∘ σ.symm)) (v ∘ σ.symm)) = F ν (ofs (ofs z w₀) v) := fun hF v hv ν => by
      rw [ofs_ofs, ofs_ofs]
      refine hF (w₀ + v) (fun i => ?_) ν
      have h1 := hw i
      have h2 := hv i
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by omega)
    have hq : qc V' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S') = qc V (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
      rw [e1, e2, ec, ec']
      exact (congrArg (qc V' (ofs z' (w₀ ∘ σ.symm)) (σ μ)) hhh).trans (qc_agreeP hVs (hS S) le_rfl hRn hRn' μ)
    have hC : Ct2bil V' a' b' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S') =
        Ct2bil V a b (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
      rw [e1, e2, ec, ec']
      exact (congrArg (Ct2bil V' a' b' (ofs z' (w₀ ∘ σ.symm)) (σ μ)) hhh).trans
        (Ct2bil_agreeP hVs (hS S) le_rfl hRn hRn' (hsh ha) (hsh hb) μ)
    rw [hq, hC, hhh]
  · have hex' : ¬ ∃ c' ∈ cO S' n, cb (hS S') S'.mT S'.k n c' = (σ μ, z') := fun h => hex (hcO.2 h)
    push_neg at hex hex'
    rw [hmapV_at_none S' n V' _ (b := (σ μ, z')) hex', hmapV_at_none S n V _ (b := (μ, z)) hex]

namespace WGrid

variable (G : WGrid)

/-- **`hL C̃^{(2)}` at `(μ, τₙz)` is `hL C̃^{(2)}` at `(μ, z)`** for forms agreeing on the box of the radius `R` around
`z` and `τₙz`, where the hypotheses of `CmapV_tr` hold. -/
theorem hmapV_Ct2_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (z : Site (nn (hS G.T) G.T.mT G.T.k G.n)) (R : ℕ) (hR : 8 * hS G.T + 2 ≤ R)
    (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + hS G.T : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n R))
    (hnn : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ))
    (hnn' : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ))
    (a b : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) (a' b' : Form1 N (nn (hS G.T') G.T'.mT G.T'.k G.n))
    (ha : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, a' (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) = a ν (ofs z v))
    (hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, b' (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) = b ν (ofs z v)) (μ : Fin 4) :
    hmapV G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
        (fun c => Ct2bil (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) a' b' (RetainedUnit.cm (hS G.S') G.S'.mT G.S'.k G.n c) c.1
          (hS G.S')) (G.τ.σ μ) (G.τn z) =
      hmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n)
        (fun c => Ct2bil (Vq (hS G.T) G.T.mT G.T.k U G.n) a b (RetainedUnit.cm (hS G.S) G.S.mT G.S.k G.n c) c.1 (hS G.S))
        μ z := by
  have hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
    rwa [ofs_zero] at this
  have hcO := G.central_corr μ hz (hX _ (fun i => by
    have := abs_central_off μ (hS G.T) i
    push_cast
    omega)) (hX _ (fun i => by
    have := abs_end_off μ (hS G.T) i
    push_cast
    omega))
  exact hmapV_Ct2_corr G.S G.S' G.n G.hn G.hn' G.hS_eq _ _ a b a' b' μ z (G.τn z) R hR hnn hnn'
    (G.Vq_agree hz R hA) ha hb hcO

end WGrid

end GridMaps
end CoreLean
