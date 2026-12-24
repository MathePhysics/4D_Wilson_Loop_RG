module

public import CoreLean.GridU4

@[expose] public section

/-! # The map `C` of the unit form under grid maps

At a site `z` of `T^{(n)}` whose fine sites within the radius `R + h` (at the level `n`) lie in `X`, where the
configurations agree on the fine box of the radius `radL_n R` around `upN z` and its image, the averaged
configurations `V^{(n)}` agree on the box of the radius `R` around `z` and `τₙz` (`Mpow_agree₂`, `Vq_agree`), the bonds
of `𝖻^*(𝒪)` in the box correspond (`bStarO_corr`), and the bond `(μ, z)` is central for `𝖼(𝒪)` exactly when
`(μ, τₙz)` is (`central_corr`); so `C` at `(μ, τₙz)` of the second setting is `C` at `(μ, z)` of the first on forms
agreeing on the box (`CmapV_tr`, from `CmapV_corr`).
* `Mpow_agree₂`, `WGrid.Vq_agree`, `WGrid.CmapV_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages Blocks RetainedUnit

variable {N : ℕ}

/-- `Mpow_agree` for two values of `h` known to be equal. -/
lemma Mpow_agree₂ (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh' m' k' 0)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k') (y : Site (nn hh m k l))
    (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hA : AgreeOn U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R)) :
    AgreeOn (Mpow hh m k inN log U l) (Mpow hh' m' k' inN log U' l) y y' R := by
  subst hh'
  exact Mpow_agree hh inN log U U' l hl hl' y y' R hA

/-- `Mpow_agreeP` for two values of `h` known to be equal. -/
lemma Mpow_agreeP₂ {σ : Equiv.Perm (Fin 4)} (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ}
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh' m' k' 0)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k')
    (y : Site (nn hh m k l)) (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hA : AgreeP σ U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R)) :
    AgreeP σ (Mpow hh m k inN log U l) (Mpow hh' m' k' inN log U' l) y y' R := by
  subst hh'
  exact Mpow_agreeP hh inN log U U' l hl hl' y y' R hA

namespace WGrid

variable (G : WGrid)

/-- **The averaged configurations `V^{(n)}` agree on the box of the radius `R` around `z` and `τₙz`**, when the
configurations agree on the fine box of the radius `radL_n R` around `upN z` and its image. -/
lemma Vq_agree {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) (R : ℕ)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n R)) :
    AgreeP G.τ.σ (Vq (hS G.T) G.T.mT G.T.k U G.n) (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) z (G.τn z) R := by
  refine Mpow_agreeP₂ (hS G.T) (hS G.T') G.hS_eq _ _ U U' G.n G.n_le_kT G.n_le_kT' z (G.τn z) R ?_
  rw [G.upN_τn hz]
  exact hA

variable [NeZero N]

/-- **`C` of the unit form at `(μ, τₙz)` is `C` at `(μ, z)`** on forms agreeing on the box of the radius `R`, at a
site whose fine sites within `R + h` lie in `X`, small compared with the tori, with the configurations agreeing on
the fine box of the radius `radL_n R`. -/
theorem CmapV_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (z : Site (nn (hS G.T) G.T.mT G.T.k G.n)) (R : ℕ) (hR : 8 * hS G.T + 2 ≤ R)
    (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n R))
    (hnn : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ))
    (hnn' : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ))
    (B : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) (B' : Form1 N (nn (hS G.T') G.T'.mT G.T'.k G.n))
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) = B ν (ofs z v)) (μ : Fin 4) :
    CmapV G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) B' (G.τ.σ μ) (G.τn z) =
      CmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) B μ z := by
  have hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
    rwa [ofs_zero] at this
  have hhh : hS G.T' = hS G.T := G.hS_eq
  -- the bonds of `𝖻^*(𝒪)` in the box
  have hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((G.τ.σ ν, ofs (G.τn z) (v ∘ G.τ.σ.symm)) ∈ bStarO G.S' G.n ↔ (ν, ofs z v) ∈ bStarO G.S G.n) := fun v hv ν => by
    have hvR : ∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ) := fun i => by have := hv i; push_cast; omega
    set w₀ : Fin 4 → ℤ := -(Pi.single ν ((hS G.T : ℕ) : ℤ)) with hw₀
    have hvw : ∀ i, |(v + w₀) i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ) := fun i => by
      have h1 := hv i
      have h2 : |w₀ i| ≤ ((hS G.T : ℕ) : ℤ) := abs_central_off ν (hS G.T) i
      rw [Pi.add_apply]
      push_cast
      exact (abs_add_le _ _).trans (by omega)
    have hve : ∀ i, |(v + (Pi.single ν (1 : ℤ) : Fin 4 → ℤ)) i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ) := fun i => by
      have h1 := hv i
      have h2 : |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := abs_single_le_one ν i (c := 1) (by simp)
      rw [Pi.add_apply]
      push_cast
      exact (abs_add_le _ _).trans (by omega)
    have hv1 : ∀ i, |(v + (Pi.single ν (((hS G.T : ℕ) : ℤ) + 1) : Fin 4 → ℤ)) i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ) := fun i => by
      have h1 := hv i
      have h2 := abs_end_off ν (hS G.T) i
      rw [Pi.add_apply]
      push_cast
      exact (abs_add_le _ _).trans (by omega)
    have hw := hX v hvR
    have hu : upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z v) w₀) ∈ G.X := by
      rw [ofs_ofs]
      exact hX _ hvw
    have hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z v) (Pi.single ν 1)) ∈ G.X := by
      rw [ofs_ofs]
      exact hX _ hve
    have hue : upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z v) (Pi.single ν (((hS G.T : ℕ) : ℤ) + 1))) ∈ G.X := by
      rw [ofs_ofs]
      exact hX _ hv1
    have hτ := G.τn_ofs v hz hw (hsm v hvR).1 (hsm v hvR).2
    have h := G.bStarO_corr ν hw hwe hu hue
    exact (congrArg (fun w => (G.τ.σ ν, w) ∈ bStarO G.S' G.n) hτ).symm.to_iff.trans h
  -- the central bond
  have hcO := G.central_corr μ hz (hX _ (fun i => by
    have := abs_central_off μ (hS G.T) i
    push_cast
    omega)) (hX _ (fun i => by
    have := abs_end_off μ (hS G.T) i
    push_cast
    omega))
  exact CmapV_corr G.S G.S' G.n G.hn G.hn' hhh _ _ B B' μ z (G.τn z) R hR hnn hnn'
    (G.Vq_agree hz R hA) hB hstar hcO

end WGrid

end GridMaps
end CoreLean
