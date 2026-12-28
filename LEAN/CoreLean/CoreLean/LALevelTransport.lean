module

public import CoreLean.DetPolymers
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LATripleTransport
public import CoreLean.GridU5
public import CoreLean.GridU10
public import CoreLean.PermCov
public import CoreLean.LACoarseTerms2

@[expose] public section

/-! # The transport of the forms of level `n` and the gauge-fixing terms at corresponding sites

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the functions `A` on the bonds of `𝖻^*(Λ)` of the lattice of
level `n` are carried by `τ_*`: `(τ_*A)(μ, τ_n z) = A(μ, z)` for the sites `z` of level `n` whose fine sites lie in
`X̂`, and `0` at the other sites (`transportN`, `transportNL`, `transportN_τn`; `τ_n` is injective there, `τn_inj`).
With it the gauge-fixing term of a site `y` of `T^{(n+1)}` and that of the site `y'` over `τ_n(up y)` agree at `A` and
`τ_*A` (`gaugeYW_transport`), when the configurations agree on the boxes of the radius `radL_n(20h + 5)` about the
fine sites, the fine sites of the box of the radius `20h + 5` about `up y` lie in `X̂`, and the frames correspond there
(`BprimeW_corr_box₂`: `BprimeW_corr_box` for two numbers `h` equal as numbers).
* `BprimeW_corr_box₂`, `transportN`, `transportNL`, `transportNL_apply`, `transportN_τn`, `gaugeYW_transport`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N]

/-- **`BprimeW_corr_box` for two numbers `h` equal as numbers.** -/
theorem BprimeW_corr_box₂ {σ : Equiv.Perm (Fin 4)} {h h' m k j m' k' : ℕ} (hhh : h' = h) (hj : j < k) (hj' : j < k')
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (cset' : Finset (Fin 4 × CoarseL h' m' k' j)) (bset' : Finset (Fin 4 × FineL h' m' k' j)) (rM : ℝ)
    (W : Config N (nn h m k j)) (W' : Config N (nn h' m' k' j))
    (B : Form1 N (nn h m k j)) (B' : Form1 N (nn h' m' k' j)) (z : Site (nn h m k j)) (z' : Site (nn h' m' k' j))
    (r R : ℕ) (hR : r + 16 * h + 4 ≤ R)
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h' m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ ((r + 8 * h + 2 : ℕ) : ℤ)) → ∀ μ,
      (∃ c ∈ cset, cb h m k j c = (μ, ofs z u)) ↔ (∃ c' ∈ cset', cb h' m' k' j c' = (σ μ, ofs z' (u ∘ σ.symm)))) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      BprimeW cset' bset' rM W' B' (σ μ) (ofs z' (u ∘ σ.symm)) = BprimeW cset bset rM W B μ (ofs z u) := by
  subst hhh
  exact BprimeW_corr_box hj hj' cset bset cset' bset' rM W W' B B' z z' r R hR hRn hRn' hV hB hstar hcO

namespace WGrid

variable {G : WGrid}

variable (G) in
/-- **`τ_*` of a form of level `n`**: the value at `τ_n z` is the value at `z` for the sites `z` whose fine sites lie
in `X̂`, and `0` elsewhere. -/
def transportN (A : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) : Form1 N (nn (hS G.T') G.T'.mT G.T'.k G.n) :=
  fun μ z' => if h : ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = z' then A (G.τ.σ.symm μ) h.choose else 0

variable (G) in
/-- `τ_*` of the forms of level `n` as a continuous linear map. -/
def transportNL : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n) →L[ℂ] Form1 N (nn (hS G.T') G.T'.mT G.T'.k G.n) :=
  LinearMap.toContinuousLinearMap
    { toFun := G.transportN
      map_add' := fun A B => by
        funext μ z'
        simp only [transportN, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c A => by
        funext μ z'
        simp only [transportN, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

lemma transportNL_apply (A : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) : G.transportNL A = G.transportN A := rfl

/-- **`τ_*A` at the image of a site** whose fine site lies in `X̂` is `A` at the site. -/
lemma transportN_τn (A : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) (μ : Fin 4) : G.transportN A (G.τ.σ μ) (G.τn z) = A μ z := by
  have hex : ∃ z₀, upN (hS G.T) G.T.mT G.T.k G.n z₀ ∈ G.X ∧ G.τn z₀ = G.τn z := ⟨z, hz, rfl⟩
  unfold transportN
  rw [dif_pos hex, Equiv.symm_apply_apply]
  have hs := hex.choose_spec
  rw [G.τn_inj hs.1 hz hs.2]

/-- **The gauge-fixing terms at corresponding sites agree at `A` and `τ_*A`.** -/
theorem gaugeYW_transport (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (y : Site (nn (hS G.S) G.S.mT G.S.k (G.n + 1))) (y' : Site (nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)))
    (hyy : up (hS G.S') G.S'.mT G.S'.k G.n y' = G.τn (up (hS G.S) G.S.mT G.S.k G.n y))
    (hΓ : levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1) ↔ levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1))
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n (up (hS G.S) G.S.mT G.S.k G.n y))
      (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (up (hS G.S) G.S.mT G.S.k G.n y)))
      (radL (hS G.T) G.n (20 * hS G.S + 5)))
    (hzv : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((20 * hS G.S + 5 : ℕ) : ℤ)) →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs (up (hS G.S) G.S.mT G.S.k G.n y) v) ∈ G.X)
    (hsm : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((20 * hS G.S + 5 : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((20 * hS G.S + 5 : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((20 * hS G.S + 5 : ℕ) : ℤ)) → ∀ ν,
      ((G.τ.σ ν, ofs (up (hS G.S') G.S'.mT G.S'.k G.n y') (v ∘ G.τ.σ.symm)) ∈ bStarW cset' bset' ↔
        (ν, ofs (up (hS G.S) G.S.mT G.S.k G.n y) v) ∈ bStarW cset bset))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ ((4 * hS G.S + 1 + 8 * hS G.S + 2 : ℕ) : ℤ)) → ∀ μ,
      (∃ c ∈ cset, RetainedUnit.cb (hS G.S) G.S.mT G.S.k G.n c = (μ, ofs (up (hS G.S) G.S.mT G.S.k G.n y) u)) ↔
        (∃ c' ∈ cset', RetainedUnit.cb (hS G.S') G.S'.mT G.S'.k G.n c' = (G.τ.σ μ, ofs (up (hS G.S') G.S'.mT G.S'.k G.n y') (u ∘ G.τ.σ.symm))))
    (B : Form1 N (nn (hS G.S) G.S.mT G.S.k G.n))
    (hg : G.τ.σ = 1 ∨ GoodAt (Vq (hS G.T) G.T.mT G.T.k U G.n) (up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S) ∧
      GoodAt (AverageHolo.moveC (Vq (hS G.T) G.T.mT G.T.k U G.n)
        (BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) ((g : ℂ) • B))) (up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S)) :
    gaugeYW G.S' G.n cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) g y' (G.transportNL B) =
      gaugeYW G.S G.n cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) g y B := by
  set z : Site (nn (hS G.T) G.T.mT G.T.k G.n) := up (hS G.S) G.S.mT G.S.k G.n y with hz
  have hhh : hS G.S' = hS G.S := G.hS_eq
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hzv 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  have hV := G.Vq_agree hzX (20 * hS G.S + 5) hA
  rw [← hyy] at hV
  have hs : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((20 * hS G.S + 5 : ℕ) : ℤ)) → ∀ i,
      2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ) ∧
      2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ) := fun v hv i => by
    have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
    have h1 : |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤
        (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((20 * hS G.S + 5 : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hv i) hp
    constructor <;> linarith only [h1, hsm, hsm']
  have hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((20 * hS G.S + 5 : ℕ) : ℤ)) → ∀ ν,
      ((g : ℂ) • G.transportNL B) (G.τ.σ ν) (ofs (up (hS G.S') G.S'.mT G.S'.k G.n y') (v ∘ G.τ.σ.symm)) =
        ((g : ℂ) • B) ν (ofs (up (hS G.S) G.S.mT G.S.k G.n y) v) := fun v hv ν => by
    rw [hyy, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ← G.τn_ofs v hzX (hzv v hv) (fun i => (hs v hv i).1) (fun i => (hs v hv i).2)]
    congr 1
    exact transportN_τn B (hzv v hv) ν
  refine gaugeYW_corr hhh cset bset cset' bset' rM _ _ g y y' B (G.transportNL B) hΓ
    (hV.mono (R' := 4 * hS G.S + 1) (by omega)) le_rfl ?_ hg
  have hj : G.n < G.S.k := G.hjk
  have hj' : G.n < G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  exact BprimeW_corr_box₂ hhh hj hj' cset bset cset' bset' rM _ _ _ _ _ _ (4 * hS G.S + 1) (20 * hS G.S + 5)
    (by omega) hRn hRn' hV hB hstar hcO

end WGrid
end GridMaps
end CoreLean
