module

public import CoreLean.GridDG16
public import CoreLean.GridDG18
public import CoreLean.LADirFixed
public import CoreLean.LACubeRows

@[expose] public section

/-! # The layer configurations of corresponding data on coarse boxes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the constraint field `𝔟(V, V₀)` of the data of a
cube (`def:constraint-field`) reads the data through the layer configurations `layerConfig V j` and the mean transports
of the blocks of the ends of a bond. For data `V`, `V'` of the minimal sequences of corresponding sets which agree at
corresponding bonds of the layers (`V'(τc) = V(c)`, the form of `movedData_push`), the layer configurations agree on the
coarse boxes about sites over a site of `X` and its image (`layerConfig_agree_data`). The proof is that of
`layerConfig_agree` (for the layer data of configurations): the bonds of the layers at corresponding coarse sites
correspond (`isLayerBond_ofs_iff`), and at a bond of the layers the value is the datum at the bond, the image of the bond
being the bond `τc` (`minLbMap`, `GridMap.map_ofs`).
* `inLat_ofs_single`, `layerConfig_agree_data`, `constraintFactor_minimal`, `constraintField_minimal`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages BlockFormDirichlet.LayerBump RetainedVariational

variable {N : ℕ}

/-- An offset by `L^j` in one direction keeps a site on the lattice of the scale `j`. -/
lemma inLat_ofs_single {n : ℕ} (L j : ℕ) (x : Site n) (hx : Blocks.InLat L j x) (μ : Fin 4) :
    Blocks.InLat L j (LatticePaths.ofs x (Pi.single μ ((L ^ j : ℕ) : ℤ))) := by
  intro ν
  obtain ⟨r, hr⟩ := hx ν
  refine ⟨r + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) ν, ?_⟩
  show x ν + (((Pi.single μ ((L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) ν : ℤ) : ZMod n) = _
  rw [hr]
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same]
    push_cast; ring
  · simp only [Pi.single_eq_of_ne h]
    push_cast; ring


namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **The layer configurations of the data `V` are good at every point**: their mean transports do not depend on the first path. -/
def DataGood (S : SeqDom) (V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∀ n ≤ S.k, ∀ y, RelativeAverage.GoodAt (layerConfig S V n) y (SequenceAverages.hS S)

/-- **The layer configurations of corresponding data agree on coarse boxes** (see the module documentation), along the permutation
of the directions. -/
theorem layerConfig_agree_data
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (V : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    {j : ℕ} (hjM : j ≤ G.T.mM + G.n + 1) (hjk : j ≤ G.T.k) (hjk' : j ≤ G.T'.k)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X)
    {y : Site (nn (SequenceAverages.hS (M)) (M).mT (M).k j)}
    {y' : Site (nn (SequenceAverages.hS (M')) (M').mT (M').k j)}
    (hy : upN (SequenceAverages.hS (M)) (M).mT (M).k j y = x₀)
    (hy' : upN (SequenceAverages.hS (M')) (M').mT (M').k j y' = G.τ.map x₀)
    {R : ℕ} (hRs : 2 * (G.S.L ^ j * (R + 1)) < SequenceAverages.N0 G.T)
    (hRs' : 2 * (G.S.L ^ j * (R + 1)) < SequenceAverages.N0 G.T')
    (hbox : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ j * ((R : ℤ) + 1)) → ofs x₀ u ∈ G.X) :
    AgreeP G.τ.σ (layerConfig (M) V j) (layerConfig (M') V' j) y y' R := by
  intro v hv μ
  have hL : (2 * SequenceAverages.hS (M) + 1) = G.S.L := by
    show 2 * ((G.S.L - 1) / 2) + 1 = G.S.L
    have := G.S.L_odd
    obtain ⟨r, hr⟩ := this
    omega
  set w : Fin 4 → ℤ := fun σ => ((G.S.L ^ j : ℕ) : ℤ) * v σ with hw_def
  have hL' : (2 * SequenceAverages.hS (M') + 1) = G.S.L := by
    rw [show SequenceAverages.hS (M') = SequenceAverages.hS (M) from G.hS_eq, hL]
  have hu : upN (SequenceAverages.hS (M)) (M).mT (M).k j (ofs y v) =
      ofs (upN (SequenceAverages.hS (M)) (M).mT (M).k j y) w := by
    rw [upN_ofs (SequenceAverages.hS (M)) (M).mT (M).k j hjk y v]
    all_goals rw [hL]
  have hu' : upN (SequenceAverages.hS (M')) (M').mT (M').k j (ofs y' (v ∘ G.τ.σ.symm)) =
      ofs (upN (SequenceAverages.hS (M')) (M').mT (M').k j y') (w ∘ G.τ.σ.symm) := by
    rw [upN_ofs (SequenceAverages.hS (M')) (M').mT (M').k j hjk' y' (v ∘ G.τ.σ.symm)]
    all_goals (rw [hL']; try rfl)
  have hpt : levelPoint (M) j (ofs y v) = (M).ef (ofs x₀ w) :=
    (levelPoint_eq_ef (M) hjk (ofs y v)).trans ((congrArg (M).ef hu).trans
      (congrArg (fun t => (M).ef (ofs t w)) hy))
  have hpt' : levelPoint (M') j (ofs y' (v ∘ G.τ.σ.symm)) = (M').ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) :=
    (levelPoint_eq_ef (M') hjk' (ofs y' (v ∘ G.τ.σ.symm))).trans ((congrArg (M').ef hu').trans
      (congrArg (fun t => (M').ef (ofs t (w ∘ G.τ.σ.symm))) hy'))
  have hLj' : ((G.S.L ^ j : ℕ) : ℤ) = (G.S.L : ℤ) ^ j := by push_cast; rfl
  have hP0 : (0 : ℤ) ≤ (G.S.L : ℤ) ^ j := by positivity
  have hsmall : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ j * ((R : ℤ) + 1)) →
      (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun u hu => ⟨fun i => by
        have h1 := hu i
        have h2 : ((2 * (G.S.L ^ j * (R + 1)) : ℕ) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast hRs
        push_cast at h2; linarith only [h1, h2],
      fun i => by
        have h1 := hu i
        have h2 : ((2 * (G.S.L ^ j * (R + 1)) : ℕ) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast hRs'
        push_cast at h2; linarith only [h1, h2]⟩
  have hw1 : ∀ i, |w i| ≤ (G.S.L : ℤ) ^ j * ((R : ℤ) + 1) := fun i => by
    rw [hw_def]
    simp only
    rw [abs_mul, hLj', abs_of_nonneg hP0]
    have h1 := hv i
    calc (G.S.L : ℤ) ^ j * |v i| ≤ (G.S.L : ℤ) ^ j * (R : ℤ) := mul_le_mul_of_nonneg_left h1 hP0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only []) hP0
  have hw2 : ∀ i, |((w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ)) i| ≤
      (G.S.L : ℤ) ^ j * ((R : ℤ) + 1) := fun i => by
    have h1 := hv i
    by_cases hi : i = μ
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same, hw_def]
      rw [hLj']
      calc |(G.S.L : ℤ) ^ j * v i + (G.S.L : ℤ) ^ j| ≤ |(G.S.L : ℤ) ^ j * v i| + |(G.S.L : ℤ) ^ j| :=
            abs_add_le _ _
        _ = (G.S.L : ℤ) ^ j * |v i| + (G.S.L : ℤ) ^ j := by rw [abs_mul, abs_of_nonneg hP0]
        _ ≤ (G.S.L : ℤ) ^ j * (R : ℤ) + (G.S.L : ℤ) ^ j := by
            have := mul_le_mul_of_nonneg_left h1 hP0; linarith only [this]
        _ = _ := by ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hw_def]
      rw [abs_mul, hLj', abs_of_nonneg hP0]
      calc (G.S.L : ℤ) ^ j * |v i| ≤ (G.S.L : ℤ) ^ j * (R : ℤ) := mul_le_mul_of_nonneg_left h1 hP0
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only []) hP0
  obtain ⟨hs1, hs1'⟩ := hsmall w hw1
  obtain ⟨hs2, hs2'⟩ := hsmall _ hw2
  have hiff := G.isLayerBond_ofs_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hx₀ hjM hjk hjk' μ hs1 hs1' hs2 hs2'
  rw [← hpt, ← hpt'] at hiff
  show (if hq : IsLayerBond (M') (j, levelPoint (M') j (ofs y' (v ∘ G.τ.σ.symm)), G.τ.σ μ) then V' ⟨_, hq⟩ else 1) =
    (if hq : IsLayerBond (M) (j, levelPoint (M) j (ofs y v), μ) then V ⟨_, hq⟩ else 1)
  by_cases h : IsLayerBond (M) (j, levelPoint (M) j (ofs y v), μ)
  · rw [dif_pos (hiff.1 h), dif_pos h]
    -- the bond `d` and the fine site of its initial point
    set d : LBond (M) := ⟨(j, levelPoint (M) j (ofs y v), μ), h⟩ with hd
    have hxw : ofs x₀ w ∈ G.X := hbox w hw1
    have hinit : initialFine (M) d = ofs x₀ w := by
      refine ef_inj (S := M) ?_
      rw [ef_initialFine]
      exact hpt
    have hc : initialFine (M) d ∈ G.X := by rw [hinit]; exact hxw
    have hend : ofs (initialFine (M) d) (Pi.single d.1.2.2 ((G.S.L ^ d.1.1 : ℕ) : ℤ)) ∈ G.X := by
      rw [hinit]
      have h2 := hbox _ hw2
      rwa [← GridMaps.ofs_ofs] at h2
    have hmin : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' d hc hend =
        ⟨(j, levelPoint (M') j (ofs y' (v ∘ G.τ.σ.symm)), G.τ.σ μ), hiff.1 h⟩ := by
      refine Subtype.ext ?_
      show (j, G.T'.ef (G.τ.map (initialFine (M) d)), G.τ.σ μ) = (j, levelPoint (M') j (ofs y' (v ∘ G.τ.σ.symm)), G.τ.σ μ)
      rw [hinit, G.τ.map_ofs hx₀ hxw hs1 hs1', hpt']
      rfl
    rw [← hmin, hV]
  · rw [dif_neg (fun h' => h (hiff.2 h')), dif_neg h]

/-- **The block factors of corresponding data at an end of a bond and at its image agree**: at an end `x` of the scale
`n + 1` not in `Ω_{n+1}`, the factor is the exponential of the `L⁻⁴`-mean of the logarithms of the quotients of the
mean transports of the layer configurations of `V` and of `V₀` on the block of `x`, and these agree with those at
`τ(x)` (`layerConfig_agree_data`, `trans_agree₂`); in `Ω_{n+1}` both factors are `1` (`minSeq_Ω_iff`). -/
theorem constraintFactor_minimal
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (V V₀ : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V' V₀' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    -- for permuted directions the mean transports of the data do not depend on the first path
    (hgV : G.τ.σ = 1 ∨ DataGood (M) V ∧ DataGood (M) V₀)
    {n : ℕ} (hnM : n + 1 ≤ G.T.mM + G.n + 1) (hnk : n + 1 ≤ G.T.k) (hnk' : n + 1 ≤ G.T'.k)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hlat : Blocks.InLat G.T.L (n + 1) x)
    (hRs : 2 * (G.S.L ^ n * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : 2 * (G.S.L ^ n * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hbox : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ n * (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) →
      ofs x u ∈ G.X) :
    RetainedGauge.principalConstraintFactor (M') V₀' V' (n + 1) (G.T'.ef (G.τ.map x)) =
      RetainedGauge.principalConstraintFactor (M) V₀ V (n + 1) (G.T.ef x) := by
  have hmem := (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx (n + 1)).symm
  have hlat' : Blocks.InLat G.T'.L (n + 1) (G.τ.map x) := by
    have h := (G.inLat_ofs_iff (by omega) hnk hnk' hx 0).1 (by rwa [GridMaps.ofs_zero])
    rwa [show (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 from rfl, GridMaps.ofs_zero] at h
  have hz : upN (SequenceAverages.hS (M)) (M).mT (M).k n
      (up (SequenceAverages.hS (M)) (M).mT (M).k n (SequenceAverages.crd (M) (n + 1) (G.T.ef x))) = x :=
    upN_crd (M) (n + 1) hnk x hlat
  have hz' : upN (SequenceAverages.hS (M')) (M').mT (M').k n
      (up (SequenceAverages.hS (M')) (M').mT (M').k n
        (SequenceAverages.crd (M') (n + 1) (G.T'.ef (G.τ.map x)))) = G.τ.map x :=
    upN_crd (M') (n + 1) hnk' (G.τ.map x) hlat'
  have hA := G.layerConfig_agree_data hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hmM hsm hsm' V V' hV (by omega)
    (by omega) (by omega) hx hz hz' hRs hRs' hbox
  have hA₀ := G.layerConfig_agree_data hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hmM hsm hsm' V₀ V₀' hV₀ (by omega)
    (by omega) (by omega) hx hz hz' hRs hRs' hbox
  unfold RetainedGauge.principalConstraintFactor
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hmem.1 h1) h2
  · exact absurd (hmem.2 h2) h1
  · have hLc : ((M').L : ℂ) = ((M).L : ℂ) := by exact_mod_cast (G.hL : G.T'.L = G.T.L)
    rw [hLc]
    refine congrArg expU (congrArg (fun s => (((M).L : ℂ) ^ 4)⁻¹ • s) ?_)
    refine (Fintype.sum_equiv (((dirP G.τ.σ).ptsEquiv (SequenceAverages.hS (M))).trans (Equiv.cast (congrArg BlockPaths.Pts G.hS_eq).symm)) _ _ fun x' => ?_).symm
    have h1 := trans_agreeP₂ (SequenceAverages.hS (M)) (SequenceAverages.hS (M')) G.hS_eq hA (le_refl _)
      (hgV.imp_right fun g => g.1 _ (show n ≤ G.T.k by omega) _) x'
    have h2 := trans_agreeP₂ (SequenceAverages.hS (M)) (SequenceAverages.hS (M')) G.hS_eq hA₀ (le_refl _)
      (hgV.imp_right fun g => g.2 _ (show n ≤ G.T.k by omega) _) x'
    exact (congrArg₂ (fun a b : (Matrix (Fin N) (Fin N) ℂ)ˣ =>
      Logarithm.principalLog ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) h1 h2).symm

/-- **The constraint fields of corresponding data at corresponding bonds of the layers agree**:
`𝔟(V, V₀)(c) = (ia_c)⁻¹ log(m_j(c₋)⁻¹V(c)m_j(c₊)V₀(c)⁻¹)`, with the data (`hV`, `hV₀`), the spacings, and the factors at
both ends (`constraintFactor_minimal`; `1` at the scale `0`) agreeing. -/
theorem constraintField_minimal
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (V V₀ : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V' V₀' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (hgV : G.τ.σ = 1 ∨ DataGood (M) V ∧ DataGood (M) V₀)
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (hcM : c.1.1 ≤ G.T.mM + G.n + 1)
    (hRs : 2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : 2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hbox₁ : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
      (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) → ofs (initialFine (M) c) u ∈ G.X)
    (hbox₂ : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
      (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) →
      ofs (ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) u ∈ G.X) :
    RetainedGauge.principalConstraintField (M') V' V₀'
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      RetainedGauge.principalConstraintField (M) V V₀ c := by
  set c' := G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend with hc'def
  set x₁ := initialFine (M) c with hx₁
  set x₂ := ofs x₁ (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) with hx₂
  have hkT : c.1.1 ≤ G.T.k := c.property.1
  have hkT' : c.1.1 ≤ G.T'.k := by rw [show G.T'.k = G.T.k from G.hk]; exact hkT
  -- the ends of the two bonds
  have e1 : c.1.2.1 = G.T.ef x₁ := (ef_initialFine (M) c).symm
  have hofs := ef_ofs_single (M) (rfl : (M).L = G.S.L) x₁ c.1.1 c.1.2.2
  have e2 : (M).bend c.scale c.1.2.1 c.1.2.2 = G.T.ef x₂ := by
    rw [CoreLean.SFBounds.bend_eq_step, e1]; exact hofs.symm
  have hsing : ∀ i, 2 * |(Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
      (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |(Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
      (SequenceAverages.N0 G.T' : ℤ) := fun i =>
    G.singleL_small hsm hsm' c.1.2.2 (G.minSeq_scale_le hm hmc Z c) i
  have hτ₂ : G.τ.map x₂ = ofs (G.τ.map x₁) (Pi.single (G.τ.σ c.1.2.2) ((G.S.L ^ c.1.1 : ℕ) : ℤ)) :=
    (G.τ.map_ofs hc hend (fun i => (hsing i).1) (fun i => (hsing i).2)).trans
      (congrArg (ofs _) (GridMaps.single_comp_symm G.τ.σ c.1.2.2 _))
  have e1' : c'.1.2.1 = G.T'.ef (G.τ.map x₁) := rfl
  have e3' : c'.1.2.2 = G.τ.σ c.1.2.2 := rfl
  have hofs' := ef_ofs_single (M') (show (M').L = G.S.L from G.hL) (G.τ.map x₁) c.1.1 (G.τ.σ c.1.2.2)
  have e2' : (M').bend c'.scale c'.1.2.1 c'.1.2.2 = G.T'.ef (G.τ.map x₂) := by
    rw [CoreLean.SFBounds.bend_eq_step, e1', e3', hτ₂]; exact hofs'.symm
  -- the spacings
  have hac : ((c'.ac : ℝ) : ℂ) = ((c.ac : ℝ) : ℂ) := by
    show ((sp G.T'.L G.T'.k c.1.1 : ℝ) : ℂ) = ((sp G.T.L G.T.k c.1.1 : ℝ) : ℂ)
    rw [show G.T'.L = G.T.L from G.hL, show G.T'.k = G.T.k from G.hk]
  -- the factors at the two ends
  have hfac : ∀ x : Site (SequenceAverages.N0 G.T), x ∈ G.X → Blocks.InLat G.T.L c.1.1 x →
      (∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
        (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) → ofs x u ∈ G.X) →
      RetainedGauge.principalConstraintFactor (M') V₀' V' c.1.1 (G.T'.ef (G.τ.map x)) =
        RetainedGauge.principalConstraintFactor (M) V₀ V c.1.1 (G.T.ef x) := by
    intro x hx hlat hb
    rcases Nat.eq_zero_or_pos c.1.1 with h0 | hpos
    · rw [h0]; rfl
    · obtain ⟨n, hn⟩ : ∃ n, c.1.1 = n + 1 := ⟨c.1.1 - 1, by omega⟩
      have hn1 : c.1.1 - 1 = n := by omega
      rw [hn1] at hRs hRs' hb
      rw [hn] at hlat ⊢
      exact G.constraintFactor_minimal hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hmM hsm hsm' V V₀ V' V₀' hV hV₀ hgV
        (by omega) (by omega) (by omega) hx hlat hRs hRs' hb
  have hlat₁ : Blocks.InLat G.T.L c.1.1 x₁ := initialFine_inLat (M) c
  have hlat₂ : Blocks.InLat G.T.L c.1.1 x₂ := inLat_ofs_single G.T.L c.1.1 x₁ hlat₁ c.1.2.2
  have hf₁ := hfac x₁ hc hlat₁ hbox₁
  have hf₂ := hfac x₂ hend hlat₂ hbox₂
  unfold RetainedGauge.principalConstraintField RetainedGauge.constraintQuotientWithFactor
  rw [e2, e2', e1, hac, hV c hc hend, hV₀ c hc hend]
  show _ = (Complex.I * ((c.ac : ℝ) : ℂ))⁻¹ • _
  rw [show c'.scale = c.1.1 from rfl, show c.scale = c.1.1 from rfl, e1', hf₁, hf₂]

end WGrid
end GridMaps
end CoreLean

end
