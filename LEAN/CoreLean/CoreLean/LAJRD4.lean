module

public import CoreLean.GridGWDir2
public import CoreLean.GridX0
public import CoreLean.GridDG5
public import CoreLean.LAJRD2
public import CoreLean.LAJRD3

@[expose] public section

/-! # The transport of the Landau condition between the settings of corresponding cube charts

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps (F603, option (a)): the hypothesis `hJRD` of
`comparison_transport_real`, the Landau condition `R_D D^*A = 0` of the uniqueness clause of `thm:critical`(ii) carried
by `J = τ_*` from the setting `A` of a cube chart to the setting `A'` of the corresponding one. The settings are the
reblockings `A`, `A'` of the minimal sequences of corresponding sets `Z`, `Z'` (`cubeT`), at the trivial base, on an
inner domain `Ω_D` mapped onto `Ω'_D`.
* `minGrid`: the grid map `τ` of the walk tori is a grid map of `A`, `A'` (the sites are those of the walk tori, and
  `L^{m₁ + n' + 1} = L^{m_M + n + 1}` divides the translation, `n' = m_M + n − m₁`).
* `minimal_sc_map'`, `minimal_sc_le`: the scales of a site of `X` and of its image in `A` and `A'` agree, and are at
  most the order `m` of the minimal sequences (`minSeq_Ω_iff`; the domains of order above `m` are empty).
* `minimal_seqFacts`: the facts `SeqFacts` of the transports of `R_D` at the sites of `𝐞⁻¹Ω_D`, from the boxes of the
  radius `R` about them in `X` (the configurations being trivial on both sides).
* `JRD_transport`: the Landau condition is carried: `R'_D D'^*(τ_*A) = τ_*(R_D D^*A)` (`Ds1_oneC_transport`,
  `RsD_transport_seq` for `minGrid`, whose transports are those of `τ`), so `R_D D^*A = 0` gives `R'_D D'^*(τ_*A) = 0`.
* `minGridN`, `minimal_seqFactsN`, `JRD_transportN`: the same at an order `n'` given by the divisibility `hvd` of the
  translation by `L^{m₁ + n' + 1}` and `m ⩽ m₁ + n' + 1` (the order `n' = m_M + n − m₁` of `minGrid` needs
  `m₁ ⩽ m_M + n`; `minGrid_hvd`).
* `minGrid`, `minGridN`, `minGrid_hvd`, `minimal_sc_map'`, `minimal_sc_le`, `minimal_seqFacts`, `minimal_seqFactsN`,
  `JRD_transport`, `JRD_transportN`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : m₁ ≤ mc)

local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁
  (retained_base_cells hm₁)

/-- **The grid map of the walk tori as a grid map of the settings of the cube charts at the order `n'`**: the sites
are those of the walk tori, and `L^{m₁ + n' + 1}` divides the translation (`hvd`). -/
def minGridN (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ) :
    GridMap (A) (A') n' G.X where
  map := G.τ.map
  σ := G.τ.σ
  isId := G.τ.isId
  id_spec := G.τ.id_spec
  lift := G.τ.lift
  v := G.τ.v
  corner := G.τ.corner
  side := G.τ.side
  lift_spec := G.τ.lift_spec
  lift_box := G.τ.lift_box
  side_lt := G.τ.side_lt
  v_dvd h μ := hvd h μ
  map_spec := G.τ.map_spec

/-- **The divisibility of `minGridN` at `n' = m_M + n − m₁` from that of `τ`**, for `m₁ ≤ m_M + n`. -/
lemma minGrid_hvd (hm₁n : m₁ ≤ G.T.mM + G.n) :
    G.τ.isId = false → ∀ μ, ((G.T.L ^ (m₁ + (G.T.mM + G.n - m₁) + 1) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ => by
  have e : m₁ + (G.T.mM + G.n - m₁) + 1 = G.T.mM + G.n + 1 := by omega
  rw [e]
  exact G.τ.v_dvd h μ

/-- **The grid map of the walk tori as a grid map of the settings of the cube charts** (see the module
documentation), at `n' = m_M + n − m₁`. -/
def minGrid (hm₁n : m₁ ≤ G.T.mM + G.n) : GridMap (A) (A') (G.T.mM + G.n - m₁) G.X :=
  G.minGridN hm hm' hmc hmc' Z Z' hm₁ (G.T.mM + G.n - m₁) (G.minGrid_hvd hm₁n)

open Classical in
/-- **The scales of a site of `X` and of its image in the settings `A`, `A'` agree** (`minimal_sc_map` for any `m₁`). -/
theorem minimal_sc_map'
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    (A').toDomSeq.sc (G.τ.map x) = (A).toDomSeq.sc x := by
  have hcorr : ∀ j, G.τ.map x ∈ (A').toDomSeq.Ω j ↔ x ∈ (A).toDomSeq.Ω j := fun j => by
    exact (SeqDom.mem_toDomSeq_Ω (A')).trans
      ((G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx j).symm.trans (SeqDom.mem_toDomSeq_Ω (A)).symm)
  have hk' : (A').toDomSeq.k = (A).toDomSeq.k := G.hk
  have h1 := (A').toDomSeq.mem_sc (G.τ.map x)
  have h2 := (A).toDomSeq.mem_sc x
  refine le_antisymm ?_ ?_
  · show (A').toDomSeq.sc (G.τ.map x) ≤ Nat.findGreatest (fun j => x ∈ (A).toDomSeq.Ω j) (A).toDomSeq.k
    exact Nat.le_findGreatest (((A').toDomSeq.sc_le _).trans_eq hk') ((hcorr _).1 h1)
  · show (A).toDomSeq.sc x ≤ Nat.findGreatest (fun j => G.τ.map x ∈ (A').toDomSeq.Ω j) (A').toDomSeq.k
    exact Nat.le_findGreatest (((A).toDomSeq.sc_le _).trans_eq hk'.symm) ((hcorr _).2 h2)

/-- **The scales in the setting `A` are at most the order `m` of the minimal sequence.** -/
theorem minimal_sc_le (x : Site (SequenceAverages.N0 G.T)) : (A).toDomSeq.sc x ≤ m := by
  have h := (A).toDomSeq.mem_sc x
  by_contra hlt
  push Not at hlt
  have h2 : (A).ef x ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω ((A).toDomSeq.sc x) := h
  rw [minimalSeq_Ω_of_lt hm hmc hlt] at h2
  exact h2

/-- **The facts `SeqFacts` at the sites of an inner domain**, for `minGridN` at the order `n'` with `m ⩽ m₁ + n' + 1`. -/
theorem minimal_seqFactsN [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hmn' : m ≤ m₁ + n' + 1) (R : ℕ)
    (hRR : ∀ j ≤ m, 2 * (half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    {y : Site (SequenceAverages.N0 G.T)}
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X) :
    SeqFacts (G.minGridN hm hm' hmc hmc' Z Z' hm₁ n' hvd) (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A)))
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) R y := by
  have hR0 : 0 ≤ (R : ℤ) := Int.natCast_nonneg _
  have hyX : y ∈ G.X := by
    have h := (hbox 0 fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0)
    rwa [GridMaps.ofs_zero] at h
  have hsc := G.minimal_sc_map' hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hyX
  have hle := G.minimal_sc_le hm hmc Z hm₁ y
  refine ⟨hyX, hsc, ?_, fun w hw => ⟨hbox w hw, fun μ => rfl, Or.inr (sgood_one _ _ _).on⟩, hRR _ hle⟩
  show (A).toDomSeq.sc y ≤ m₁ + n' + 1
  omega

/-- **The facts `SeqFacts` at the sites of an inner domain** (see the module documentation). -/
theorem minimal_seqFacts [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hm₁n : m₁ ≤ G.T.mM + G.n) (R : ℕ)
    (hRR : ∀ j ≤ m, 2 * (half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    {y : Site (SequenceAverages.N0 G.T)}
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X) :
    SeqFacts (G.minGrid hm hm' hmc hmc' Z Z' hm₁ hm₁n) (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A)))
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) R y :=
  G.minimal_seqFactsN hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX _ (G.minGrid_hvd hm₁n) (by omega) R hRR hbox

/-- **The Landau condition is carried from the setting `A` to `A'`** (see the module documentation): the hypothesis
`hJRD` of `comparison_transport_real` for `J = τ_*` on `𝐞⁻¹Ω_D`, with `minGridN` at an order `n'` for which
`L^{m₁ + n' + 1}` divides the translation and `m ⩽ m₁ + n' + 1`. -/
theorem JRD_transportN [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hmn' : m ≤ m₁ + n' + 1)
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hΩD : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD') (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRR : ∀ j ≤ m, 2 * (half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (A₀ : Form1 N (SequenceAverages.N0 (A))) (hP : piF1 hG ((A).ef ⁻¹' ΩD) A₀ = A₀)
    (h0 : (SFBounds.RsD (A) hG (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A))) 1 ((A).ef ⁻¹' ΩD) ∘ₗ
        retainedFluctuationDs hG ΩD RelativeAverage.oneC) A₀ = 0) :
    (SFBounds.RsD (A') hG (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) 1 ((A').ef ⁻¹' ΩD') ∘ₗ
        retainedFluctuationDs hG ΩD' RelativeAverage.oneC) (G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) = 0 := by
  set τ := G.minGridN hm hm' hmc hmc' Z Z' hm₁ n' hvd with hτ
  have hR0 : 0 ≤ (R : ℤ) := Int.natCast_nonneg _
  have hy0 : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ ΩD → y ∈ G.X := fun y hy => by
    have h := hbox y hy 0 fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0
    rwa [GridMaps.ofs_zero] at h
  have hΩX' : (A).ef ⁻¹' ΩD ⊆ G.X := fun y hy => hy0 y hy
  have hΩmap : ∀ x ∈ (A).ef ⁻¹' ΩD, τ.map x ∈ (A').ef ⁻¹' ΩD' := fun x hx => by
    show G.τ.map x ∈ G.T'.ef ⁻¹' ΩD'
    rw [← hΩD]; exact ⟨x, hx, rfl⟩
  have hΩ' : ∀ y ∈ (A').ef ⁻¹' ΩD', ∃ x ∈ (A).ef ⁻¹' ΩD, τ.map x = y := fun y hy => by
    have hy' : y ∈ G.T'.ef ⁻¹' ΩD' := hy
    rw [← hΩD] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, hx, rfl⟩
  have hfac : ∀ y ∈ (A).ef ⁻¹' ΩD, SeqFacts τ (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A)))
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) R y := fun y hy =>
    G.minimal_seqFactsN hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX n' hvd hmn' R hRR (hbox y hy)
  have hN3 : 3 ≤ SequenceAverages.N0 (A) := by
    have h : (4 : ℤ) * 1 ≤ 4 * (R : ℤ) := by
      have : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR1
      linarith only [this]
    have h2 : (4 : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [h, hRN]
    show 3 ≤ SequenceAverages.N0 G.T
    omega
  have hN3' : 3 ≤ SequenceAverages.N0 (A') := by
    have h : (4 : ℤ) * 1 ≤ 4 * (R : ℤ) := by
      have : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR1
      linarith only [this]
    have h2 : (4 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by linarith only [h, hRN']
    show 3 ≤ SequenceAverages.N0 G.T'
    omega
  have hnb0 : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ΩD → ∀ μ, x - unit _ μ ∈ G.X := fun x hx μ => by
    rw [sub_unit_eq_ofs]
    refine hbox x hx _ fun i => ?_
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same]; simp only [abs_neg, abs_one]; exact_mod_cast hR1
    · rw [Pi.single_eq_of_ne hi, abs_zero]; exact hR0
  have hnb : ∀ x ∈ (A).ef ⁻¹' ΩD, ∀ μ, x - unit _ μ ∈ G.X := fun x hx μ => hnb0 x hx μ
  -- the divergence and `R_D` under the transport
  have hDs := Ds1_oneC_transport hG τ G.hk G.hL hN3 hN3' hΩX' hΩmap hΩ' hnb A₀ hP
  have hRD := RsD_transport_seq hG τ G.hk G.hL hΩX' hΩmap hΩ' R hfac hRN hRN'
    (retainedFluctuationDs hG ΩD RelativeAverage.oneC A₀)
  have hJ : G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀ = τ.transportF1L ((A).ef ⁻¹' ΩD) A₀ := rfl
  have h0' := (LinearMap.comp_apply _ _ _).symm.trans h0
  have e : retainedFluctuationDs hG ΩD' RelativeAverage.oneC (τ.transportF1L ((A).ef ⁻¹' ΩD) A₀) =
      τ.transportL ((A).ef ⁻¹' ΩD) (retainedFluctuationDs hG ΩD RelativeAverage.oneC A₀) := hDs
  have key : SFBounds.RsD (A') hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) 1 ((A').ef ⁻¹' ΩD')
      (retainedFluctuationDs hG ΩD' RelativeAverage.oneC (τ.transportF1L ((A).ef ⁻¹' ΩD) A₀)) = 0 := by
    rw [e, ← hRD]
    exact (congrArg (τ.transportL ((A).ef ⁻¹' ΩD)) h0').trans (map_zero _)
  exact (LinearMap.comp_apply _ _ _).trans (hJ ▸ key)


/-- **The Landau condition is carried from the setting `A` to `A'`** (see the module documentation): the hypothesis
`hJRD` of `comparison_transport_real` for `J = τ_*` on `𝐞⁻¹Ω_D`. -/
theorem JRD_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hm₁n : m₁ ≤ G.T.mM + G.n)
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hΩD : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD') (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRR : ∀ j ≤ m, 2 * (half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (A₀ : Form1 N (SequenceAverages.N0 (A))) (hP : piF1 hG ((A).ef ⁻¹' ΩD) A₀ = A₀)
    (h0 : (SFBounds.RsD (A) hG (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A))) 1 ((A).ef ⁻¹' ΩD) ∘ₗ
        retainedFluctuationDs hG ΩD RelativeAverage.oneC) A₀ = 0) :
    (SFBounds.RsD (A') hG (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) 1 ((A').ef ⁻¹' ΩD') ∘ₗ
        retainedFluctuationDs hG ΩD' RelativeAverage.oneC) (G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) = 0 :=
  G.JRD_transportN hm hm' hmc hmc' Z Z' hm₁ hG hΩ hΩX _ (G.minGrid_hvd hm₁n) (by omega) ΩD ΩD' hΩD R hR1 hbox hRR
    hRN hRN' A₀ hP h0

end WGrid
end GridMaps
end CoreLean
